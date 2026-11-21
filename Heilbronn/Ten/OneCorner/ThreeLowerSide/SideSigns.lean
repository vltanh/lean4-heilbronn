module

public import Heilbronn.Ten.OneCorner.ThreeLowerSide.SideBounds
public import Heilbronn.Ten.OneCorner.ThreeLowerTwoTop.Setting
import Heilbronn.Ten.OneCorner.SidePairOppositeCentral.InitialGeometry

/-! The orientation tests for an upper point in either side cap. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.ThreeLowerSide

open Pentagon
open Nine.SixBoundary (transpose sarea_transpose)
open SidePairOppositeCentral (lower_extra_signs anchorSigns)

section
variable {h c d f : ℝ}
local notation "O" => ((0,0) : Point)
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)

structure RightEdges (h c d f : ℝ) (R : Point) : Prop where
  hc : 0 < sarea (0,h) (c,0) R
  hf : sarea (0,h) (f,1) R < 0
  cd : sarea (c,0) (1,d) R < 0
  df : 0 < sarea (1,d) (f,1) R
  od : sarea (0,0) (1,d) R < 0
  of_line : sarea (0,0) (f,1) R < 0
  hd : sarea (0,h) (1,d) R < 0
  cf : sarea (c,0) (f,1) R < 0

theorem right_edges {R : Point} (hA : C1Anchors h c d f) (hR : R ∈ unitSquare)
    (hI : InCell h c d f R .right) : RightEdges h c d f R := by
  obtain ⟨hd,hdh,hh,hf,hfc,hc⟩ := hA
  have cd : sarea C D R < 0 := hI
  have hi := cd
  simp only [sarea] at hi
  have hc₀ := hf.trans_le hfc
  have hh₀ := hd.trans_le hdh
  have hx : c < R.1 := by
    have p : 0 < d*(R.1-c) := by
      nlinarith only [hi,mul_nonneg (sub_nonneg.mpr hc.le) hR.2.2.1]
    exact sub_pos.mp (pos_of_mul_pos_right p hd.le)
  have hy : R.2 < d := by
    have p : 0 < (1-c)*(d-R.2) := by
      nlinarith only [hi,mul_nonneg hd.le (sub_nonneg.mpr hR.2.1)]
    exact sub_pos.mp (pos_of_mul_pos_right p (sub_nonneg.mpr hc.le))
  have hod : sarea O D R < 0 := by
    have e : (1-c)*sarea O D R = sarea C D R-d*c*(1-R.1) := by simp only [sarea]; ring
    apply neg_of_mul_neg_right _ (sub_nonneg.mpr hc.le)
    rw [e]
    exact sub_neg_of_lt (cd.trans_le (mul_nonneg (mul_nonneg hd.le hc₀.le)
      (sub_nonneg.mpr hR.2.1)))
  refine ⟨?_,?_,cd,?_,hod,?_,?_,?_⟩
  · simp only [sarea]
    nlinarith only [mul_pos hh₀ (sub_pos.mpr hx),mul_nonneg hc₀.le hR.2.2.1]
  · simp only [sarea]
    nlinarith only [mul_pos hf (sub_pos.mpr (hy.trans (hdh.trans_lt hh))),
      mul_nonneg (sub_nonneg.mpr hh.le) (sub_nonneg.mpr (hfc.trans hx.le))]
  · simp only [sarea]
    nlinarith only [mul_pos (sub_pos.mpr (hfc.trans_lt hc)) (sub_pos.mpr hy),
      mul_nonneg (sub_nonneg.mpr (hdh.trans hh.le)) (sub_nonneg.mpr hR.2.1)]
  · simp only [sarea]
    nlinarith only [hfc,hx,mul_nonneg hf.le (sub_nonneg.mpr hR.2.2.2)]
  · simp only [sarea] at hod ⊢
    nlinarith only [hod,mul_nonneg hh₀.le (sub_nonneg.mpr hR.2.1)]
  · simp only [sarea]
    nlinarith only [hx,mul_nonneg (sub_nonneg.mpr hfc) hR.2.2.1]

theorem right_through_y {Y R : Point} (hA : C1Anchors h c d f)
    (hy : InTriangle Y O C H) (hR : R ∈ unitSquare)
    (e : RightEdges h c d f R) : 0 < sarea F Y R ∧ 0 < sarea D Y R := by
  have hlow := lower_extra_signs hA hy
  obtain ⟨hd,hdh,hh,hf,hfc,hc⟩ := hA
  have hx₀ : 0 < h*Y.1 := by simpa [sarea] using hy.2.2
  have hy₀ : 0 < c*Y.2 := by simpa [sarea] using hy.1
  have hy' : 0 < Y.2 := pos_of_mul_pos_right hy₀ (hf.trans_le hfc).le
  have hsum : Y.1+Y.2 < 1 := by
    have hcut := hy.2.1
    simp only [sarea] at hcut
    by_contra! hn
    have hb := mul_nonneg (mul_nonneg (hd.trans_le hdh).le (hf.trans_le hfc).le)
      (sub_nonneg.mpr hn)
    nlinarith only [hb,hcut,mul_nonneg (sub_nonneg.mpr hc.le) hx₀.le,
      mul_nonneg (sub_nonneg.mpr hh.le) hy₀.le]
  have hx₁ : Y.1 < 1 := by linarith only [hsum,hy']
  have eD : (1-c)*sarea D Y R = (Y.1-1)*sarea C D R-(R.1-1)*sarea C D Y := by
    simp only [sarea]
    ring
  have hD : 0 < sarea D Y R := by
    apply pos_of_mul_pos_right _ (sub_nonneg.mpr hc.le)
    rw [eD]
    have he := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hR.2.1) hlow.2.2.1.le
    exact sub_pos_of_lt (he.trans_lt (mul_pos_of_neg_of_neg (sub_neg.mpr hx₁) e.cd))
  let E : Point := (1,0)
  have hFC : 0 < sarea F Y C := by rw [sarea_cycle]; exact hlow.2.2.2.2.2
  have hFD : 0 < sarea F Y D := by rw [sarea_cycle]; exact hlow.2.2.2.1
  have hFE : 0 < sarea F Y E := by
    simp only [sarea,E]
    nlinarith only [hsum,mul_nonneg hf.le hy'.le]
  have eq : (1-c)*d*sarea F Y R =
      d*(1-R.1)*sarea F Y C + (1-c)*R.2*sarea F Y D - sarea C D R*sarea F Y E := by
    simp only [sarea,E]
    ring
  refine ⟨pos_of_mul_pos_right ?_ (mul_nonneg (sub_nonneg.mpr hc.le) hd.le),hD⟩
  rw [eq]
  exact sub_pos_of_lt ((mul_neg_of_neg_of_pos e.cd hFE).trans_le
    (add_nonneg (mul_nonneg (mul_nonneg hd.le (sub_nonneg.mpr hR.2.1)) hFC.le)
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hc.le) hR.2.2.1) hFD.le)))

/-- The left cap is the reflected right cap, with reversed orientation. -/
theorem left_as_right {R : Point} (hA : C1Anchors h c d f)
    (hR : R ∈ unitSquare) (hI : InCell h c d f R .left) :
    RightEdges c h f d (transpose R) :=
  right_edges (anchors_transpose hA) (unitSquare_transpose hR) (inCell_transpose (k := .left) hI)

end

end Heilbronn.Ten.OneCorner.ThreeLowerSide
