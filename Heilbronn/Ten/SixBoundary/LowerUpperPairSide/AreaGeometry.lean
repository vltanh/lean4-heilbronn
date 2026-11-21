module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.PolynomialSeeds

/-! Geometric area relations used by the BIIR scalar chains. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide

open Cover SignTrace
open OneCorner.LowerCentralSidePair (Domain)
open OneCorner.Pentagon (labelsOK labelsOK_sound triangleInside hasSign_sound)

variable {a h b c e f : ℝ} {X : Fin 4 → Point}

theorem Setting.contact_orders (S : Setting a h b c e f X) :
    sarea (0,a) (b,0) (c,0) ≤ sarea (b,0) (c,0) (1,e) ∧
    sarea (b,0) (c,0) (1,e) ≤ sarea (b,0) (c,0) (0,h) ∧
    sarea (0,a) (b,0) (0,h) ≤ sarea (0,a) (f,1) (0,h) ∧
    sarea (0,a) (f,1) (0,h) ≤ sarea (0,a) (c,0) (0,h) := by
  obtain ⟨_,hah,_,_,hbc,_,hae,heh,hbf,hfc⟩ := S.anchors
  unfold sarea
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hae) (sub_nonneg.mpr hbc.le)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr heh) (sub_nonneg.mpr hbc.le)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hbf) (sub_nonneg.mpr hah.le)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hfc) (sub_nonneg.mpr hah.le)]

theorem Setting.central_quad_ceilings (S : Setting a h b c e f X) :
    sarea (0,h) (c,0) (1,e)+sarea (0,h) (1,e) (f,1) ≤ 1 ∧
    sarea (0,h) (c,0) (f,1)+sarea (c,0) (1,e) (f,1) ≤ 1 := by
  obtain ⟨_,_,_,_,_,_,_,heh,_,hfc⟩ := S.anchors
  have hp := mul_nonneg (sub_nonneg.mpr heh) (sub_nonneg.mpr hfc)
  unfold sarea
  exact ⟨by nlinarith only [hp],by nlinarith only [hp]⟩

theorem triangle_spread_of_signs {W : ℕ → Point} (D : Domain W) {tb : List SFact}
    (hs : AllHold (SFact.Holds W) tb) (i j k p q : ℕ)
    (hl : labelsOK [i,j,k,p,q] = true)
    (hp : triangleInside tb (i,j,k) true p = true)
    (hq : triangleInside tb (i,j,k) true q = true)
    (hI : Bracket.read (i,p,q) tb = some false)
    (hJ : Bracket.read (j,p,q) tb = some true)
    (hK : Bracket.read (k,p,q) tb = some true) :
    sarea (W j) (W p) (W q)+sarea (W k) (W p) (W q)+(109/20)*(93/1000) ≤
      sarea (W i) (W j) (W k) := by
  obtain ⟨hLt,hnd⟩ := labelsOK_sound hl
  have hm := D.selection [i,j,k,p,q] (by simp) hLt hnd
  have he : OneCorner.Pentagon.atLabels W [i,j,k,p,q] = ![W i,W j,W k,W p,W q] := by
    funext t
    fin_cases t <;> rfl
  rw [he] at hm
  have hm' : (93/1000 : ℝ)/2 ≤ minTriangleArea ![W i,W j,W k,W p,W q] := by
    norm_num
    exact hm
  have interior (r : ℕ) (h : triangleInside tb (i,j,k) true r = true) :
      InTriangle (W r) (W i) (W j) (W k) := by
    simp only [triangleInside,Bool.and_eq_true] at h
    exact ⟨hasSign_sound hs h.1.1,hasSign_sound hs h.1.2,hasSign_sound hs h.2⟩
  exact TriangleSpread.isolated_vertex (by norm_num) (interior p hp)
    (interior q hq) hm' (Bracket.read_sound hs hI) (Bracket.read_sound hs hJ)
    (Bracket.read_sound hs hK)

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide
