module

public import Heilbronn.Ten.OneCorner.Pentagon.LowerBounds
public import Heilbronn.Ten.OneCorner.Pentagon.Factors

/-! The manuscript's fixed rational box and its additional affine factors. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.Pentagon

open Nine.CornerFamilies (mesh_ccw)
open Cert Expr

local notation "s" => (93 / 1000 : ℝ)

section
variable {h c d f : ℝ} {X Y Z P Q : Point}
local notation "V" => config h c d f ![X,Y,Z,P,Q]
local notation "O" => ((0,0) : Point)
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)

theorem LowerCore.coordinate_clearance (W : LowerCore h c d f X Y Z P Q) (i : Fin 5) :
    s ≤ h * (![X,Y,Z,P,Q] i).1 ∧ s ≤ c * (![X,Y,Z,P,Q] i).2 :=
  coord_clearance W.anchors (fun j => by
    simpa only [config_freeIndex] using W.square (freeIndex j)) W.clearance i

theorem LowerCore.free_coords (W : LowerCore h c d f X Y Z P Q) (i : Fin 5) :
    s ≤ (![X,Y,Z,P,Q] i).1 ∧ (![X,Y,Z,P,Q] i).1 ≤ 1 ∧
      s ≤ (![X,Y,Z,P,Q] i).2 ∧ (![X,Y,Z,P,Q] i).2 ≤ 1 := by
  have hS : (![X,Y,Z,P,Q] i) ∈ unitSquare := by
    simpa only [config_freeIndex] using W.square (freeIndex i)
  obtain ⟨h₁,h₂⟩ := W.coordinate_clearance i
  have hh := W.anchors.2.2.1.le
  have hc := W.anchors.2.2.2.2.2.le
  exact ⟨by nlinarith only [h₁,mul_nonneg (sub_nonneg.mpr hh) hS.1], hS.2.1,
    by nlinarith only [h₂,mul_nonneg (sub_nonneg.mpr hc) hS.2.2.1], hS.2.2.2⟩

theorem LowerCore.axis_mesh (W : LowerCore h c d f X Y Z P Q) :
    3*s ≤ h*Y.1 ∧ 3*s ≤ c*Y.2 ∧ 3*s ≤ h*X.1 ∧ 3*s ≤ c*Z.2 ∧
    3*s ≤ h*c-h*Z.1-c*Z.2 ∧ 3*s ≤ h*c-h*X.1-c*X.2 ∧
    s ≤ h*c-h*Y.1-c*Y.2 ∧ 2*s ≤ h*(Y.1-Z.1) ∧ 2*s ≤ c*(Y.2-X.2) := by
  have w := W.lowerMesh
  have zhy : 3*s ≤ sarea H O Y :=
    W.occupied_triangle 4 0 6 7 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) w.z_in_ohy
  have xcy : 3*s ≤ sarea O C Y :=
    W.occupied_triangle 0 1 6 5 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) w.x_in_ocy
  have zhx : 3*s ≤ sarea H O X :=
    W.occupied_triangle 4 0 5 7 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) w.z_in_ohx
  have xcz : 3*s ≤ sarea O C Z :=
    W.occupied_triangle 0 1 7 5 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) w.x_in_ocz
  have ychz : 3*s ≤ sarea C H Z :=
    W.occupied_triangle 1 4 7 6 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) w.y_in_hcz
  have ychx : 3*s ≤ sarea C H X :=
    W.occupied_triangle 1 4 5 6 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) w.y_in_hcx
  have chy : s ≤ sarea C H Y :=
    W.signed 1 4 6 (by decide) (by decide) (by decide) w.y_in.2.1
  have oyz : s ≤ sarea O Y Z :=
    W.signed 0 6 7 (by decide) (by decide) (by decide) w.z_in_ohy.2.1
  have yhz : s ≤ sarea Y H Z :=
    W.signed 6 4 7 (by decide) (by decide) (by decide) w.z_in_ohy.2.2
  have cyx : s ≤ sarea C Y X :=
    W.signed 1 6 5 (by decide) (by decide) (by decide) w.x_in_ocy.2.1
  have yox : s ≤ sarea Y O X :=
    W.signed 6 0 5 (by decide) (by decide) (by decide) w.x_in_ocy.2.2
  have eH : sarea O Y Z + sarea Y H Z = h*(Y.1-Z.1) := by simp only [sarea]; ring
  have eC : sarea C Y X + sarea Y O X = c*(Y.2-X.2) := by simp only [sarea]; ring
  simp [sarea] at zhy xcy zhx xcz ychz ychx chy
  exact ⟨zhy,xcy,zhx,xcz,by linarith only [ychz],by linarith only [ychx],
    by linarith only [chy],by linarith only [eH,oyz,yhz],by linarith only [eC,cyx,yox]⟩

/-- The exact interval and the additional linear bounds from the mesh. -/
theorem LowerCore.box_affine (W : LowerCore h c d f X Y Z P Q) (huv : Y.2 ≤ Y.1) :
    Box (coordinates h c d f X Y Z P Q) ∧
    (41/200 : ℝ) ≤ X.1-X.2 ∧ (907/500 : ℝ) ≤ h+c ∧
    2*s ≤ Y.1-Z.1 ∧ 2*s ≤ Y.2-X.2 ∧ (3927/500)*s ≤ Y.1+Y.2 := by
  obtain ⟨hd,hdh,hh,hf,hfc,hc⟩ := W.anchors
  have hh₀ := hd.trans_le hdh
  have hc₀ := hf.trans_le hfc
  obtain ⟨hd₀,hf₀,hd₁,hf₁⟩ := exterior_anchor_bounds W.anchors W.clearance
  obtain ⟨gZ,gX,gY,-,-,ghc⟩ := W.lower_factors
  obtain ⟨hu,hv,hx,hw,hz',hx',hy',huz,hva⟩ := W.axis_mesh
  have fX := W.free_coords 0
  have fZ := W.free_coords 2
  have fP := W.free_coords 3
  have fQ := W.free_coords 4
  have hcX := (W.coordinate_clearance 0).2
  have hhZ := (W.coordinate_clearance 2).1
  change s ≤ c*X.2 at hcX
  change s ≤ h*Z.1 at hhZ
  have hhlo : 823/1000 < h := ghc.trans_le (mul_le_of_le_one_right hh₀.le hc.le)
  have hclo : 823/1000 < c := ghc.trans_le (mul_le_of_le_one_left hc₀.le hh.le)
  have hsum : (907/500 : ℝ) < h+c := by
    by_contra! hsmall
    nlinarith only [ghc, sq_nonneg (h-c), mul_nonneg (sub_nonneg.mpr hsmall)
      (by linarith only [hh₀,hc₀] : 0 ≤ 907/500 + (h+c))]
  have bound (a b u : ℝ) (ha : 0 < a) (ha₁ : a ≤ 1) (hb : b ≤ 1) (hg : 4*s ≤ a*(b-u)) :
      u ≤ 1-4*s := by
    have he := nonneg_of_mul_nonneg_right (show 0 ≤ a*(b-u) by linarith only [hg]) ha
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha₁) he, hg, hb]
  have huu : Y.1 ≤ 1-4*s := bound h c Y.1 hh₀ hh.le hc.le (by nlinarith only [hy',hv])
  have hxx : X.1 ≤ 1-4*s := bound h c X.1 hh₀ hh.le hc.le (by nlinarith only [hx',hcX])
  have hww : Z.2 ≤ 1-4*s := bound c h Z.2 hc₀ hc.le hh.le (by nlinarith only [hz',hhZ])
  have hzz : Z.1 ≤ 27/100 := by
    have hz := nonneg_of_mul_nonneg_right (show 0 ≤ h*(c-Z.1) by linarith only [gZ]) hh₀
    nlinarith only [gZ, mul_nonneg (sub_nonneg.mpr hh.le) hz, hc]
  have haa : X.2 ≤ 27/100 := by
    have ha := nonneg_of_mul_nonneg_right (show 0 ≤ c*(h-X.2) by linarith only [gX]) hc₀
    nlinarith only [gX, mul_nonneg (sub_nonneg.mpr hc.le) ha, hh]
  have huvsum : (3927/500)*s ≤ Y.1+Y.2 := by
    have hY : Y ∈ unitSquare := W.square 6
    nlinarith only [gY, mul_nonneg (sub_nonneg.mpr hh.le) hY.1,
      mul_nonneg (sub_nonneg.mpr hc.le) hY.2.2.1]
  have hvhi : Y.2 ≤ 907/2000 := by
    have he : (h+c)*Y.2 ≤ (h+c)*(907/2000) := by
      nlinarith only [hy', mul_nonneg hh₀.le (sub_nonneg.mpr huv),
        mul_nonneg hh₀.le (sub_nonneg.mpr hc.le), mul_nonneg hc₀.le (sub_nonneg.mpr hh.le), hc, hh]
    exact le_of_mul_le_mul_left he (by positivity)
  have huLo : 365211/1000000 ≤ Y.1 := by linarith only [huvsum,huv]
  have hvLo : 279/1000 ≤ Y.2 := by
    have hy : Y ∈ unitSquare := W.square 6
    nlinarith only [hv, mul_nonneg (sub_nonneg.mpr hc.le) hy.2.2.1]
  have hwLo : 279/1000 ≤ Z.2 := by
    have hz : Z ∈ unitSquare := W.square 7
    nlinarith only [hw, mul_nonneg (sub_nonneg.mpr hc.le) hz.2.2.1]
  have hOXY : s ≤ sarea O X Y := by
    have hw := W.signed 6 0 5 (by decide) (by decide) (by decide) W.lowerMesh.x_in_ocy.2.2
    change s ≤ sarea Y O X at hw
    rwa [sarea_cycle Y O X]
  have hxa : (41/200 : ℝ) ≤ X.1-X.2 := by
    have hX : X ∈ unitSquare := W.square 5
    have hbase : s ≤ Y.2*(X.1-X.2) := by
      simp only [sarea] at hOXY
      nlinarith only [hOXY,mul_nonneg (sub_nonneg.mpr huv) hX.2.2.1]
    have hhX : 0 ≤ X.1-X.2 := nonneg_of_mul_nonneg_right
      (show 0 ≤ Y.2*(X.1-X.2) by linarith only [hbase]) (by linarith only [hvLo])
    nlinarith only [hbase, mul_nonneg (sub_nonneg.mpr hvhi) hhX]
  have hxlo : 149/500 ≤ X.1 := by
    have he : s ≤ X.2 := fX.2.2.1
    linarith only [he,hxa]
  have huz' : 2*s ≤ Y.1-Z.1 := by
    have he := nonneg_of_mul_nonneg_right (show 0 ≤ h*(Y.1-Z.1) by linarith only [huz]) hh₀
    nlinarith only [huz,mul_nonneg (sub_nonneg.mpr hh.le) he]
  have hva' : 2*s ≤ Y.2-X.2 := by
    have he := nonneg_of_mul_nonneg_right (show 0 ≤ c*(Y.2-X.2) by linarith only [hva]) hc₀
    nlinarith only [hva,mul_nonneg (sub_nonneg.mpr hc.le) he]
  refine ⟨?_,hxa,hsum.le,huz',hva',huvsum⟩
  have hzlo : s ≤ Z.1 := fZ.1
  have halo : s ≤ X.2 := fX.2.2.1
  intro i
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  · simpa [low,high,coordinates] using And.intro hhlo.le hh.le
  · simpa [low,high,coordinates] using And.intro hclo.le hc.le
  · norm_num [low,high,σ,coordinates]
    exact ⟨hd₀,by linarith only [hd₁]⟩
  · norm_num [low,high,σ,coordinates]
    exact ⟨hf₀,by linarith only [hf₁]⟩
  · norm_num [low,high,coordinates]
    exact ⟨huLo,by linarith only [huu]⟩
  · simpa [low,high,coordinates] using And.intro hvLo hvhi
  · simpa [low,high,coordinates,σ] using And.intro hzlo hzz
  · norm_num [low,high,coordinates]
    exact ⟨hwLo,by linarith only [hww]⟩
  · norm_num [low,high,coordinates]
    exact ⟨hxlo,by linarith only [hxx]⟩
  · simpa [low,high,coordinates,σ] using And.intro halo haa
  · simpa [low,high,coordinates,σ] using And.intro fP.1 fP.2.1
  · simpa [low,high,coordinates,σ] using fP.2.2
  · simpa [low,high,coordinates,σ] using And.intro fQ.1 fQ.2.1
  · simpa [low,high,coordinates,σ] using fQ.2.2
  · simp [low,high,coordinates]

theorem Core.coordinate_clearance (W : Core h c d f X Y Z P Q) (i : Fin 5) :
    s ≤ h * (![X,Y,Z,P,Q] i).1 ∧ s ≤ c * (![X,Y,Z,P,Q] i).2 :=
  W.lowerCore.coordinate_clearance i

theorem Core.free_coords (W : Core h c d f X Y Z P Q) (i : Fin 5) :
    s ≤ (![X,Y,Z,P,Q] i).1 ∧ (![X,Y,Z,P,Q] i).1 ≤ 1 ∧
      s ≤ (![X,Y,Z,P,Q] i).2 ∧ (![X,Y,Z,P,Q] i).2 ≤ 1 :=
  W.lowerCore.free_coords i

theorem Core.axis_mesh (W : Core h c d f X Y Z P Q) :
    3*s ≤ h*Y.1 ∧ 3*s ≤ c*Y.2 ∧ 3*s ≤ h*X.1 ∧ 3*s ≤ c*Z.2 ∧
    3*s ≤ h*c-h*Z.1-c*Z.2 ∧ 3*s ≤ h*c-h*X.1-c*X.2 ∧
    s ≤ h*c-h*Y.1-c*Y.2 ∧ 2*s ≤ h*(Y.1-Z.1) ∧ 2*s ≤ c*(Y.2-X.2) :=
  W.lowerCore.axis_mesh

theorem Core.box_affine (W : Core h c d f X Y Z P Q) (huv : Y.2 ≤ Y.1) :
    Box (coordinates h c d f X Y Z P Q) ∧
    (41/200 : ℝ) ≤ X.1-X.2 ∧ (907/500 : ℝ) ≤ h+c ∧
    2*s ≤ Y.1-Z.1 ∧ 2*s ≤ Y.2-X.2 ∧ (3927/500)*s ≤ Y.1+Y.2 :=
  W.lowerCore.box_affine huv


end

end Heilbronn.Ten.OneCorner.Pentagon
