module

public import Heilbronn.Ten.OneCorner.TopPair.Geometry

/-!
# Scalar bounds for a top pair and two occupied side caps

The nontriangular cost forces both coordinates of a top point below
the cap's required clearance. The triangular cost instead yields the
fixed box used in the ledger.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopPair

open Nine.SixBoundary (transpose)
local notation "s" => (93 / 1000 : ℝ)

/-- The side-cap inequalities used in both top-hull branches. -/
structure SideWitness (c d : ℝ) (P : Point) : Prop where
  square : P ∈ unitSquare
  below : P.2 < d
  area : s ≤ d*(P.1-c)-(1-c)*P.2
  vertical : s ≤ c*P.2
  support : s ≤ c*d*(P.1-c)
  side : s ≤ d*c*(1-c)
  cost : 4*s ≤ d

theorem right_witness {h c d f : ℝ} {X : Fin 5 → Point}
    (hA : C1Anchors h c d f) (hX : ∀ i, X i ∈ unitSquare)
    (hmin : 93 / 2000 ≤ minTriangleArea (config h c d f X))
    (i : Fin 5) (hi : InCell h c d f (X i) .right) : SideWitness c d (X i) := by
  have harea := right_point_signed hmin i hi
  obtain ⟨hs,hside,hcost⟩ := right_cap_support hA hX hmin i hi
  refine ⟨hX i,(right_point_coordinates hA (hX i) hi).1,?_,
    (coord_clearance hA hX hmin i).2,hs,hside,hcost⟩
  unfold sarea at harea
  nlinarith only [harea]

theorem left_witness {h c d f : ℝ} {X : Fin 5 → Point}
    (hA : C1Anchors h c d f) (hX : ∀ i, X i ∈ unitSquare)
    (hmin : 93 / 2000 ≤ minTriangleArea (config h c d f X))
    (i : Fin 5) (hi : InCell h c d f (X i) .left) : SideWitness h f (transpose (X i)) := by
  have hm : 93 / 2000 ≤ minTriangleArea (config c h f d (transpose ∘ X)) := by
    rw [minTriangleArea_transpose]
    exact hmin
  exact right_witness (anchors_transpose hA) (fun i => unitSquare_transpose (hX i))
    hm i (inCell_transpose hi)

private theorem contact_ceiling {d f cost cap : ℝ} (hd1 : d ≤ 1) (hf : 4*s ≤ f)
    (hcost : cost ≤ (1-d)*(1-f))
    (hgap : (1-cap)*(1-4*s) < cost) : d < cap := by
  by_contra! hd
  have h₁ := mul_le_mul_of_nonneg_left (sub_le_sub_left hf 1) (sub_nonneg.mpr hd1)
  have h₂ := mul_le_mul_of_nonneg_right (sub_le_sub_left hd 1) (by norm_num : (0:ℝ) ≤ 1-4*s)
  linarith only [hgap,h₁,h₂,hcost]

private theorem side_coordinate_floors {c d capD capC floorX floorY : ℝ} {P : Point}
    (hC : 0 ≤ c) (hC1 : c ≤ 1) (hD : 0 ≤ d) (hP : SideWitness c d P)
    (hd : d ≤ capD) (H : (1 / 2 : ℝ) ≤ capC)
    (hcap : capD*capC*(1-capC) < s)
    (hx : capD*(floorX/2)^2 < s) (hy : capC*floorY < s) :
    c < capC ∧ floorX < P.1 ∧ floorY < P.2 := by
  have hC' : c < capC := by
    by_contra! hn
    have hh : c*(1-c) ≤ capC*(1-capC) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ c+capC-1 by linarith only [hn,H])]
    have h₁ := mul_le_mul_of_nonneg_right hd (mul_nonneg hC (sub_nonneg.mpr hC1))
    have h₂ := mul_le_mul_of_nonneg_left hh (hD.trans hd)
    nlinarith only [hP.side,hcap,h₁,h₂]
  have hX' : floorX < P.1 := by
    by_contra! hn
    have hquad : c*(P.1-c) ≤ P.1^2/4 := by nlinarith only [sq_nonneg (c-P.1/2)]
    have hsq := pow_le_pow_left₀ hP.square.1 hn 2
    have h₁ := mul_le_mul_of_nonneg_left hquad hD
    have h₂ := mul_le_mul_of_nonneg_right hd
      (div_nonneg (sq_nonneg P.1) (by norm_num : (0:ℝ) ≤ 4))
    have h₃ := mul_le_mul_of_nonneg_left hsq (hD.trans hd)
    nlinarith only [hP.support,hx,h₁,h₂,h₃]
  have hY' : floorY < P.2 := by
    by_contra! hn
    have hle := mul_le_mul hC'.le hn hP.square.2.2.1 (by linarith only [H])
    linarith only [hy,hP.vertical,hle]
  exact ⟨hC',hX',hY'⟩

private theorem top_coordinate_limit {d p q u v : ℝ}
    (hd : 372 / 1000 ≤ d) (hd' : d ≤ 408 / 1000)
    (hp : 954 / 1000 ≤ p)
    (hq : 143 / 1000 ≤ q)
    (hu : u ≤ 1) (hv : v ≤ 1) (hvd : d ≤ v)
    (harea : s ≤ (1-p)*(v-d)+(d-q)*(1-u)) : u < 759 / 1000 := by
  have h₁ : (1-p)*(v-d) ≤ (46/1000)*(628/1000) :=
    mul_le_mul (by linarith only [hp]) (by linarith only [hv,hd])
      (sub_nonneg.mpr hvd) (by norm_num)
  have h₂ : (d-q)*(1-u) ≤ (265/1000)*(1-u) :=
    mul_le_mul_of_nonneg_right (by linarith only [hd',hq]) (sub_nonneg.mpr hu)
  by_contra! hbad
  linarith only [harea,h₁,h₂,hbad]

/-- The nontriangular endpoint cost is incompatible with a top point
and two occupied side caps. -/
theorem nontriangular_false {h c d f : ℝ} {P T R : Point}
    (hA : C1Anchors h c d f) (hP : SideWitness c d P) (hR : SideWitness h f (transpose R))
    (hT : T ∈ unitSquare) (ht : InCell h c d f T .top)
    (hcost : 4*s ≤ (1-d)*(1-f))
    (hPDT : s ≤ sarea P (1,d) T) (hTFR : s ≤ sarea T (f,1) R)
    (hDTF : s ≤ sarea (1,d) T (f,1)) : False := by
  obtain ⟨hTx,hTy⟩ := top_position hA hT ht
  obtain ⟨hd0,hdh,hh,hf0,hfc,hc⟩ := hA
  have hh0 := hd0.trans_le hdh
  have hc0 := hf0.trans_le hfc
  have hd1 := hdh.trans hh.le
  have hf1 := hfc.trans hc.le
  have hd := contact_ceiling hd1 hR.cost hcost (by norm_num : (1-408/1000)*(1-4*s) < 4*s)
  have hf := contact_ceiling hf1 hP.cost (by simpa only [mul_comm (1-d) (1-f)] using hcost)
    (by norm_num : (1-408/1000)*(1-4*s) < 4*s)
  obtain ⟨_,hp,hq⟩ := side_coordinate_floors hc0.le hc.le hd0.le hP hd.le
    (by norm_num : (1/2:ℝ) ≤ 650/1000) (by norm_num)
    (by norm_num : (408/1000:ℝ)*(954/1000/2)^2 < s)
    (by norm_num : (650/1000:ℝ)*(143/1000) < s)
  obtain ⟨_,hr,htR⟩ := side_coordinate_floors hh0.le hh.le hf0.le hR hf.le
    (by norm_num : (1/2:ℝ) ≤ 650/1000) (by norm_num)
    (by norm_num : (408/1000:ℝ)*(954/1000/2)^2 < s)
    (by norm_num : (650/1000:ℝ)*(143/1000) < s)
  have hrx : 143 / 1000 < R.1 := htR
  have hry : 954 / 1000 < R.2 := hr
  unfold sarea at hPDT hTFR hDTF
  have hlimX := top_coordinate_limit (by linarith only [hP.cost]) hd.le hp.le hq.le
    hT.2.1 hT.2.2.2 hTy.le (by nlinarith only [hPDT])
  have hlimY := top_coordinate_limit (by linarith only [hR.cost]) hf.le hry.le hrx.le
    hT.2.2.2 hT.2.1 hTx.le (by nlinarith only [hTFR])
  nlinarith only [hDTF,hlimX,hlimY,mul_nonneg (sub_nonneg.mpr hP.cost) (sub_nonneg.mpr hTx.le),
    mul_nonneg (sub_nonneg.mpr hR.cost) (show 0 ≤ T.2-4*s by linarith only [hTy,hP.cost])]

private theorem side_height_ceiling {c d : ℝ} {P : Point} (h : SideWitness c d P)
    (hd : d ≤ 556 / 1000) (hd0 : 0 ≤ d) (hc : 372 / 1000 ≤ c) :
    P.2 ≤ 408 / 1000 := by
  have hc' := mul_le_mul_of_nonneg_left (sub_le_sub_right h.square.2.1 c) hd0
  have hy := mul_le_mul_of_nonneg_right (sub_le_sub_left hc 1) (sub_nonneg.mpr h.below.le)
  nlinarith only [h.area,hc',hy,hd]

/-- The triangular branch yields the ten coordinate intervals in the ledger. -/
theorem triangular_box {h c d f : ℝ} {P T R : Point}
    (hA : C1Anchors h c d f) (hP : SideWitness c d P) (hR : SideWitness h f (transpose R))
    (hT : T ∈ unitSquare) (hcap : 3*s ≤ (1-d)*(1-f)) (harea : 3*s ≤ sarea (1,d) T (f,1)) :
    (372/1000 ≤ h ∧ h ≤ 790/1000) ∧ (372/1000 ≤ c ∧ c ≤ 790/1000) ∧
    (372/1000 ≤ d ∧ d ≤ 556/1000) ∧ (372/1000 ≤ f ∧ f ≤ 556/1000) ∧
    (817/1000 ≤ P.1 ∧ P.1 ≤ 1) ∧ (117/1000 ≤ P.2 ∧ P.2 ≤ 408/1000) ∧
    (816/1000 ≤ T.1 ∧ T.1 ≤ 1) ∧ (816/1000 ≤ T.2 ∧ T.2 ≤ 1) ∧
    (117/1000 ≤ R.1 ∧ R.1 ≤ 408/1000) ∧ (817/1000 ≤ R.2 ∧ R.2 ≤ 1) ∧
    (3*s ≤ T.1-f) ∧ (3*s ≤ T.2-d) ∧ (3*s ≤ (1-d)*(T.1-f)) ∧ (3*s ≤ (1-f)*(T.2-d)) := by
  obtain ⟨hd0,hdh,hh,hf0,hfc,hc⟩ := hA
  have hh0 := hd0.trans_le hdh
  have hc0 := hf0.trans_le hfc
  have hd1 := hdh.trans hh.le
  have hf1 := hfc.trans hc.le
  have hd := contact_ceiling hd1 hR.cost hcap (by norm_num : (1-556/1000)*(1-4*s) < 3*s)
  have hf := contact_ceiling hf1 hP.cost (by simpa only [mul_comm (1-d) (1-f)] using hcap)
    (by norm_num : (1-556/1000)*(1-4*s) < 3*s)
  obtain ⟨hc',hp,hq⟩ := side_coordinate_floors hc0.le hc.le hd0.le hP hd.le
    (by norm_num : (1/2:ℝ) ≤ 790/1000) (by norm_num)
    (by norm_num : (556/1000:ℝ)*(817/1000/2)^2 < s)
    (by norm_num : (790/1000:ℝ)*(117/1000) < s)
  obtain ⟨hh',hr,htR⟩ := side_coordinate_floors hh0.le hh.le hf0.le hR hf.le
    (by norm_num : (1/2:ℝ) ≤ 790/1000) (by norm_num)
    (by norm_num : (556/1000:ℝ)*(817/1000/2)^2 < s)
    (by norm_num : (790/1000:ℝ)*(117/1000) < s)
  have hdl : 372/1000 ≤ d := by linarith only [hP.cost]
  have hfl : 372/1000 ≤ f := by linarith only [hR.cost]
  have hcl := hfl.trans hfc
  have hhl := hdl.trans hdh
  have hq' := side_height_ceiling hP hd.le hd0.le hcl
  have hr' : R.1 ≤ 408/1000 := side_height_ceiling hR hf.le hf0.le hhl
  have hx : 3*s ≤ (1-d)*(T.1-f) := by
    unfold sarea at harea
    nlinarith only [harea,mul_nonneg (sub_nonneg.mpr hf1) (sub_nonneg.mpr hT.2.2.2)]
  have hy : 3*s ≤ (1-f)*(T.2-d) := by
    unfold sarea at harea
    nlinarith only [harea,mul_nonneg (sub_nonneg.mpr hd1) (sub_nonneg.mpr hT.2.1)]
  have hxf := (pos_of_mul_pos_right ((by norm_num : (0:ℝ) < 3*s).trans_le hx) (sub_nonneg.mpr hd1)).le
  have hyd := (pos_of_mul_pos_right ((by norm_num : (0:ℝ) < 3*s).trans_le hy) (sub_nonneg.mpr hf1)).le
  have hu : 816/1000 ≤ T.1 := by
    linarith only [hx.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hP.cost 1) hxf),hR.cost]
  have hv : 816/1000 ≤ T.2 := by
    linarith only [hy.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hR.cost 1) hyd),hP.cost]
  have htx : 3*s ≤ T.1-f := by
    nlinarith only [hx,mul_nonneg hd0.le hxf]
  have hty : 3*s ≤ T.2-d := by
    nlinarith only [hy,mul_nonneg hf0.le hyd]
  exact ⟨⟨hhl,hh'.le⟩,⟨hcl,hc'.le⟩,⟨hdl,hd.le⟩,⟨hfl,hf.le⟩,
    ⟨hp.le,hP.square.2.1⟩,⟨hq.le,hq'⟩,⟨hu,hT.2.1⟩,⟨hv,hT.2.2.2⟩,
    ⟨htR.le,hr'⟩,⟨hr.le,hR.square.2.1⟩,htx,hty,hx,hy⟩

end Heilbronn.Ten.OneCorner.TopPair
