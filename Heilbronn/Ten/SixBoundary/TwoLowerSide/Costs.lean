module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Boxes
public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Signs

/-! Geometric bounds for the factors and clustered exclusions in the two-lower side-cap rows. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.TwoLowerSide

open Cert.Expr Cover SignTrace
open Normalization
open Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)
open Nine.CornerFamilies (Distributed FanSplit triangleArea_le_half_of_mem_unitSquare)

section
variable {a h b c e f : ℝ} {X : Fin 4 → Point} {u : Side}
local notation "V" => sixConfig a h b c e f X
local notation "z" => physical a h b c e f X

@[simp] theorem eval_point (B : Box) (i : Fin 10) :
    ((point B i).1.eval (unitCoordinates B z), (point B i).2.eval (unitCoordinates B z)) = V i := by
  fin_cases i <;> simp [point, physical, sixConfig, eval_coordinate] <;> rfl

@[simp] theorem eval_det (B : Box) (i j k : Fin 10) :
    (determinant B i j k).eval (unitCoordinates B z) = sarea (V i) (V j) (V k) := by
  simp only [determinant, eval_esarea, eval_point]

theorem eval_det_at (B : Box) (i j k : ℕ) (hi : i < 10) (hj : j < 10) (hk : k < 10) :
    (determinant B i j k).eval (unitCoordinates B z) =
      sarea (V ⟨i,hi⟩) (V ⟨j,hj⟩) (V ⟨k,hk⟩) :=
  eval_det B ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩

@[simp] theorem eval_signed (sg : Bool) (F : Cert.Expr) (v : ℕ → ℝ) :
    (signed sg F).eval v = if sg then F.eval v else -F.eval v := by
  cases sg <;> simp [signed]

theorem LowerData.actual_square (p : LowerData a h b c e f X) (i : Fin 10) : V i ∈ unitSquare := by
  obtain ⟨ha,hah,hh,hb,hbc,hc,hae,heh,hbf,hfc⟩ := p.anchors
  fin_cases i
  · exact ⟨le_rfl,zero_le_one,ha.le,(hah.trans hh).le⟩
  · exact ⟨le_rfl,zero_le_one,(ha.trans hah).le,hh.le⟩
  · exact ⟨hb.le,(hbc.trans hc).le,le_rfl,zero_le_one⟩
  · exact ⟨(hb.trans hbc).le,hc.le,le_rfl,zero_le_one⟩
  · exact ⟨zero_le_one,le_rfl,ha.le.trans hae,heh.trans hh.le⟩
  · exact ⟨hb.le.trans hbf,hfc.trans hc.le,zero_le_one,le_rfl⟩
  · exact p.square 0
  · exact p.square 1
  · exact p.square 2
  · exact p.square 3


theorem Placement.actual_square (p : Placement a h b c e f X u) (i : Fin 10) : V i ∈ unitSquare :=
  p.lowerData.actual_square i

/-- A clustered triple in an actual triangle of the physical square is impossible. -/
theorem LowerData.cluster_false (p : LowerData a h b c e f X)
    (i j k q r t : Fin 10) (hinj : Function.Injective ![i,j,k,q,r,t])
    (hQ : InTriangle (V q) (V i) (V j) (V k))
    (hR : InTriangle (V r) (V i) (V j) (V k))
    (hT : InTriangle (V t) (V i) (V j) (V k))
    (hr : InTriangle (V r) (V i) (V j) (V q))
    (ht : InTriangle (V t) (V i) (V j) (V q)) : False := by
  have hn : ¬ Distributed (V i) (V j) (V k) (V q) (V r) (V t) :=
    fun hd => hd.2.2.2.1.1 ⟨Or.inl hr, Or.inl ht⟩
  have hu := ClusteredTriangle.minTriangleArea_lt_of_clustered
    (Or.inl hQ) (Or.inl hR) (Or.inl hT) hn
  have hl : (93/2000 : ℝ) ≤ minTriangleArea ![V i,V j,V k,V q,V r,V t] :=
    min_sub p.clearance _ ![i,j,k,q,r,t] (by decide) hinj (fun m => by fin_cases m <;> rfl)
  have hs := triangleArea_le_half_of_mem_unitSquare _ _ _ (p.actual_square i)
    (p.actual_square j) (p.actual_square k)
  linarith only [hu,hl,hs]

theorem Placement.cluster_false (p : Placement a h b c e f X u)
    (i j k q r t : Fin 10) (hinj : Function.Injective ![i,j,k,q,r,t])
    (hQ : InTriangle (V q) (V i) (V j) (V k))
    (hR : InTriangle (V r) (V i) (V j) (V k))
    (hT : InTriangle (V t) (V i) (V j) (V k))
    (hr : InTriangle (V r) (V i) (V j) (V q))
    (ht : InTriangle (V t) (V i) (V j) (V q)) : False :=
  p.lowerData.cluster_false i j k q r t hinj hQ hR hT hr ht


theorem LowerData.spread_second (p : LowerData a h b c e f X)
    (i j k l x y : Fin 10) (hinj : Function.Injective ![i,j,k,l,x,y])
    (hq : ConvexQuad (V i) (V j) (V k) (V l))
    (hx : InQuad (V x) (V i) (V j) (V k) (V l))
    (hy : InQuad (V y) (V i) (V j) (V k) (V l))
    (hbd : sarea (V j) (V l) (V x) * sarea (V j) (V l) (V y) < 0)
    (hac : sarea (V i) (V k) (V x) * sarea (V i) (V k) (V y) < 0) :
    (29/5)*(93/1000) + |sarea (V j) (V x) (V y) - sarea (V l) (V x) (V y)| ≤
      sarea (V i) (V j) (V k) + sarea (V i) (V k) (V l) := by
  have hm : (93/2000 : ℝ) ≤ minTriangleArea ![V i,V j,V k,V l,V x,V y] :=
    min_sub p.clearance _ ![i,j,k,l,x,y] (by decide) hinj (fun m => by fin_cases m <;> rfl)
  have hw := (QuadrilateralSpread.abs_diagonal_spread (by norm_num : (0:ℝ) < 93/1000)
    hq hx hy hbd hac (by linarith only [hm])).1
  unfold quadArea at hw
  rw [abs_sub_comm] at hw
  have hs : (7/5:ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  linarith only [hw,hs]

theorem LowerData.spread_first (p : LowerData a h b c e f X)
    (i j k l x y : Fin 10) (hinj : Function.Injective ![j,k,l,i,x,y])
    (hq : ConvexQuad (V i) (V j) (V k) (V l))
    (hx : InQuad (V x) (V i) (V j) (V k) (V l))
    (hy : InQuad (V y) (V i) (V j) (V k) (V l))
    (hca : sarea (V k) (V i) (V x) * sarea (V k) (V i) (V y) < 0)
    (hbd : sarea (V j) (V l) (V x) * sarea (V j) (V l) (V y) < 0) :
    (29/5)*(93/1000) + |sarea (V i) (V x) (V y) - sarea (V k) (V x) (V y)| ≤
      sarea (V i) (V j) (V k) + sarea (V i) (V k) (V l) := by
  have hw := p.spread_second j k l i x y hinj
    ⟨hq.2.1,hq.2.2.1,hq.2.2.2,hq.1⟩ ⟨hx.2.1,hx.2.2.1,hx.2.2.2,hx.1⟩
    ⟨hy.2.1,hy.2.2.1,hy.2.2.2,hy.1⟩ hca hbd
  rw [abs_sub_comm] at hw
  have he : sarea (V j) (V k) (V l) + sarea (V j) (V l) (V i) =
      sarea (V i) (V j) (V k) + sarea (V i) (V k) (V l) := by
    unfold sarea
    ring
  rwa [he] at hw

theorem Placement.spread_second (p : Placement a h b c e f X u)
    (i j k l x y : Fin 10) (hinj : Function.Injective ![i,j,k,l,x,y])
    (hq : ConvexQuad (V i) (V j) (V k) (V l))
    (hx : InQuad (V x) (V i) (V j) (V k) (V l))
    (hy : InQuad (V y) (V i) (V j) (V k) (V l))
    (hbd : sarea (V j) (V l) (V x) * sarea (V j) (V l) (V y) < 0)
    (hac : sarea (V i) (V k) (V x) * sarea (V i) (V k) (V y) < 0) :
    (29/5)*(93/1000) + |sarea (V j) (V x) (V y) - sarea (V l) (V x) (V y)| ≤
      sarea (V i) (V j) (V k) + sarea (V i) (V k) (V l) :=
  p.lowerData.spread_second i j k l x y hinj hq hx hy hbd hac

theorem Placement.spread_first (p : Placement a h b c e f X u)
    (i j k l x y : Fin 10) (hinj : Function.Injective ![j,k,l,i,x,y])
    (hq : ConvexQuad (V i) (V j) (V k) (V l))
    (hx : InQuad (V x) (V i) (V j) (V k) (V l))
    (hy : InQuad (V y) (V i) (V j) (V k) (V l))
    (hca : sarea (V k) (V i) (V x) * sarea (V k) (V i) (V y) < 0)
    (hbd : sarea (V j) (V l) (V x) * sarea (V j) (V l) (V y) < 0) :
    (29/5)*(93/1000) + |sarea (V i) (V x) (V y) - sarea (V k) (V x) (V y)| ≤
      sarea (V i) (V j) (V k) + sarea (V i) (V k) (V l) :=
  p.lowerData.spread_first i j k l x y hinj hq hx hy hca hbd

theorem box_spans {B : Box} (hbox : WithinBox B z) :
    h-a ≤ (B.hi 5 : ℝ)-(B.lo 0 : ℝ) ∧ c-b ≤ (B.hi 2 : ℝ)-(B.lo 1 : ℝ) := by
  have h₀ : (B.lo 0 : ℝ) ≤ a := (hbox 0).1
  have h₁ : (B.lo 1 : ℝ) ≤ b := (hbox 1).1
  have h₂ : c ≤ (B.hi 2 : ℝ) := (hbox 2).2
  have h₅ : h ≤ (B.hi 5 : ℝ) := (hbox 5).2
  exact ⟨sub_le_sub h₅ h₀,sub_le_sub h₂ h₁⟩

private theorem gap_bound {d D x : ℝ} (hd : 0 < d) (hD : d ≤ D)
    (h : 2*(93/1000) ≤ d*x) : 2*(93/1000)/D ≤ x := by
  have hx : 0 ≤ x := (pos_of_mul_pos_right
    ((by norm_num : (0 : ℝ) < 2*(93/1000)).trans_le h) hd.le).le
  apply (div_le_iff₀ (hd.trans_le hD)).mpr
  simpa only [mul_comm x] using h.trans (mul_le_mul_of_nonneg_right hD hx)

theorem LowerData.horizontal_gap (p : LowerData a h b c e f X)
    (i j : Fin 10) (hi₀ : i ≠ 0) (hj₀ : j ≠ 0) (hi₁ : i ≠ 1) (hj₁ : j ≠ 1) (hij : i ≠ j)
    {D : ℝ} (hD : h-a ≤ D)
    (hA : 0 < sarea (V 0) (V i) (V j)) (hH : sarea (V 1) (V i) (V j) < 0) :
    2*(93/1000)/D ≤ (V i).1 - (V j).1 := by
  have ha := p.area_ge 0 i j hi₀.symm hij hj₀.symm hA
  have hh := p.area_le 1 i j hi₁.symm hij hj₁.symm hH
  change 93/1000 ≤ sarea (0,a) (V i) (V j) at ha
  change sarea (0,h) (V i) (V j) ≤ -(93/1000) at hh
  apply gap_bound (sub_pos.mpr p.anchors.2.1) hD
  unfold sarea at ha hh
  nlinarith only [ha,hh]

theorem Placement.horizontal_gap (p : Placement a h b c e f X u)
    (i j : Fin 10) (hi₀ : i ≠ 0) (hj₀ : j ≠ 0) (hi₁ : i ≠ 1) (hj₁ : j ≠ 1) (hij : i ≠ j)
    {D : ℝ} (hD : h-a ≤ D)
    (hA : 0 < sarea (V 0) (V i) (V j)) (hH : sarea (V 1) (V i) (V j) < 0) :
    2*(93/1000)/D ≤ (V i).1 - (V j).1 :=
  p.lowerData.horizontal_gap i j hi₀ hj₀ hi₁ hj₁ hij hD hA hH

theorem LowerData.vertical_gap (p : LowerData a h b c e f X)
    (i j : Fin 10) (hi₂ : i ≠ 2) (hj₂ : j ≠ 2) (hi₃ : i ≠ 3) (hj₃ : j ≠ 3) (hij : i ≠ j)
    {D : ℝ} (hD : c-b ≤ D)
    (hB : 0 < sarea (V 2) (V i) (V j)) (hC : sarea (V 3) (V i) (V j) < 0) :
    2*(93/1000)/D ≤ (V j).2 - (V i).2 := by
  have hb := p.area_ge 2 i j hi₂.symm hij hj₂.symm hB
  have hc := p.area_le 3 i j hi₃.symm hij hj₃.symm hC
  change 93/1000 ≤ sarea (b,0) (V i) (V j) at hb
  change sarea (c,0) (V i) (V j) ≤ -(93/1000) at hc
  apply gap_bound (sub_pos.mpr p.anchors.2.2.2.2.1) hD
  unfold sarea at hb hc
  nlinarith only [hb,hc]

theorem Placement.vertical_gap (p : Placement a h b c e f X u)
    (i j : Fin 10) (hi₂ : i ≠ 2) (hj₂ : j ≠ 2) (hi₃ : i ≠ 3) (hj₃ : j ≠ 3) (hij : i ≠ j)
    {D : ℝ} (hD : c-b ≤ D)
    (hB : 0 < sarea (V 2) (V i) (V j)) (hC : sarea (V 3) (V i) (V j) < 0) :
    2*(93/1000)/D ≤ (V j).2 - (V i).2 :=
  p.lowerData.vertical_gap i j hi₂ hj₂ hi₃ hj₃ hij hD hB hC


end

end Heilbronn.Ten.SixBoundary.TwoLowerSide
