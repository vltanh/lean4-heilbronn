module

public import Heilbronn.Ten.SixBoundary.ExactHull.Boxes
public import Heilbronn.Ten.SixBoundary.TwoLowerTop.Costs
public import Heilbronn.Ten.Hulls.TriangleOccupancy
import Heilbronn.Ten.OneCorner.Pentagon.MeshBounds

/-! Actual area costs in the exact hexagonal hull. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.ExactHull

open Cert.Expr
open TwoLowerSide (physical)
open Nine.QuadrilateralHull (InQuad ConvexQuad quadArea)
open Nine.CornerFamilies (MeshLabelled triangleArea_le_half_of_mem_unitSquare)

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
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

/-- The trace certifies the stored sign at the recorded list index. -/
theorem sign_at_index {P : ℕ → Point} {facts : List Cover.SFact}
    (h : Cover.AllHold (Cover.SFact.Holds P) facts) (i : ℕ) (b : SignTrace.Bracket)
    (sg : Bool) (he : facts[i]? = some (b.fact sg)) :
    Cover.OrientHolds sg (b.eval P) :=
  b.fact_sound sg (h _ (List.mem_of_getElem? he))

/-- Read a signed actual clearance directly as its normalized box factor. -/
theorem triangleFactor_nonneg (p : TwoLowerSide.LowerData a h b c e f X) (B : Box)
    (i j k : Fin 10) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (sg : Bool) (hp : Cover.OrientHolds sg (sarea (V i) (V j) (V k))) :
    0 ≤ (triangleFactor B i j k sg 1).eval (unitCoordinates B z) := by
  simp only [triangleFactor,eval_minus,eval_signed,eval_k,eval_det]
  have h := p.area_abs i j k hij hjk hik
  cases sg
  · have hn : sarea (V i) (V j) (V k) < 0 := hp
    rw [abs_of_neg hn] at h
    norm_num [s]
    linarith only [h]
  · have hn : 0 < sarea (V i) (V j) (V k) := hp
    rw [abs_of_pos hn] at h
    norm_num [s]
    linarith only [h]

theorem box_spans {B : Box} (hbox : WithinBox B z) :
    h-a ≤ (B.hi 5 : ℝ)-(B.lo 0 : ℝ) ∧ c-b ≤ (B.hi 2 : ℝ)-(B.lo 1 : ℝ) := by
  have h₀ : (B.lo 0 : ℝ) ≤ a := (hbox 0).1
  have h₁ : (B.lo 1 : ℝ) ≤ b := (hbox 1).1
  have h₂ : c ≤ (B.hi 2 : ℝ) := (hbox 2).2
  have h₅ : h ≤ (B.hi 5 : ℝ) := (hbox 5).2
  exact ⟨sub_le_sub h₅ h₀,sub_le_sub h₂ h₁⟩

theorem Placement.lower_area_bound (p : Placement a h b c e f X) :
    8*(93/1000) ≤ h*c-a*b := by
  have hu := QuadrilateralThree.two_quad_cost (t := .affine)
    p.lower.clearance 1 0 2 3 6 7 (by decide)
    (by
      obtain ⟨_,_,_,hABH,_,_,hACH,_,_,_,_,_,hBCH,_,_,_,_,_,_,_⟩ :=
        Nine.SixBoundaryHull.anchor_triples p.lower.anchors
      have hABC := (Nine.SixBoundaryHull.anchor_triples p.lower.anchors).1
      refine ⟨?_, hABC, hBCH, ?_⟩
      · change 0 < sarea (0,h) (0,a) (b,0)
        rw [sarea_cycle (b,0) (0,h) (0,a), sarea_cycle (0,a) (b,0) (0,h)]
        exact hABH
      · change 0 < sarea (c,0) (0,h) (0,a)
        rw [sarea_cycle (0,a) (c,0) (0,h)]
        exact hACH)
    p.lower.lowerP p.lower.lowerQ
  norm_num [QuadrilateralThree.Threshold.real] at hu
  change _ ≤ sarea (0,h) (0,a) (b,0) + sarea (0,h) (b,0) (c,0) at hu
  unfold sarea at hu
  nlinarith only [hu]

theorem Placement.upper_area_bound (p : Placement a h b c e f X) :
    8*(93/1000) ≤ 1-(h-e)*(c-f) := by
  have hu := QuadrilateralThree.two_quad_cost (t := .affine)
    p.lower.clearance 1 3 4 5 8 9 (by decide) (upper_convex p.lower.anchors) p.upperR p.upperS
  norm_num [QuadrilateralThree.Threshold.real] at hu
  have he := upper_area (h := h) (c := c) (e := e) (f := f)
  change _ ≤ sarea (0,h) (c,0) (1,e) + sarea (0,h) (1,e) (f,1) at hu
  unfold quadArea at he
  linarith only [hu,he]

/-- Four strict occupants cannot lie in one actual triangle of the square. -/
theorem four_false (p : TwoLowerSide.LowerData a h b c e f X)
    (i j k r t u v : Fin 10) (hinj : Function.Injective ![i,j,k,r,t,u,v])
    (hr : InTriangle (V r) (V i) (V j) (V k)) (ht : InTriangle (V t) (V i) (V j) (V k))
    (hu : InTriangle (V u) (V i) (V j) (V k)) (hv : InTriangle (V v) (V i) (V j) (V k)) :
    False := by
  have hm : (93/2000 : ℝ) ≤ minTriangleArea ![V i,V j,V k,V r,V t,V u,V v] :=
    min_sub p.clearance _ ![i,j,k,r,t,u,v] (by decide) hinj (fun m => by fin_cases m <;> rfl)
  have hp : ∀ l : Fin 4, InTriangle (![V r,V t,V u,V v] l) (V i) (V j) (V k) := by
    intro l
    fin_cases l
    exacts [hr,ht,hu,hv]
  have hl := TriangleOccupancy.fourInteriorPointBound (V i) (V j) (V k) ![V r,V t,V u,V v]
    (by norm_num) hp hm
  have hs := triangleArea_le_half_of_mem_unitSquare _ _ _ (p.actual_square i)
    (p.actual_square j) (p.actual_square k)
  have hg : (11/5 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  linarith only [hl,hs,hg]

private theorem split_at_diagonal {A B C D U : Point} (h : InQuad U A B C D)
    (hn : sarea A C U ≠ 0) : InTriangle U A B C ∨ InTriangle U A C D := by
  rcases lt_or_gt_of_ne hn with ht | ht
  · exact Or.inl ⟨h.1,h.2.1,by rw [sarea_swap₁₂]; exact neg_pos.mpr ht⟩
  · exact Or.inr ⟨ht,h.2.2.1,h.2.2.2⟩

/-- The occupied quadrilateral in the four-point row has two occupants
already on the AEH side of its diagonal. -/
theorem aceh_cost (p : TwoLowerSide.LowerData a h b c e f X)
    (hp : InTriangle (V 6) (V 0) (V 4) (V 1))
    (hs : InTriangle (V 9) (V 0) (V 4) (V 1))
    (hq : InQuad (V 7) (V 0) (V 3) (V 4) (V 1))
    (hr : InQuad (V 8) (V 0) (V 3) (V 4) (V 1)) :
    (5927/500)*(93/1000) ≤ sarea (V 0) (V 3) (V 4) + sarea (V 0) (V 4) (V 1) := by
  rcases split_at_diagonal hq (p.area_ne 0 4 7 (by decide) (by decide) (by decide)) with hq₁ | hq₂ <;>
    rcases split_at_diagonal hr (p.area_ne 0 4 8 (by decide) (by decide) (by decide)) with hr₁ | hr₂
  · have hl := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance 0 3 4 7 8
      (by decide) hq₁ hr₁
    have hh := QuadrilateralThree.two_triangle_cost (t := .affine) p.clearance 0 4 1 6 9
      (by decide) hp hs
    norm_num [QuadrilateralThree.Threshold.real] at hl hh ⊢
    linarith only [hl,hh]
  · have hl := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance 0 3 4 7
      (by decide) hq₁
    have hh := QuadrilateralThree.three_triangle_cost (t := .affine) p.clearance 0 4 1 6 9 8
      (by decide) hp hs hr₂
    norm_num [QuadrilateralThree.Threshold.real] at hl hh ⊢
    linarith only [hl,hh]
  · have hl := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance 0 3 4 8
      (by decide) hr₁
    have hh := QuadrilateralThree.three_triangle_cost (t := .affine) p.clearance 0 4 1 6 9 7
      (by decide) hp hs hq₂
    norm_num [QuadrilateralThree.Threshold.real] at hl hh ⊢
    linarith only [hl,hh]
  · exact (four_false p 0 4 1 6 7 8 9 (by decide) hp hq₂ hr₂ hs).elim

/-- The distributed mesh gives the connector area in the printed factor. -/
theorem connector_cost (p : TwoLowerSide.LowerData a h b c e f X)
    (i j k x y w : Fin 10) (hinj : Function.Injective ![i,j,k,x,y,w])
    (hp : 0 < sarea (V i) (V j) (V k))
    (hm : MeshLabelled (V i) (V j) (V k) (V x) (V y) (V w)) :
    (2427/500)*(93/1000) ≤
      sarea (V i) (V w) (V y) + sarea (V j) (V x) (V w) + sarea (V k) (V y) (V x) := by
  have hc : (93/2000 : ℝ) ≤ minTriangleArea ![V i,V j,V k,V x,V y,V w] :=
    min_sub p.clearance _ ![i,j,k,x,y,w] (by decide) hinj (fun m => by fin_cases m <;> rfl)
  have ha := triangleArea_le_half_of_mem_unitSquare _ _ _ (p.actual_square i)
    (p.actual_square j) (p.actual_square k)
  rw [triangleArea_eq,abs_of_pos hp] at ha
  exact (OneCorner.Pentagon.mesh_bounds hp (by linarith only [ha]) hm hc).1

end Heilbronn.Ten.SixBoundary.ExactHull
