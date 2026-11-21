module

public import Heilbronn.Ten.SixBoundary.UpperSidePairTop.Signs
public import Heilbronn.Ten.IntervalCertificate
public import Heilbronn.Ten.Hulls.SquareQuadrilateralThree

/-! Occupancy costs and coordinate bounds for the IRRT sign and interval tables. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.UpperSidePairTop

open Normalization IntervalCertificate
open Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)
open TwoLowerSide (physical vertices)

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => sixConfig a h b c e f X

def coords (a h b c e f : ℝ) (X : Fin 4 → Point) (i : ℕ) : ℝ :=
  if hi : i < 14 then physical a h b c e f X ⟨i,hi⟩ else 0

def initialBox : Box :=
  [(30/163,119579/203000),(1037/10000,203/897),(93/250,609/1000),
    (6940/8963,897/1000),(1037/10000,1189441/2023000),(6940/8963,1),
    (15159/133000,907/1000),(30/163,907/1000),(10433441/20230000,1),
    (7870/8963,1),(23/25,1),(30/163,71079/157000),(381/550,9827/11000),
    (4200330/16070659,458691/863500)]

theorem Placement.initialBox_holds (p : Placement a h b c e f X) :
    initialBox.Holds (coords a h b c e f X) := by
  intro i
  by_cases hi : i < 14
  · let j : Fin 14 := ⟨i,hi⟩
    change ((initialBox.lower j : ℚ) : ℝ) ≤ coords a h b c e f X j ∧
      coords a h b c e f X j ≤ (initialBox.upper j : ℝ)
    have hlo (k : Fin 14) : initialBox.lower k = originalLower k := by fin_cases k <;> rfl
    have hhi (k : Fin 14) : initialBox.upper k = originalUpper k := by fin_cases k <;> rfl
    rw [hlo,hhi]
    simpa [coords,j.isLt] using p.initial_box j
  · unfold Box.lower Box.upper coords
    have hn : initialBox[i]? = none := List.getElem?_eq_none (by simpa [initialBox] using hi)
    simp [hi,List.getD_eq_getElem?_getD,hn]

theorem Placement.actual_square (p : Placement a h b c e f X) (i : Fin 10) : V i ∈ unitSquare := by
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

theorem Placement.signed_clearance (p : Placement a h b c e f X) (i j k : Fin 10)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (sg : Bool)
    (hs : Cover.OrientHolds sg (sarea (V i) (V j) (V k))) :
    93/1000 ≤ if sg then sarea (V i) (V j) (V k) else -sarea (V i) (V j) (V k) := by
  have hd := p.area_abs i j k hij hjk hik
  cases sg
  · change sarea (V i) (V j) (V k) < 0 at hs
    simpa only [Bool.false_eq_true,ite_false,abs_of_neg hs] using hd
  · change 0 < sarea (V i) (V j) (V k) at hs
    simpa only [ite_true,abs_of_pos hs] using hd

/-- One actual interior point requires three triangle clearances. -/
theorem Placement.one_cost (p : Placement a h b c e f X) (i j k r : Fin 10)
    (hinj : Function.Injective ![i,j,k,r])
    (hr : InTriangle (V r) (V i) (V j) (V k)) :
    279/1000 ≤ sarea (V i) (V j) (V k) := by
  have hg (u v : Fin 4) (huv : u ≠ v) (hur : u ≠ 3) (hvr : v ≠ 3) :
      93/1000 ≤ |sarea (V (![i,j,k,r] u)) (V (![i,j,k,r] v)) (V r)| :=
    p.area_abs _ _ _ (fun h => huv (hinj h)) (fun h => hvr (hinj h)) (fun h => hur (hinj h))
  have h₁ := hg 0 1 (by decide) (by decide) (by decide)
  have h₂ := hg 1 2 (by decide) (by decide) (by decide)
  have h₃ := hg 2 0 (by decide) (by decide) (by decide)
  change 93/1000 ≤ |sarea (V i) (V j) (V r)| at h₁
  change 93/1000 ≤ |sarea (V j) (V k) (V r)| at h₂
  change 93/1000 ≤ |sarea (V k) (V i) (V r)| at h₃
  rw [abs_of_pos hr.1] at h₁
  rw [abs_of_pos hr.2.1] at h₂
  rw [abs_of_pos hr.2.2] at h₃
  linarith only [h₁,h₂,h₃,sarea_add_sarea_add_sarea (V i) (V j) (V k) (V r)]

/-- The rational lower bound on a triangle with two actual interior points. -/
theorem Placement.two_cost (p : Placement a h b c e f X) (i j k r s : Fin 10)
    (hinj : Function.Injective ![i,j,k,r,s])
    (hr : InTriangle (V r) (V i) (V j) (V k))
    (hs : InTriangle (V s) (V i) (V j) (V k)) :
    347/500 ≤ sarea (V i) (V j) (V k) := by
  have hm : 93/2000 ≤ minTriangleArea ![V i,V j,V k,V r,V s] :=
    min_sub p.clearance _ ![i,j,k,r,s] (by decide) hinj (fun m => by fin_cases m <;> rfl)
  have hbound := twoInteriorPointLemma _ _ _ _ _ (Or.inl hr) (Or.inl hs)
    (93/2000) (by norm_num) hm
  rw [triangleArea_eq,abs_of_pos (inTri_pos hr)] at hbound
  have hsqrt : (433/250 : ℝ) < Real.sqrt 3 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  linarith only [hbound,hsqrt]

/-- Three actual interior points in a triangle require the six-point hull bound. -/
theorem Placement.three_cost (p : Placement a h b c e f X) (i j k r s t : Fin 10)
    (hinj : Function.Injective ![i,j,k,r,s,t])
    (hr : InTriangle (V r) (V i) (V j) (V k))
    (hs : InTriangle (V s) (V i) (V j) (V k))
    (ht : InTriangle (V t) (V i) (V j) (V k)) :
    823/1000 ≤ sarea (V i) (V j) (V k) := by
  have hm : 93/2000 ≤ minTriangleArea ![V i,V j,V k,V r,V s,V t] :=
    min_sub p.clearance _ ![i,j,k,r,s,t] (by decide) hinj (fun m => by fin_cases m <;> rfl)
  have hbound := Nine.CornerFamilies.sixPointTriangularHullTheorem _ _ _ _ _ _
    (Or.inl hr) (Or.inl hs) (Or.inl ht) (93/2000) hm
  rw [triangleArea_eq,abs_of_pos (inTri_pos hr)] at hbound
  have hsqrt : (559/250 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  linarith only [hbound,hsqrt]

/-- The rational lower bound on a quadrilateral with one actual interior point. -/
theorem Placement.one_quad_cost (p : Placement a h b c e f X) (i j k l r : Fin 10)
    (hinj : Function.Injective ![i,j,k,l,r]) (hr : InQuad (V r) (V i) (V j) (V k) (V l)) :
    449/1000 ≤ sarea (V i) (V j) (V k) + sarea (V i) (V k) (V l) := by
  have hm : 93/2000 ≤ minTriangleArea ![V i,V j,V k,V l,V r] :=
    min_sub p.clearance _ ![i,j,k,l,r] (by decide) hinj (fun m => by fin_cases m <;> rfl)
  have hb := QuadrilateralOccupancy.oneInteriorPoint (by norm_num : (0:ℝ) < 93/1000) hr
    (by linarith only [hm])
  have hsqrt : (7071/5000 : ℝ) < Real.sqrt 2 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  unfold quadArea at hb
  linarith only [hb,hsqrt]

theorem Placement.two_quad_cost (p : Placement a h b c e f X) (i j k l r s : Fin 10)
    (hinj : Function.Injective ![i,j,k,l,r,s]) (hq : ConvexQuad (V i) (V j) (V k) (V l))
    (hr : InQuad (V r) (V i) (V j) (V k) (V l))
    (hs : InQuad (V s) (V i) (V j) (V k) (V l)) :
    93/125 ≤ sarea (V i) (V j) (V k) + sarea (V i) (V k) (V l) := by
  have hm : 93/2000 ≤ minTriangleArea ![V i,V j,V k,V l,V r,V s] :=
    min_sub p.clearance _ ![i,j,k,l,r,s] (by decide) hinj (fun m => by fin_cases m <;> rfl)
  have hb := QuadrilateralOccupancy.twoInteriorPoints hq
    ⟨hr.1.le,hr.2.1.le,hr.2.2.1.le,hr.2.2.2.le⟩
    ⟨hs.1.le,hs.2.1.le,hs.2.2.1.le,hs.2.2.2.le⟩
    (show (93/1000 : ℝ)/2 ≤ minTriangleArea ![V i,V j,V k,V l,V r,V s] from by
      linarith only [hm])
  unfold quadArea at hb
  linarith only [hb]

/-- The barycentric reservations bound both signs of every actual cap-vertex test. -/
theorem Placement.barycentric_line (p : Placement a h b c e f X) (A B : Point) :
    let C₀ := sarea A B (c,0)
    let E₀ := sarea A B (1,e)
    let R₀ := sarea A B (X 2)
    min (3*C₀) (5*C₀) + min (3*E₀) (5*E₀) + min (3*R₀) (5*R₀) ≤ 11*sarea A B (X 3) ∧
      11*sarea A B (X 3) ≤ max (3*C₀) (5*C₀) + max (3*E₀) (5*E₀) + max (3*R₀) (5*R₀) := by
  obtain ⟨x,y,z,hx,hy,hz,hs,_,hline⟩ := p.barycentric
  have hh (r w : ℝ) (hl : 3 ≤ 11*w) (hu : 11*w ≤ 5) :
      min (3*r) (5*r) ≤ 11*w*r ∧ 11*w*r ≤ max (3*r) (5*r) := by
    rcases le_total 0 r with hr | hr
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hl hr),
        (mul_le_mul_of_nonneg_right hu hr).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hu hr),
        (mul_le_mul_of_nonpos_right hl hr).trans (le_max_left _ _)⟩
  have h₁ := hh (sarea A B (1,e)) x (by linarith only [hx]) (by linarith only [hy,hz,hs])
  have h₂ := hh (sarea A B (c,0)) y (by linarith only [hy]) (by linarith only [hx,hz,hs])
  have h₃ := hh (sarea A B (X 2)) z (by linarith only [hz]) (by linarith only [hx,hy,hs])
  have h₄ := congrArg (fun r : ℝ => 11*r) (hline A B)
  dsimp only at h₄ ⊢
  constructor <;> linarith only [h₁.1,h₂.1,h₃.1,h₁.2,h₂.2,h₃.2,h₄]

/-- An exact corner check gives a real bound on a signed triangle determinant. -/
theorem unsigned_le_of_corners (B : Box) (i j k : Fin 10) (sg : Bool) (F : Polynomial) (cap : ℚ)
    (he : F.eval (coords a h b c e f X) =
      if sg then sarea (V i) (V j) (V k) else -sarea (V i) (V j) (V k))
    (hm : F.multiaffine = true)
    (hc : (endpoints B.lower B.upper F.support).all (fun choice =>
      decide (F.cornerValue choice ≤ cap)) = true)
    (hbox : B.Holds (coords a h b c e f X)) :
    (if sg then sarea (V i) (V j) (V k) else -sarea (V i) (V j) (V k)) ≤ (cap : ℝ) := by
  rw [← he]
  exact F.le_of_corners hm B.lower B.upper _ cap (fun i _ => hbox i) hc

end Heilbronn.Ten.SixBoundary.UpperSidePairTop
