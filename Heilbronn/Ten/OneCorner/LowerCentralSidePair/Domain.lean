module

public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.Setting
public import Heilbronn.Ten.Hulls.ThresholdCosts
public import Heilbronn.Ten.Hulls.TriangleOccupancy
public import Heilbronn.Ten.OneCorner.Pentagon.FactorGeometry

/-! Minimum-area and occupancy consequences for selected actual labels. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralSidePair

open TwoLowerSideTop (coordinates physicalPoint)
open Pentagon (atLabels triangleCost quadCost σ areaTriangleOK areaQuadOK labelsOK_sound
  hasSign_sound triangleInside_sound quadConvex_sound quadInside_sound QuadLabels)
open Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)
open Cover SignTrace

structure Domain (V : ℕ → Point) : Prop where
  min_physical : 93/2000 ≤ minTriangleArea (fun i : Fin 10 => V i.val)
  square_physical : ∀ i : Fin 10, V i.val ∈ unitSquare

theorem Core.domain {h c d f : ℝ} {Y Z P Q R : Point} (S : Core h c d f Y Z P Q R) :
    Domain (physicalPoint (coordinates h c d f Y Z P Q R)) := ⟨S.min_physical,S.square_physical⟩

section
variable {V : ℕ → Point}

theorem Domain.selection (S : Domain V) (labels : List ℕ)
    (hsize : 3 ≤ labels.length) (hLt : ∀ j ∈ labels, j < 10) (hnd : labels.Nodup) :
    93/2000 ≤ minTriangleArea (atLabels V labels) := by
  let sel (i : Fin labels.length) : Fin 10 := ⟨labels.get i,hLt _ (List.get_mem _ _)⟩
  have hsel : Function.Injective sel := fun _ _ he => hnd.injective_get (congrArg Fin.val he)
  exact min_sub S.min_physical _ sel hsize hsel (fun _ => rfl)

theorem Domain.nonzero (S : Domain V) {a b c : ℕ} (ha : a < 10) (hb : b < 10) (hc : c < 10)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : sarea (V a) (V b) (V c) ≠ 0 :=
  sarea_ne_zero_of_min_pos ((by norm_num : (0:ℝ) < 93/2000).trans_le S.min_physical)
    ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ (fun e => hab (congrArg Fin.val e))
    (fun e => hbc (congrArg Fin.val e)) (fun e => hac (congrArg Fin.val e))

theorem Domain.abs_clearance (S : Domain V) {a b c : ℕ} (ha : a < 10) (hb : b < 10) (hc : c < 10)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : (93/1000 : ℝ) ≤ |sarea (V a) (V b) (V c)| := by
  have hm := area_of_le_min S.min_physical ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩
    (fun e => hab (congrArg Fin.val e)) (fun e => hbc (congrArg Fin.val e))
    (fun e => hac (congrArg Fin.val e))
  change 93/2000 ≤ |sarea (V a) (V b) (V c)|/2 at hm
  linarith only [hm]

theorem Domain.selection_square (S : Domain V) (labels : List ℕ)
    (hLt : ∀ j ∈ labels, j < 10) (i : Fin labels.length) :
    atLabels V labels i ∈ unitSquare :=
  S.square_physical ⟨labels.get i,hLt _ (List.get_mem _ _)⟩

/-- The four triangle costs used in the exact-pentagon proof. -/
theorem Domain.triangle_cost (S : Domain V) {a b c : ℕ} {ps : List ℕ}
    (hk : ps.length ≤ 3) (hLt : ∀ j ∈ a::b::c::ps, j < 10) (hnd : (a::b::c::ps).Nodup)
    (hinside : ∀ j ∈ ps, InsideTriangle (V j) (V a) (V b) (V c)) :
    (triangleCost ps.length : ℝ) ≤ |sarea (V a) (V b) (V c)| := by
  have hm := S.selection (a::b::c::ps) (by simp) hLt hnd
  rcases ps with _ | ⟨p,_ | ⟨q,_ | ⟨r,_ | ⟨j,js⟩⟩⟩⟩
  · have he : atLabels V [a,b,c] = ![V a,V b,V c] := by funext i; fin_cases i <;> rfl
    rw [he] at hm
    simpa [triangleCost,σ] using ThresholdCosts.triangle_zero hm
  · have he : atLabels V [a,b,c,p] = ![V a,V b,V c,V p] := by funext i; fin_cases i <;> rfl
    rw [he] at hm
    simpa [triangleCost,σ] using ThresholdCosts.triangle_one (hinside p (by simp)) hm
  · have he : atLabels V [a,b,c,p,q] = ![V a,V b,V c,V p,V q] := by funext i; fin_cases i <;> rfl
    rw [he] at hm
    simpa [triangleCost] using ThresholdCosts.triangle_two (hinside p (by simp)) (hinside q (by simp)) hm
  · have he : atLabels V [a,b,c,p,q,r] = ![V a,V b,V c,V p,V q,V r] := by funext i; fin_cases i <;> rfl
    rw [he] at hm
    simpa [triangleCost] using ThresholdCosts.triangle_three
      (hinside p (by simp)) (hinside q (by simp)) (hinside r (by simp)) hm
  · simp at hk; omega

/-- The seven-point square-specific quadrilateral theorem supplies the three-occupant cost. -/
theorem Domain.quad_cost (S : Domain V) {a b c d : ℕ} {ps : List ℕ}
    (hk : 1 ≤ ps.length ∧ ps.length ≤ 3)
    (hLt : ∀ j ∈ a::b::c::d::ps, j < 10) (hnd : (a::b::c::d::ps).Nodup)
    (hquad : ConvexQuad (V a) (V b) (V c) (V d))
    (hinside : ∀ j ∈ ps, InQuad (V j) (V a) (V b) (V c) (V d)) :
    (quadCost ps.length : ℝ) ≤ 2*quadArea (V a) (V b) (V c) (V d) := by
  have hm := S.selection (a::b::c::d::ps) (by simp) hLt hnd
  rcases ps with _ | ⟨p,_ | ⟨q,_ | ⟨r,_ | ⟨j,js⟩⟩⟩⟩
  · simp at hk
  · have he : atLabels V [a,b,c,d,p] = ![V a,V b,V c,V d,V p] := by funext i; fin_cases i <;> rfl
    rw [he] at hm
    simpa [quadCost] using ThresholdCosts.quad_one (hinside p (by simp)) hm
  · have he : atLabels V [a,b,c,d,p,q] = ![V a,V b,V c,V d,V p,V q] := by funext i; fin_cases i <;> rfl
    rw [he] at hm
    simpa [quadCost,σ] using ThresholdCosts.quad_two hquad (hinside p (by simp)) (hinside q (by simp)) hm
  · have he : atLabels V [a,b,c,d,p,q,r] = ![V a,V b,V c,V d,V p,V q,V r] := by funext i; fin_cases i <;> rfl
    rw [he] at hm
    have hsq := S.selection_square [a,b,c,d,p,q,r] hLt
    rw [he] at hsq
    simpa [quadCost] using ThresholdCosts.quad_three hquad
      (hinside p (by simp)) (hinside q (by simp)) (hinside r (by simp)) hsq hm
  · simp at hk; omega


theorem Domain.triangle_checked (S : Domain V) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {t : Bracket} {sg : Bool} {ps : List ℕ}
    (hf : areaTriangleOK tb t sg ps = true) :
    (triangleCost ps.length : ℝ) ≤ sgArea sg (t.eval V) := by
  rcases t with ⟨a,b,c⟩
  simp only [areaTriangleOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hf
  obtain ⟨⟨⟨hLab,hk⟩,hsg⟩,hIn⟩ := hf
  obtain ⟨hb,hn⟩ := labelsOK_sound hLab
  rw [sgArea_eq_abs (hasSign_sound ht hsg)]
  exact S.triangle_cost hk hb hn (fun j hj => triangleInside_sound ht (hIn j hj))

theorem Domain.quad_checked (S : Domain V) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {q : QuadLabels} {ps : List ℕ}
    (hf : areaQuadOK tb q true ps = true) :
    (quadCost ps.length : ℝ) ≤ 2*quadArea (V q.1) (V q.2.1) (V q.2.2.1) (V q.2.2.2) := by
  rcases q with ⟨a,b,c,d⟩
  simp only [areaQuadOK,ite_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hf
  obtain ⟨⟨⟨hLab,hk⟩,hq⟩,hIn⟩ := hf
  obtain ⟨hb,hn⟩ := labelsOK_sound hLab
  exact S.quad_cost hk hb hn (quadConvex_sound ht hq) (fun j hj => quadInside_sound ht (hIn j hj))

theorem Domain.no_four (S : Domain V) {a b c r : ℕ} {ps : List ℕ}
    (hsize : ps.length = 3) (hlt : ∀ j ∈ a::b::c::r::ps, j < 10)
    (hnd : (a::b::c::r::ps).Nodup)
    (hr : InsideTriangle (V r) (V a) (V b) (V c))
    (hin : ∀ j ∈ ps, InsideTriangle (V j) (V a) (V b) (V c)) : False := by
  rcases ps with _ | ⟨u,_ | ⟨v,_ | ⟨w,_ | ⟨p,ps⟩⟩⟩⟩
  all_goals try simp at hsize
  have hm := S.selection [a,b,c,r,u,v,w] (by simp) hlt hnd
  let W : Fin 4 → Point := ![V r,V u,V v,V w]
  have he : atLabels V [a,b,c,r,u,v,w] = Nine.CornerFamilies.sevenConfig (V a) (V b) (V c) W := by
    funext i
    fin_cases i <;> rfl
  rw [he] at hm
  have hA := S.square_physical ⟨a,hlt _ (by simp)⟩
  have hB := S.square_physical ⟨b,hlt _ (by simp)⟩
  have hC := S.square_physical ⟨c,hlt _ (by simp)⟩
  have hg := Nine.CornerFamilies.triangleArea_le_half_of_mem_unitSquare (V a) (V b) (V c) hA hB hC
  have hroot : (11/5 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hp (i : Fin 4) : InsideTriangle (W i) (V a) (V b) (V c) := by
    fin_cases i
    · exact hr
    · exact hin u (by simp)
    · exact hin v (by simp)
    · exact hin w (by simp)
  rcases hr with hr | hr
  · have hh := TriangleOccupancy.fourInteriorPointBound (V a) (V b) (V c) W (by norm_num)
      (fun i => Nine.CornerFamilies.inside_ccw (hp i) (inTri_pos hr)) hm
    linarith only [hg,hroot,hh]
  · have hm' : 93/2000 ≤ minTriangleArea (Nine.CornerFamilies.sevenConfig (V a) (V c) (V b) W) :=
      min_sub' hm _ (![0,2,1,3,4,5,6] : Fin 7 → Fin 7) ![0,2,1,3,4,5,6]
        (by decide) (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
    have hh := TriangleOccupancy.fourInteriorPointBound (V a) (V c) (V b) W (by norm_num)
      (fun i => Nine.CornerFamilies.inside_ccw (Or.symm (hp i)) (inTri_pos hr)) hm'
    rw [triangleArea_swap₂₃] at hh
    linarith only [hg,hroot,hh]


end

end Heilbronn.Ten.OneCorner.LowerCentralSidePair
