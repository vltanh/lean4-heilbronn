module

public import Heilbronn.Ten.OneCorner.Pentagon.LineRoots
public import Heilbronn.Ten.Hulls.ThresholdCosts

/-! Actual point selections and the occupancy factors of the pentagon rows. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.Pentagon

open Cover SignTrace Cert.Expr
open Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)

section
variable {h c d f : ℝ} {X Y Z P Q : Point}
local notation "z" => coordinates h c d f X Y Z P Q
local notation "V" => physicalPoint z
local notation "s" => (93 / 1000 : ℝ)

def atLabels (w : ℕ → Point) (labels : List ℕ) : Fin labels.length → Point :=
  w ∘ labels.get

theorem LowerCore.selection (S : LowerCore h c d f X Y Z P Q) (labels : List ℕ)
    (hsize : 3 ≤ labels.length) (hLt : ∀ j ∈ labels, j < 10) (hnd : labels.Nodup) :
    93 / 2000 ≤ minTriangleArea (atLabels V labels) := by
  let sel (i : Fin labels.length) : Fin 10 :=
    ⟨labels.get i,hLt _ (List.get_mem _ _)⟩
  have hsel : Function.Injective sel := fun _ _ he => hnd.injective_get (congrArg Fin.val he)
  exact min_sub S.min_physical _ sel hsize hsel (fun _ => rfl)

theorem LowerCore.selection_square (S : LowerCore h c d f X Y Z P Q) (labels : List ℕ)
    (hLt : ∀ j ∈ labels, j < 10) (i : Fin labels.length) :
    atLabels V labels i ∈ unitSquare :=
  S.square_physical ⟨labels.get i,hLt _ (List.get_mem _ _)⟩

/-- The four triangle costs used in the exact-pentagon proof. -/
theorem LowerCore.triangle_cost (S : LowerCore h c d f X Y Z P Q) {a b c : ℕ} {ps : List ℕ}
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

/-- A signed triangle factor uses the actual occupancy count. -/
theorem LowerCore.triangle_nonnegative (S : LowerCore h c d f X Y Z P Q) (a b c : ℕ) (sg : Bool) (ps : List ℕ)
    (hk : ps.length ≤ 3) (hLt : ∀ j ∈ a::b::c::ps, j < 10) (hnd : (a::b::c::ps).Nodup)
    (hs : OrientHolds sg (sarea (V a) (V b) (V c)))
    (hinside : ∀ j ∈ ps, InsideTriangle (V j) (V a) (V b) (V c)) :
    0 ≤ (Factor.expr (.triangle (a,b,c) sg ps)).eval (unitCoordinates z) := by
  have hcost := S.triangle_cost hk hLt hnd hinside
  rw [← sgArea_eq_abs hs] at hcost
  cases sg <;> simp [Factor.expr,signedExpr,Bracket.eval,sgArea] at hcost ⊢ <;> linarith only [hcost]

/-- The seven-point square-specific quadrilateral theorem supplies the three-occupant cost. -/
theorem LowerCore.quad_cost (S : LowerCore h c d f X Y Z P Q) {a b c d : ℕ} {ps : List ℕ}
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

/-- Reversing a clockwise cyclic list gives the same doubled area with positive sign. -/
theorem LowerCore.quad_nonnegative (S : LowerCore h c d f X Y Z P Q) (a b c d : ℕ) (sg : Bool) (ps : List ℕ)
    (hk : 1 ≤ ps.length ∧ ps.length ≤ 3)
    (hLt : ∀ j ∈ a::(if sg then b else d)::c::(if sg then d else b)::ps, j < 10)
    (hnd : (a::(if sg then b else d)::c::(if sg then d else b)::ps).Nodup)
    (hquad : ConvexQuad (V a) (V (if sg then b else d)) (V c) (V (if sg then d else b)))
    (hinside : ∀ j ∈ ps, InQuad (V j) (V a) (V (if sg then b else d)) (V c) (V (if sg then d else b))) :
    0 ≤ (Factor.expr (.quad (a,b,c,d) sg ps)).eval (unitCoordinates z) := by
  have hc := S.quad_cost hk hLt hnd hquad hinside
  cases sg <;> simp [Factor.expr,quadExpr,signedExpr,Bracket.eval,quadArea] at hc ⊢
  · rw [sarea_swap₂₃ (V a) (V c) (V d),sarea_swap₂₃ (V a) (V b) (V c)] at hc
    linarith only [hc]
  · linarith only [hc]

theorem Core.selection (S : Core h c d f X Y Z P Q) (labels : List ℕ)
    (hsize : 3 ≤ labels.length) (hLt : ∀ j ∈ labels, j < 10) (hnd : labels.Nodup) :
    93 / 2000 ≤ minTriangleArea (atLabels V labels) :=
  S.lowerCore.selection labels hsize hLt hnd

theorem Core.selection_square (S : Core h c d f X Y Z P Q) (labels : List ℕ)
    (hLt : ∀ j ∈ labels, j < 10) (i : Fin labels.length) :
    atLabels V labels i ∈ unitSquare :=
  S.lowerCore.selection_square labels hLt i

theorem Core.triangle_cost (S : Core h c d f X Y Z P Q) {a b c : ℕ} {ps : List ℕ}
    (hk : ps.length ≤ 3) (hLt : ∀ j ∈ a::b::c::ps, j < 10) (hnd : (a::b::c::ps).Nodup)
    (hinside : ∀ j ∈ ps, InsideTriangle (V j) (V a) (V b) (V c)) :
    (triangleCost ps.length : ℝ) ≤ |sarea (V a) (V b) (V c)| :=
  S.lowerCore.triangle_cost hk hLt hnd hinside

theorem Core.triangle_nonnegative (S : Core h c d f X Y Z P Q) (a b c : ℕ) (sg : Bool) (ps : List ℕ)
    (hk : ps.length ≤ 3) (hLt : ∀ j ∈ a::b::c::ps, j < 10) (hnd : (a::b::c::ps).Nodup)
    (hs : OrientHolds sg (sarea (V a) (V b) (V c)))
    (hinside : ∀ j ∈ ps, InsideTriangle (V j) (V a) (V b) (V c)) :
    0 ≤ (Factor.expr (.triangle (a,b,c) sg ps)).eval (unitCoordinates z) :=
  S.lowerCore.triangle_nonnegative a b c sg ps hk hLt hnd hs hinside

theorem Core.quad_cost (S : Core h c d f X Y Z P Q) {a b c d : ℕ} {ps : List ℕ}
    (hk : 1 ≤ ps.length ∧ ps.length ≤ 3)
    (hLt : ∀ j ∈ a::b::c::d::ps, j < 10) (hnd : (a::b::c::d::ps).Nodup)
    (hquad : ConvexQuad (V a) (V b) (V c) (V d))
    (hinside : ∀ j ∈ ps, InQuad (V j) (V a) (V b) (V c) (V d)) :
    (quadCost ps.length : ℝ) ≤ 2*quadArea (V a) (V b) (V c) (V d) :=
  S.lowerCore.quad_cost hk hLt hnd hquad hinside

theorem Core.quad_nonnegative (S : Core h c d f X Y Z P Q) (a b c d : ℕ) (sg : Bool) (ps : List ℕ)
    (hk : 1 ≤ ps.length ∧ ps.length ≤ 3)
    (hLt : ∀ j ∈ a::(if sg then b else d)::c::(if sg then d else b)::ps, j < 10)
    (hnd : (a::(if sg then b else d)::c::(if sg then d else b)::ps).Nodup)
    (hquad : ConvexQuad (V a) (V (if sg then b else d)) (V c) (V (if sg then d else b)))
    (hinside : ∀ j ∈ ps, InQuad (V j) (V a) (V (if sg then b else d)) (V c) (V (if sg then d else b))) :
    0 ≤ (Factor.expr (.quad (a,b,c,d) sg ps)).eval (unitCoordinates z) :=
  S.lowerCore.quad_nonnegative a b c d sg ps hk hLt hnd hquad hinside


end
end Heilbronn.Ten.OneCorner.Pentagon
