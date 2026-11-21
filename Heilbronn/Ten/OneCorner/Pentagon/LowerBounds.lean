module

public import Heilbronn.Ten.OneCorner.Pentagon.MeshBounds
import Heilbronn.Ten.OneCorner.SidePairOppositeCentral.InitialGeometry

/-! The lower mesh and the rational coordinate bounds for the exact pentagon. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.Pentagon

open Nine.CornerFamilies (MeshLabelled inTri_rot inTri_trans inside_ccw mesh_ccw meshLabelled_reverse)
open Nine.QuadrilateralHull (InQuad)
open Nine.SixBoundary (transpose)
open SidePairOppositeCentral (anchor_hull)

local notation "s" => (93 / 1000 : ℝ)

structure LowerMesh (h c : ℝ) (X Y Z : Point) : Prop where
  x_in : InTriangle X (0,0) (c,0) (0,h)
  y_in : InTriangle Y (0,0) (c,0) (0,h)
  z_in : InTriangle Z (0,0) (c,0) (0,h)
  z_in_ohy : InTriangle Z (0,h) (0,0) Y
  x_in_ocy : InTriangle X (0,0) (c,0) Y
  y_in_hcz : InTriangle Y (c,0) (0,h) Z
  x_in_ocz : InTriangle X (0,0) (c,0) Z
  y_in_hcx : InTriangle Y (c,0) (0,h) X
  z_in_ohx : InTriangle Z (0,h) (0,0) X

/-- The common lower mesh and upper points above the chord HC. -/
structure LowerCore (h c d f : ℝ) (X Y Z P Q : Point) : Prop where
  anchors : C1Anchors h c d f
  clearance : (93 / 2000 : ℝ) ≤ minTriangleArea (config h c d f ![X,Y,Z,P,Q])
  lower_mesh : MeshLabelled (0,h) (0,0) (c,0) X Y Z
  square : ∀ i, config h c d f ![X,Y,Z,P,Q] i ∈ unitSquare
  upperP : 0 < sarea (0,h) (c,0) P
  upperQ : 0 < sarea (0,h) (c,0) Q
  upper_order : sarea (0,h) P Q < 0

section
variable {h c d f : ℝ} {X Y Z P Q : Point}

local notation "V" => config h c d f ![X,Y,Z,P,Q]
local notation "O" => ((0,0) : Point)
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)

theorem lower_mesh_of_labelled (ha : C1Anchors h c d f)
    (hm : MeshLabelled H O C X Y Z) : LowerMesh h c X Y Z := by
  have a := ha
  have ho : 0 < sarea H O C := by
    simpa [sarea] using mul_pos (a.1.trans_le a.2.1) (a.2.2.2.1.trans_le a.2.2.2.2.1)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hm
  have hY := inside_ccw h₁ ho
  have hZ := inside_ccw h₂ hY.1
  have hX := inside_ccw h₃ hY.2.1
  have hz := inTri_trans hZ hY
  have hx : InTriangle X O C H := inTri_trans hX (inTri_rot hY)
  exact ⟨hx, inTri_rot hY, inTri_rot hz, hZ, hX, inside_ccw h₄ hz.2.2,
    inside_ccw h₅ hz.2.1, inside_ccw h₆ hx.2.1, inside_ccw h₇ hx.2.2⟩

theorem Core.lowerMesh (W : Core h c d f X Y Z P Q) : LowerMesh h c X Y Z :=
  lower_mesh_of_labelled W.anchors W.lower_mesh

theorem LowerCore.lowerMesh (W : LowerCore h c d f X Y Z P Q) : LowerMesh h c X Y Z :=
  lower_mesh_of_labelled W.anchors W.lower_mesh

theorem Core.square (W : Core h c d f X Y Z P Q) : ∀ i, V i ∈ unitSquare := by
  apply config_mem W.anchors
  intro i
  have w := W.lowerMesh
  have cvx : Convex ℝ unitSquare := by
    have e : unitSquare = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
      ext p
      change (0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) ↔ _
      simp only [Set.mem_prod, Set.mem_Icc]
      tauto
    rw [e]
    exact (convex_Icc _ _).prod (convex_Icc _ _)
  have into {T : Point} (hT : InCell h c d f T .lower ∨ InCell h c d f T .central) :
      T ∈ unitSquare := by
    apply convexHull_min ?_ cvx (anchor_hull W.anchors hT)
    intro T hT
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl
    · exact config_mem (X := fun _ => (0,0)) W.anchors (fun _ => ⟨le_rfl,zero_le_one,le_rfl,zero_le_one⟩) 0
    · exact config_mem (X := fun _ => (0,0)) W.anchors (fun _ => ⟨le_rfl,zero_le_one,le_rfl,zero_le_one⟩) 4
    · exact config_mem (X := fun _ => (0,0)) W.anchors (fun _ => ⟨le_rfl,zero_le_one,le_rfl,zero_le_one⟩) 1
    · exact config_mem (X := fun _ => (0,0)) W.anchors (fun _ => ⟨le_rfl,zero_le_one,le_rfl,zero_le_one⟩) 2
    · exact config_mem (X := fun _ => (0,0)) W.anchors (fun _ => ⟨le_rfl,zero_le_one,le_rfl,zero_le_one⟩) 3
  fin_cases i
  · exact into (Or.inl w.x_in)
  · exact into (Or.inl w.y_in)
  · exact into (Or.inl w.z_in)
  · exact into (Or.inr W.upper_left)
  · exact into (Or.inr W.upper_right)

theorem Core.lowerCore (W : Core h c d f X Y Z P Q) : LowerCore h c d f X Y Z P Q :=
  ⟨W.anchors,W.clearance,W.lower_mesh,W.square,
    W.upper_left.1,W.upper_right.1,W.upper_order⟩

theorem LowerCore.signed (W : LowerCore h c d f X Y Z P Q) (i j k : Fin 10)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hsg : 0 < sarea (V i) (V j) (V k)) : s ≤ sarea (V i) (V j) (V k) := by
  have hs := doubled_clearance W.clearance i j k hij hjk hik
  rwa [abs_of_pos hsg] at hs

theorem LowerCore.occupied_triangle (W : LowerCore h c d f X Y Z P Q) (i j k u : Fin 10)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hi : i ≠ u) (hj : j ≠ u) (hk : k ≠ u)
    (hin : InTriangle (V u) (V i) (V j) (V k)) : 3*s ≤ sarea (V i) (V j) (V k) :=
  Nine.OppositeCorners.three_le_of_inTriangle hin (doubled_clearance W.clearance i j u hij hj hi)
    (doubled_clearance W.clearance j k u hjk hk hj) (doubled_clearance W.clearance k i u hik.symm hi hk)

theorem LowerCore.lower_min (W : LowerCore h c d f X Y Z P Q) :
    93 / 2000 ≤ minTriangleArea ![H,O,C,X,Y,Z] :=
  min_sub W.clearance _ ![4,0,1,5,6,7] (by decide) (by decide) (by intro i; fin_cases i <;> rfl)

/-- The six factors obtained directly from the lower mesh. -/
theorem LowerCore.lower_factors (W : LowerCore h c d f X Y Z P Q) :
    (3927/500)*s ≤ h*(c-Z.1) ∧ (3927/500)*s ≤ c*(h-X.2) ∧
    (3927/500)*s ≤ h*Y.1+c*Y.2 ∧
    (2427/500)*s ≤ -sarea H Y Z - sarea O Z X + sarea C Y X ∧
    sarea Y Z X < (8/5)*s ∧ (823/1000 : ℝ) < h*c := by
  have a := W.anchors
  have hh := a.1.trans_le a.2.1
  have hc := a.2.2.2.1.trans_le a.2.2.2.2.1
  have ho : sarea H O C = h*c := by simp [sarea]
  have ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := mesh_bounds (A := H) (B := O)
    (by rw [ho]; exact mul_pos hh hc)
    (by rw [ho]; nlinarith only [mul_nonneg (sub_nonneg.mpr a.2.2.1.le) hc.le, a.2.2.2.2.2])
    W.lower_mesh W.lower_min
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [sarea] at h₂
    linarith only [h₂]
  · simp only [sarea] at h₃
    linarith only [h₃]
  · simp only [sarea] at h₄
    linarith only [h₄]
  · rw [sarea_swap₂₃ H Y Z, sarea_swap₂₃ O Z X] at h₁
    exact h₁
  · rwa [sarea_cycle Y Z X] at h₆
  · rwa [ho] at h₅

theorem Core.signed (W : Core h c d f X Y Z P Q) (i j k : Fin 10)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hsg : 0 < sarea (V i) (V j) (V k)) : s ≤ sarea (V i) (V j) (V k) :=
  W.lowerCore.signed i j k hij hjk hik hsg

theorem Core.occupied_triangle (W : Core h c d f X Y Z P Q) (i j k u : Fin 10)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hi : i ≠ u) (hj : j ≠ u) (hk : k ≠ u)
    (hin : InTriangle (V u) (V i) (V j) (V k)) : 3*s ≤ sarea (V i) (V j) (V k) :=
  W.lowerCore.occupied_triangle i j k u hij hjk hik hi hj hk hin

theorem Core.lower_min (W : Core h c d f X Y Z P Q) :
    93 / 2000 ≤ minTriangleArea ![H,O,C,X,Y,Z] :=
  W.lowerCore.lower_min

theorem Core.lower_factors (W : Core h c d f X Y Z P Q) :
    (3927/500)*s ≤ h*(c-Z.1) ∧ (3927/500)*s ≤ c*(h-X.2) ∧
    (3927/500)*s ≤ h*Y.1+c*Y.2 ∧
    (2427/500)*s ≤ -sarea H Y Z - sarea O Z X + sarea C Y X ∧
    sarea Y Z X < (8/5)*s ∧ (823/1000 : ℝ) < h*c :=
  W.lowerCore.lower_factors


end

end Heilbronn.Ten.OneCorner.Pentagon
