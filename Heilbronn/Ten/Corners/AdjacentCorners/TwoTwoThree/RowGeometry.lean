module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoTwoThree.Clearances

/-!
# Shared geometric factors in the core contradiction rows
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoTwoThree

open Cert Cert.Expr Nine.TypeII Nine.CornerFamilies

local notation "σ" => ((93 : ℝ) / 1000)

/-- The prescribed evaluation of the core factors. -/
def coreCoordinates (P : Fin 10 → Point) (b l : ℝ) (p : Fin 10) (r : Fin 3 → Fin 10)
    (j k x : Fin 3) : ℕ → ℝ :=
  unitCoordinates (raw b l (P (r j)) (P (r k)) (P p) (P (r x)))

/-- The triangle factors used independently of the signs at H and F. -/
def commonTriangles : List Factor :=
  [.triangle true 2 4 6 1, .triangle true 2 4 7 1, .triangle true 2 3 4 1,
   .triangle true 2 3 7 1, .triangle true 4 5 7 1, .triangle false 2 5 7 1,
   .triangle false 0 2 6 1, .triangle true 2 3 5 3, .triangle true 5 6 7 1,
   .triangle true 0 1 2 3, .triangle true 1 2 4 1, .triangle true 1 2 3 1,
   .triangle true 1 2 6 1, .triangle true 1 5 6 1, .triangle true 1 3 4 1,
   .triangle true 3 5 7 1, .triangle true 3 4 5 1, .triangle true 3 4 6 1,
   .triangle true 3 4 7 1, .triangle false 1 6 7 1, .triangle true 0 1 6 1,
   .triangle true 1 2 7 1, .triangle true 2 3 5 1, .triangle true 0 6 7 1]

theorem core_subdivision {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    (F : CaseData P b l p r) (j k x : Fin 3) (a c d u : Fin 8)
    (hi : InTriangle (vertices b l (P (r j)) (P (r k)) (P p) (P (r x)) u)
      (vertices b l (P (r j)) (P (r k)) (P p) (P (r x)) a)
      (vertices b l (P (r j)) (P (r k)) (P p) (P (r x)) c)
      (vertices b l (P (r j)) (P (r k)) (P p) (P (r x)) d)) :
    0 ≤ (triFactor true a c d 3).eval (coreCoordinates P b l p r j k x) := by
  unfold coreCoordinates
  rw [eval_triFactor]
  simp only [ite_true, coreVertices_eq F, Rat.cast_ofNat]
  simp only [coreVertices_eq F] at hi
  exact sub_nonneg.mpr (subdivision_clearance F.floor _ _ _ _ hi)

/-- All shared triangle factors have the prescribed sign and area floor. -/
theorem common_triangles_nonneg {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    {j k x : Fin 3} {R : Point} (F : CaseData P b l p r) (S : RightSupport P b r j k x R) :
    ∀ f ∈ commonTriangles, 0 ≤ f.expression.eval (coreCoordinates P b l p r j k x) := by
  let D := ptD
  let E := ptE l
  let B := ptB b
  let H := P (r j)
  let K := P (r k)
  let C := ptC
  let L := P p
  let X := P (r x)
  have hull := anchors_convex F S
  have ltri := left_is_triangle F
  have cx := right_cell_II F S
  have px := fixed_line_signs F S
  have BFP : 0 < sarea B K L := left_above_B_ray F S k
  have BFX : 0 < sarea B K X := cx.2.2.1
  have BHF : 0 < sarea B H K := hull 2 3 4 (by decide) (by decide)
  have BHX : 0 < sarea B H X := cx.1.2.1
  have FCX : 0 < sarea K C X := cx.2.2.2
  have BCX : 0 < -sarea B C X := by rw [← sarea_swap₁₂]; exact cx.1.1
  have DBP : 0 < -sarea D B L := by
    rw [← sarea_swap₁₂]
    exact ltri.2.2
  have CPX : 0 < sarea C L X := px.2.1
  have EBF : 0 < sarea E B K := hull 1 2 4 (by decide) (by decide)
  have EBH : 0 < sarea E B H := hull 1 2 3 (by decide) (by decide)
  have EBP : 0 < sarea E B L := ltri.2.1
  have ECP : 0 < sarea E C L := lt_of_lt_of_le (by norm_num) (left_above_CE F S)
  have EHF : 0 < sarea E H K := hull 1 3 4 (by decide) (by decide)
  have HCX : 0 < sarea H C X := cx.1.2.2
  have HFC : 0 < sarea H K C := hull 3 4 5 (by decide) (by decide)
  have HFD : 0 < sarea H K D := (sarea_cycle D H K).trans_gt (hull 0 3 4 (by decide) (by decide))
  have HFE : 0 < sarea H K E := (sarea_cycle E H K).trans_gt EHF
  have HFB : 0 < sarea H K B := (sarea_cycle B H K).trans_gt BHF
  have HFP : 0 < sarea H K L := line_positive ltri HFD.le HFE.le HFB
  have HFX : 0 < sarea H K X :=
    line_positive (inTri_rot (inTri_rot cx.1)) (by rw [sarea_self₁₃]) HFC.le HFB
  have EPX : 0 < -sarea E L X := neg_pos.mpr px.2.2.2
  have DEP : 0 < sarea D E L := ltri.1
  have EBX : 0 < sarea E B X := right_above_EB F x
  have BHC : 0 < sarea B H C := hull 2 3 5 (by decide) (by decide)
  have DPX : 0 < sarea D L X := px.1
  intro f hf
  simp only [commonTriangles, List.mem_cons, List.not_mem_nil, or_false] at hf
  repeat' rcases hf with rfl | hf
  all_goals
    first
    | exact core_subdivision F j k x 0 1 2 6 ltri
    | exact core_subdivision F j k x 2 3 5 7 (inTri_rot cx.1)
    | exact core_clearance F j k x _ _ _ _ (by assumption)

/-- X is contained in BFP when F is above the oriented line PX. -/
theorem x_inside_BFP {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    {j k x : Fin 3} {R : Point} (F : CaseData P b l p r) (S : RightSupport P b r j k x R)
    (h : 0 < sarea (P (r k)) (P p) (P (r x))) :
    InTriangle (P (r x)) (ptB b) (P (r k)) (P p) := by
  refine ⟨(right_cell_II F S).2.2.1, h, ?_⟩
  rw [sarea_swap₁₂]
  exact neg_pos.mpr (fixed_line_signs F S).2.2.1

/-- X is contained in CFP when F is below the oriented line PX. -/
theorem x_inside_CPF {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    {j k x : Fin 3} {R : Point} (F : CaseData P b l p r) (S : RightSupport P b r j k x R)
    (h : sarea (P (r k)) (P p) (P (r x)) < 0) :
    InTriangle (P (r x)) ptC (P p) (P (r k)) := by
  refine ⟨(fixed_line_signs F S).2.1, ?_, (right_cell_II F S).2.2.2⟩
  rw [sarea_swap₁₂]
  exact neg_pos.mpr h

theorem right_above_EF_of_negative_PX {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    {j k x : Fin 3} {R : Point} (F : CaseData P b l p r) (S : RightSupport P b r j k x R)
    (h : sarea (P (r k)) (P p) (P (r x)) < 0) :
    0 < sarea (ptE l) (P (r k)) (P (r x)) := by
  apply line_positive (inTri_rot (x_inside_CPF F S h))
    (left_inside_DEF F S).2.1.le (by rw [sarea_self₂₃])
  exact anchors_convex F S 1 4 5 (by decide) (by decide)

end Heilbronn.Ten.AdjacentCorners.TwoTwoThree
