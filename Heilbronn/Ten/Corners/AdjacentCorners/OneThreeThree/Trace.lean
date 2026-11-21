module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.MeshReplay
public import Heilbronn.Ten.Hulls.TriangleOccupancy

/-!
# The Plücker and distributed-mesh rules of the triangular tables
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneThreeThree

open Cover SignTrace

local notation "τ" => ((93 : ℝ) / 2000)

/-- A line of the printed sign trace. The sign to be proved is part of the input. -/
inductive Step
  | plucker (p : Plucker) (expected : SFact)
  | mesh (outer inner : Bracket) (expected : SFact)

def Step.expected : Step → SFact
  | .plucker _ f | .mesh _ _ f => f

def Step.check (tb : List SFact) : Step → Bool
  | .plucker p expected => p.infer tb == some expected
  | .mesh outer inner expected => meshInfer tb outer inner expected

theorem Step.sound (F : Frame) {tb : List SFact} {step : Step}
    (h : AllHold (SFact.Holds F.cloud) tb) (hc : step.check tb = true) :
    SFact.Holds F.cloud step.expected := by
  cases step with
  | plucker p f => exact Plucker.infer_sound h (beq_iff_eq.mp hc)
  | mesh outer inner f => exact meshInfer_sound F h hc

def checkTrace (tb : List SFact) : List Step → Option (List SFact)
  | [] => some tb
  | step :: rest => if step.check tb then checkTrace (step.expected :: tb) rest else none

theorem trace_sound (F : Frame) {initial final : List SFact} {steps : List Step}
    (h : AllHold (SFact.Holds F.cloud) initial) (hc : checkTrace initial steps = some final) :
    AllHold (SFact.Holds F.cloud) final := by
  induction steps generalizing initial with
  | nil =>
    have eq : initial = final := by simpa [checkTrace] using hc
    rwa [← eq]
  | cons step rest ih =>
    simp only [checkTrace] at hc
    split_ifs at hc with hs
    apply ih ?_ hc
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact step.sound F h hs
    · exact h f hf

def fourCheck (tb : List SFact) (t : Bracket) (inside : Fin 4 → ℕ) (sg : Bool) : Bool :=
  validLabels ([t.1, t.2.1, t.2.2] ++ List.ofFn inside) &&
    (List.ofFn inside).all fun i => inTriangleCheck tb t i sg

theorem fourCheck_sound (F : Frame) {tb : List SFact} {t : Bracket} {inside : Fin 4 → ℕ} {sg : Bool}
    (h : AllHold (SFact.Holds F.cloud) tb) (hc : fourCheck tb t inside sg = true) : False := by
  simp only [fourCheck, Bool.and_eq_true, List.all_eq_true] at hc
  let labels := Fin.append (![t.1,t.2.1,t.2.2] : Fin 3 → ℕ) inside
  have idx : List.ofFn labels = [t.1, t.2.1, t.2.2] ++ List.ofFn inside := by
    unfold labels
    rw [List.ofFn_fin_append]
    rfl
  have floor := F.cloud_sub_floor (by decide : 3 ≤ 7) labels (by rw [idx]; exact hc.1)
  let points : Fin 4 → Point := F.cloud ∘ inside
  have hm : τ ≤ minTriangleArea (Nine.CornerFamilies.sevenConfig (F.cloud t.1) (F.cloud t.2.1) (F.cloud t.2.2) points) := by
    have e : Nine.CornerFamilies.sevenConfig (F.cloud t.1) (F.cloud t.2.1) (F.cloud t.2.2) points =
        F.cloud ∘ labels := by
      funext i
      fin_cases i <;> rfl
    rwa [e]
  have cap := Nine.CornerFamilies.triangleArea_le_half_of_mem_unitSquare _ _ _
    (F.cloud_square t.1) (F.cloud_square t.2.1) (F.cloud_square t.2.2)
  have bound (U V W : Point) {X : Fin 4 → Point} (hs : ∀ i, InTriangle (X i) U V W)
      (ha : triangleArea U V W ≤ 1 / 2)
      (hf : τ ≤ minTriangleArea (Nine.CornerFamilies.sevenConfig U V W X)) : False := by
    have q := TriangleOccupancy.fourInteriorPointBound U V W X (by norm_num : 0 < τ) hs hf
    have r : (559 / 250 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    linarith only [ha,q,r]
  cases sg
  · have H (i : Fin 4) : InTriangle (points i) (F.cloud t.1) (F.cloud t.2.2) (F.cloud t.2.1) := by
      have sign := hc.2 (inside i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
      simp only [inTriangleCheck, Bool.and_eq_true] at sign
      have l := hasSign_sound h sign.1.1
      have m := hasSign_sound h sign.1.2
      have n := hasSign_sound h sign.2
      exact ⟨by rw [sarea_swap₁₂]; exact neg_pos.mpr n,
        by rw [sarea_swap₁₂]; exact neg_pos.mpr m,
        by rw [sarea_swap₁₂]; exact neg_pos.mpr l⟩
    rw [← triangleArea_swap₂₃] at cap
    apply bound _ _ _ H cap
    exact min_sub hm _ ![0,2,1,3,4,5,6] (by decide) (by decide) (by intro i; fin_cases i <;> rfl)
  · exact bound _ _ _ (fun i => inTriangleCheck_sound h (hc.2 _ (List.mem_ofFn.mpr ⟨i, rfl⟩))) cap hm

end Heilbronn.Ten.AdjacentCorners.OneThreeThree
