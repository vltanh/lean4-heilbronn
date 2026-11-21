module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.Trace

/-! Determinant and distributed-mesh factors common to both right hulls. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneThreeThree

open Cover SignTrace

theorem bracket_nonzero (F : Frame) {t : Bracket} (h : validLabels [t.1,t.2.1,t.2.2] = true) :
    t.eval F.cloud ≠ 0 := by
  let k : Fin 3 → ℕ := ![t.1,t.2.1,t.2.2]
  have q := validLabels_sound k (by simpa [k,List.ofFn_succ] using h)
  exact F.cloud_nonzero t.1 t.2.1 t.2.2 (q.1 0) (q.1 1) (q.1 2)
    (q.2.ne (by decide : (0 : Fin 3) ≠ 1)) (q.2.ne (by decide : (1 : Fin 3) ≠ 2))
    (q.2.ne (by decide : (0 : Fin 3) ≠ 2))

def meshBudgetReady (tb : List SFact) (outer inner : Bracket) : Bool :=
  (meshWords outer.1 outer.2.1 outer.2.2 inner.1 inner.2.1 inner.2.2).all (fun t => hasSign tb t true)

theorem meshBudgetReady_sound (F : Frame) {tb : List SFact} {outer inner : Bracket}
    (h : AllHold (SFact.Holds F.cloud) tb) (he : meshBudgetReady tb outer inner = true) :
    MeshBudget (F.cloud outer.1) (F.cloud outer.2.1) (F.cloud outer.2.2)
      (F.cloud inner.1) (F.cloud inner.2.1) (F.cloud inner.2.2) := by
  apply mesh_budget
  simp only [meshBudgetReady, List.all_eq_true] at he
  intro f hf
  change f ∈ (meshWords ..).map _ at hf
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hf
  exact t.fact_intro _ (hasSign_sound h (he _ ht))

def earBracket (outer inner : Bracket) (i : Fin 3) : Bracket :=
  ![(outer.1,outer.2.1,inner.2.2), (outer.2.1,outer.2.2,inner.1), (outer.2.2,outer.1,inner.2.1)] i

def connectors (outer inner : Bracket) : Bracket × Bracket × Bracket :=
  ((outer.1,inner.2.2,inner.2.1), (outer.2.1,inner.1,inner.2.2), (outer.2.2,inner.2.1,inner.1))

def middleFace (inner : Bracket) : Bracket := (inner.2.2,inner.1,inner.2.1)

end Heilbronn.Ten.AdjacentCorners.OneThreeThree
