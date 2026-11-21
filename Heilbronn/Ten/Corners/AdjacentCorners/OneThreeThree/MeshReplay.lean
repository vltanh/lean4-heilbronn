module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.MeshBudget

/-!
# Checking a mesh deduction against the six possible labelings
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneThreeThree

open Cover SignTrace Nine.CornerFamilies

local notation "τ" => ((93 : ℝ) / 2000)

def validLabels (xs : List ℕ) : Bool := xs.all (· < 10) && decide xs.Nodup

theorem validLabels_sound {n : ℕ} (g : Fin n → ℕ) (h : validLabels (List.ofFn g) = true) :
    (∀ i, g i < 10) ∧ Function.Injective g := by
  simp only [validLabels, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨fun i => h.1 _ (List.mem_ofFn.mpr ⟨i, rfl⟩), List.nodup_ofFn.mp h.2⟩

theorem Frame.cloud_sub_floor (F : Frame) {n : ℕ} (hn : 3 ≤ n) (g : Fin n → ℕ)
    (hg : validLabels (List.ofFn g) = true) :
    τ ≤ minTriangleArea (F.cloud ∘ g) := by
  obtain ⟨bound, inj⟩ := validLabels_sound g hg
  apply min_sub F.proof_floor _ (fun i => Fin.ofNat 10 (g i)) hn _ (fun _ => rfl)
  intro i j e
  apply inj
  simpa [Fin.ofNat, Nat.mod_eq_of_lt (bound i), Nat.mod_eq_of_lt (bound j)] using congrArg Fin.val e

def meshCandidates (outer inner : Bracket) : List (List SFact) :=
  let (a,b,c) := outer
  let (x,y,z) := inner
  [meshFacts a b c x y z, meshFacts a b c x z y, meshFacts a b c y x z,
    meshFacts a b c y z x, meshFacts a b c z x y, meshFacts a b c z y x]

def compatible (tb candidate : List SFact) : Bool :=
  candidate.all fun f =>
    match lookup tb f.1 with
    | none => true
    | some s => s == f.2

theorem compatible_sound {P : ℕ → Point} {tb candidate : List SFact}
    (ht : AllHold (SFact.Holds P) tb) (hc : AllHold (SFact.Holds P) candidate) :
    compatible tb candidate = true := by
  simp only [compatible, List.all_eq_true]
  rintro ⟨t,sg⟩ hf
  cases eq : lookup tb t with
  | none => rfl
  | some s =>
    have hp := lookup_sound ht eq
    have hn := hc (t,sg) hf
    unfold SFact.Holds at hn
    cases s <;> cases sg <;> simp [OrientHolds] at hp hn ⊢ <;> linarith only [hp, hn]

def meshReady (tb : List SFact) (outer inner : Bracket) : Bool :=
  validLabels [outer.1, outer.2.1, outer.2.2, inner.1, inner.2.1, inner.2.2] &&
    hasSign tb outer true &&
    inTriangleCheck tb outer inner.1 true &&
    inTriangleCheck tb outer inner.2.1 true &&
    inTriangleCheck tb outer inner.2.2 true

set_option maxHeartbeats 700000 in
theorem actualMesh (F : Frame) {tb : List SFact} {outer inner : Bracket}
    (ht : AllHold (SFact.Holds F.cloud) tb) (hr : meshReady tb outer inner = true) :
    ∃ cand ∈ (meshCandidates outer inner).filter (compatible tb), AllHold (SFact.Holds F.cloud) cand := by
  rcases outer with ⟨a,b,c⟩
  rcases inner with ⟨x,y,z⟩
  simp only [meshReady, Bool.and_eq_true] at hr
  obtain ⟨⟨⟨⟨valid, ho⟩, hx⟩, hy⟩, hz⟩ := hr
  have hof := hasSign_sound ht ho
  have hxf := inTriangleCheck_sound ht hx
  have hyf := inTriangleCheck_sound ht hy
  have hzf := inTriangleCheck_sound ht hz
  change 0 < sarea (F.cloud a) (F.cloud b) (F.cloud c) at hof
  let labels : Fin 6 → ℕ := ![a,b,c,x,y,z]
  have hlabel : List.ofFn labels = [a,b,c,x,y,z] := by simp [labels, List.ofFn_succ]
  have mf := F.cloud_sub_floor (by decide : 3 ≤ 6) labels (by rwa [hlabel])
  let I : Fin 3 → ℕ := ![x,y,z]
  have floor : τ ≤ minTriangleArea ![F.cloud a,F.cloud b,F.cloud c,
      (F.cloud ∘ I) 0,(F.cloud ∘ I) 1,(F.cloud ∘ I) 2] := by
    have e : (![F.cloud a,F.cloud b,F.cloud c,(F.cloud ∘ I) 0,(F.cloud ∘ I) 1,
        (F.cloud ∘ I) 2] : Fin 6 → Point) = F.cloud ∘ labels := by
      funext j
      fin_cases j <;> rfl
    rwa [e]
  have dist : Distributed (F.cloud a) (F.cloud b) (F.cloud c) (F.cloud x) (F.cloud y) (F.cloud z) := by
    by_contra hd
    have cl := ClusteredTriangle.minTriangleArea_lt_of_clustered (Or.inl hxf) (Or.inl hyf) (Or.inl hzf) hd
    have cap := triangleArea_le_half_of_mem_unitSquare _ _ _ (F.cloud_square a) (F.cloud_square b) (F.cloud_square c)
    change τ ≤ minTriangleArea ![F.cloud a,F.cloud b,F.cloud c,F.cloud x,F.cloud y,F.cloud z] at floor
    linarith only [cl, cap, floor]
  obtain ⟨e, he⟩ := DistributedMesh.exists_labelled (X := F.cloud ∘ I) hof dist
    ((by norm_num : 0 < τ).trans_le floor)
  let cand := meshFacts a b c (I (e 0)) (I (e 1)) (I (e 2))
  have H : AllHold (SFact.Holds F.cloud) cand := meshFacts_sound hof he
  have cat : ∀ e : Equiv.Perm (Fin 3),
      (e 0 = 0 ∧ e 1 = 1 ∧ e 2 = 2) ∨ (e 0 = 0 ∧ e 1 = 2 ∧ e 2 = 1) ∨
      (e 0 = 1 ∧ e 1 = 0 ∧ e 2 = 2) ∨ (e 0 = 1 ∧ e 1 = 2 ∧ e 2 = 0) ∨
      (e 0 = 2 ∧ e 1 = 0 ∧ e 2 = 1) ∨ (e 0 = 2 ∧ e 1 = 1 ∧ e 2 = 0) := by decide +kernel
  refine ⟨cand, List.mem_filter.mpr ⟨?_, compatible_sound ht H⟩, H⟩
  rcases cat e with ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ |
    ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ <;> simp [cand, h0, h1, h2, I, meshCandidates]

def meshInfer (tb : List SFact) (outer inner : Bracket) (expected : SFact) : Bool :=
  meshReady tb outer inner &&
    ((meshCandidates outer inner).filter (compatible tb)).all (fun c => lookup c expected.1 == some expected.2)

theorem meshInfer_sound (F : Frame) {tb : List SFact} {outer inner : Bracket} {expected : SFact}
    (ht : AllHold (SFact.Holds F.cloud) tb) (h : meshInfer tb outer inner expected = true) :
    SFact.Holds F.cloud expected := by
  simp only [meshInfer, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨c, hc, hf⟩ := actualMesh F ht h.1
  exact lookup_sound hf (h.2 c hc)

def noMesh (tb : List SFact) (outer inner : Bracket) : Bool :=
  meshReady tb outer inner && ((meshCandidates outer inner).filter (compatible tb)).isEmpty

theorem noMesh_sound (F : Frame) {tb : List SFact} {outer inner : Bracket}
    (ht : AllHold (SFact.Holds F.cloud) tb) (h : noMesh tb outer inner = true) : False := by
  simp only [noMesh, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨c, hc, -⟩ := actualMesh F ht h.1
  simp [h.2] at hc

end Heilbronn.Ten.AdjacentCorners.OneThreeThree
