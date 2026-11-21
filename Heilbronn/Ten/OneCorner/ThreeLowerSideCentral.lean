module

public import Heilbronn.Ten.OneCorner.ThreeLowerSideCentral.CaseData
public import Heilbronn.Ten.OneCorner.ThreeLowerSide.BaseSigns
public import Heilbronn.Ten.OneCorner.ThreeLowerSideCentral.LocalFactors

/-! Exclusion of one side-cap and one central point above a three-point lower mesh. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.ThreeLowerSideCentral

open Pentagon ThreeLowerSide Cover SignTrace
open Nine.SixBoundary (transpose)

def model : Fin 4 → Location × Location := ![
  (.right,.central), (.central,.right), (.left,.central), (.central,.left)]

def row (i : Fin 4) (j : Fin 9) : Fin 36 :=
  ⟨9*i.val+j.val,by omega⟩

def caseSpec (p q : Location) : Spec SFact Split where
  atoms := fun _ => []
  branches := fun _ t => [[t.val.fact false],[t.val.fact true]]
  closedOK := fun fs tag => decide (tag < 61 ∧ locations tag = (p,q)) && pathFacts tag == some fs

set_option maxRecDepth 16384 in
theorem rootTrees_checked :
    ∀ (i : Fin 4) (j : Fin 9), checkTree (caseSpec (model i).1 (model i).2)
      (rootSigns j) (rootTrees (row i j)) = true := by
  decide +kernel

def leafOK (leaf : ℕ) : Bool :=
  match pathFacts leaf with
  | none => false
  | some path =>
    let (p,q) := locations leaf
    let start := startSigns p q ++ path
    let steps := trace leaf
    let last := finalSigns start steps
    (contexts start steps).all (fun u => derivationOK u.1 u.2) &&
      match geometricClosure leaf, polynomialFactors leaf with
      | some g, none => g.ok last
      | none, some factors => factors.all (factorOK p q last)
      | _, _ => false

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem leaf_checked (leaf : Fin 61) : leafOK leaf.val = true := by
  fin_cases leaf <;> decide +kernel

section
variable {h c d f : ℝ} {X Y Z P Q : Point}
local notation "V" => physicalPoint (coordinates h c d f X Y Z P Q)

private theorem leaf_false {p q : Location} (S : Frame h c d f X Y Z P Q p q) (huv : Y.2 ≤ Y.1)
    (leaf : ℕ) (path : List SFact) (hl : leaf < 61) (hmodel : locations leaf = (p,q))
    (he : pathFacts leaf = some path) (hp : AllHold (SFact.Holds V) path) : False := by
  have hv := leaf_checked ⟨leaf,hl⟩
  change leafOK leaf = true at hv
  simp only [leafOK,he,hmodel,Bool.and_eq_true,List.all_eq_true] at hv
  have hb := (S.lower.box_affine huv).1
  have hbase := S.base_signs huv
  have hVia : (contexts (startSigns p q ++ path) (trace leaf)).all
      (fun u => u.2.checkVia u.1) = true := by
    rw [List.all_eq_true]
    intro u hu
    have h := hv.1 u hu
    rcases u with ⟨u,d⟩
    cases d <;> first | rfl | exact h
  have hlast := replay_sound (hbase.append hp) hVia (fun u hu => derivation_sound S.lower (hv.1 u hu))
  rcases hg : geometricClosure leaf with _ | g <;> rcases hf : polynomialFactors leaf with _ | fs <;>
    simp only [hg,hf,Bool.false_eq_true,and_false] at hv
  · exact polynomial_false hb hf (fun f hmem => factor_nonnegative S huv hlast (List.all_eq_true.mp hv.2 f hmem))
  · exact closure_false S.lower huv hlast hv.2

theorem excluded (i : Fin 4) (S : Frame h c d f X Y Z P Q (model i).1 (model i).2)
    (huv : Y.2 ≤ Y.1) : False := by
  have hC : Nine.QuadrilateralHull.InQuad P (0,h) (c,0) (1,d) (f,1) ∨
      Nine.QuadrilateralHull.InQuad Q (0,h) (c,0) (1,d) (f,1) := by
    fin_cases i
    · exact Or.inr S.locQ
    · exact Or.inl S.locP
    · exact Or.inr S.locQ
    · exact Or.inl S.locP
  have hpos : 0 < sarea P Q (c,0) ∨ 0 < sarea P Q (1,d) ∨ 0 < sarea P Q (f,1) := by
    rcases hC with h | h
    · exact S.lower.positive_upper_anchor (Or.inl rfl) h
    · exact S.lower.positive_upper_anchor (Or.inr rfl) h
  obtain ⟨j,hj⟩ := S.lower.exists_root hpos
  let spec := caseSpec (model i).1 (model i).2
  have b {fs : List SFact} (t : Split) (sg : Bool) (hs : OrientHolds sg (t.val.eval V)) :
      ∃ br ∈ spec.branches fs t, AllHold (SFact.Holds V) br := by
    refine ⟨[t.val.fact sg],by cases sg <;> simp [spec,caseSpec],?_⟩
    intro p hp
    obtain rfl : p = t.val.fact sg := List.mem_singleton.mp hp
    exact Bracket.fact_intro t.val sg hs
  apply checkTree_sound (σ := spec) (z := fun _ => (0 : ℝ)) (fun _ => ⟨le_rfl,zero_le_one⟩)
    (fun _ _ _ he => by simp [spec,caseSpec] at he) ?_ ?_ hj (rootTrees_checked i j)
  · intro fs t _
    obtain ⟨hi,hj,hk,hij,hjk,hik⟩ := t.property
    rcases lt_or_gt_of_ne (S.lower.nonzero hi hj hk hij hjk hik) with h | h
    · exact b t false h
    · exact b t true h
  · intro fs tag hf ht
    simp only [spec,caseSpec,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ht
    exact leaf_false S huv tag fs ht.1.1 ht.1.2 ht.2 hf

end

theorem minTriangleArea_lt_of_right {h c d f : ℝ} {X : Fin 5 → Point}
    (ha : C1Anchors h c d f) (hs : ∀ i, X i ∈ unitSquare)
    (hl : cellCount h c d f X .lower = 3) (hr : 0 < cellCount h c d f X .right)
    (hcentral : 0 < cellCount h c d f X .central) : minTriangleArea (config h c d f X) < 93/2000 := by
  by_contra! hm
  obtain ⟨U,Y,Z,P,Q,S | S⟩ := exists_mixed_frame
    (p := .right) (q := .central) (by decide) ha hs hm hl hr hcentral
  · rcases le_total Y.2 Y.1 with huv | huv
    · exact excluded 0 S huv
    · rcases S.transpose_ordered with S | S
      · exact excluded 2 S huv
      · exact excluded 3 S huv
  · rcases le_total Y.2 Y.1 with huv | huv
    · exact excluded 1 S huv
    · rcases S.transpose_ordered with S | S
      · exact excluded 3 S huv
      · exact excluded 2 S huv

end Heilbronn.Ten.OneCorner.ThreeLowerSideCentral
