module

public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.AreaCaps
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.LineTests
public import Heilbronn.Ten.OneCorner.TwoLowerBothSides.Capacity

/-! Triangle exclusions by a supporting edge, a strict area cap, or four occupants. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralSidePair

open TwoLowerSideTop (coordinates physicalPoint)
open TwoLowerBothSides (CapacityStep edgeOutOK)
open Pentagon (labelsOK labelsOK_sound hasSign hasSign_sound insideEither insideEither_sound
  areaTriangleOK triangleCost)
open SignTrace Cover

inductive OutsideReason
  | support (a b : ℕ) (sg : Bool)
  | capacity (inside : List ℕ) (sg : Bool) (cap : ℚ) (src : CapSource)
  | four (inside : List ℕ)

/-- A capacity test verifies its occupants before considering the candidate. -/
def OutsideReason.premise (r : OutsideReason) (tb : List SFact) (t : Bracket) (p : ℕ) : Bool :=
  let (a,b,c) := t
  match r with
  | .support i j sg =>
    (p == i || p == j) && [a,b,c].all (onSide tb i j sg)
  | .capacity inside sg cap src =>
    labelsOK (a::b::c::p::inside) && decide (inside.length < 3) &&
      hasSign tb t sg && inside.all (insideEither tb t) &&
      src.check t sg cap && decide (cap < triangleCost (inside.length+1))
  | .four inside =>
    labelsOK (a::b::c::p::inside) && decide (inside.length = 3) && inside.all (insideEither tb t)

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)

private theorem inTriangle_of_edges {A B C X : Point} {sg : Bool}
    (ha : OrientHolds sg (sarea A B X)) (hb : OrientHolds sg (sarea B C X))
    (hc : OrientHolds sg (sarea C A X)) : InsideTriangle X A B C := by
  cases sg
  · right
    refine ⟨?_,?_,?_⟩
    · rw [sarea_swap₁₂ C A,neg_pos]
      exact hc
    · rw [sarea_swap₁₂ B C,neg_pos]
      exact hb
    · rw [sarea_swap₁₂ A B,neg_pos]
      exact ha
  · exact Or.inl ⟨ha,hb,hc⟩

theorem Core.outside (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {a b c p : ℕ} {r : OutsideReason}
    (hl : labelsOK [p,a,b,c] = true) (hc : r.premise tb (a,b,c) p = true)
    (hin : InsideTriangle (V p) (V a) (V b) (V c)) : False := by
  cases r with
  | support i j sg =>
    simp only [OutsideReason.premise,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
      List.all_eq_true] at hc
    have hx (ta tb tc : ℕ) (hX : InTriangle (V p) (V ta) (V tb) (V tc))
        (hs : ∀ v ∈ [ta,tb,tc], v ∈ [a,b,c]) (hn : [ta,tb,tc].Nodup) : False := by
      have hA := onSide_sound ht (hc.2 ta (hs _ (by simp)))
      have hB := onSide_sound ht (hc.2 tb (hs _ (by simp)))
      have hC := onSide_sound ht (hc.2 tc (hs _ (by simp)))
      have hoff : 0 < sgArea sg (sarea (V i) (V j) (V ta)) ∨
          0 < sgArea sg (sarea (V i) (V j) (V tb)) ∨
          0 < sgArea sg (sarea (V i) (V j) (V tc)) := by
        exact some_strict hn hA hB hC
      have h := interpolate hX (weak_of_side hA) (weak_of_side hB) (weak_of_side hC) hoff
      rcases hc.1 with e | e
      · rw [e,sarea_self₁₃] at h
        cases sg <;> simpa [OrientHolds] using h
      · rw [e,sarea_self₂₃] at h
        cases sg <;> simpa [OrientHolds] using h
    have hn := (labelsOK_sound hl).2.of_cons
    rcases hin with h | h
    · exact hx a b c h (fun v hv => hv) hn
    · exact hx a c b h (fun v hv => by
        simp [List.mem_cons] at hv ⊢
        tauto)
        ((List.Perm.cons a (List.Perm.swap ..)).nodup_iff.mp hn)
  | capacity inside sg cap src =>
    simp only [OutsideReason.premise,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨hl,hn⟩,hsg⟩,hI⟩,hs⟩,hc⟩ := hc
    obtain ⟨hLt,hnd⟩ := labelsOK_sound hl
    have hcost := S.domain.triangle_cost (ps := p::inside) (by simp; omega) hLt hnd
      (fun r hr => by
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hin
        · exact insideEither_sound ht (hI _ hr))
    have hcap := S.area_cap hs
    rw [sgArea_eq_abs (hasSign_sound ht hsg)] at hcap
    have hcontra : (cap : ℝ) < (triangleCost (inside.length+1) : ℝ) := by exact_mod_cast hc
    exact (not_lt_of_ge (hcost.trans hcap)) hcontra
  | four inside =>
    simp only [OutsideReason.premise,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
    obtain ⟨⟨hl,hn⟩,hc⟩ := hc
    obtain ⟨hLt,hnd⟩ := labelsOK_sound hl
    exact S.domain.no_four hn hLt hnd hin (fun r hr => insideEither_sound ht (hc _ hr))

def outsideOK (tb : List SFact) (r : OutsideReason) (v : CapacityStep) : Bool :=
  let (a,b,c) := v.hull
  labelsOK [v.candidate,a,b,c] && r.premise tb v.hull v.candidate &&
    ((hasSign tb v.hull true && edgeOutOK tb v true) ||
    (hasSign tb v.hull false && edgeOutOK tb v false))

theorem Core.outside_sound (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {r : OutsideReason} {v : CapacityStep}
    (hc : outsideOK tb r v = true) : SFact.Holds V v.target := by
  rcases v with ⟨⟨a,b,c⟩,ps,p,target⟩
  simp only [outsideOK,Bool.and_eq_true,Bool.or_eq_true] at hc
  obtain ⟨⟨hl,hr⟩,hedges⟩ := hc
  have no_fit := S.outside ht hl hr
  obtain ⟨hv,hn⟩ := labelsOK_sound hl
  have test (i j : ℕ) (hi : i ∈ [a,b,c]) (hj : j ∈ [a,b,c]) (hij : i ≠ j)
      (sg : Bool) (h : OrientHolds sg (sarea (V i) (V j) (V p)) → False) :
      OrientHolds (!sg) (sarea (V i) (V j) (V p)) := by
    have ni (k : ℕ) (hk : k ∈ [a,b,c]) : k ≠ p := fun e => (List.nodup_cons.mp hn).1 (e ▸ hk)
    have nz := S.domain.nonzero (hv i (List.mem_cons_of_mem _ hi)) (hv j (List.mem_cons_of_mem _ hj))
      (hv p (by simp)) hij (ni j hj) (ni i hi)
    exact orient_of_side (opposite_orient nz h)
  have abc := hn.of_cons
  simp [List.nodup_cons] at abc
  have finish (sg : Bool) (hh : edgeOutOK tb ⟨(a,b,c),ps,p,target⟩ sg = true) :
      SFact.Holds V target := by
    simp only [edgeOutOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hh
    rcases hh with (⟨⟨rfl,hb⟩,hc⟩ | ⟨⟨rfl,hc⟩,ha⟩) | ⟨⟨rfl,ha⟩,hb⟩
    · exact Bracket.fact_intro (a,b,p) (!sg) (test a b (by simp) (by simp) abc.1.1 sg
        (fun ha => no_fit (inTriangle_of_edges ha (hasSign_sound ht hb) (hasSign_sound ht hc))))
    · exact Bracket.fact_intro (b,c,p) (!sg) (test b c (by simp) (by simp) abc.2 sg
        (fun hb => no_fit (inTriangle_of_edges (hasSign_sound ht ha) hb (hasSign_sound ht hc))))
    · exact Bracket.fact_intro (c,a,p) (!sg) (test c a (by simp) (by simp) (Ne.symm abc.1.2) sg
        (fun hc => no_fit (inTriangle_of_edges (hasSign_sound ht ha) (hasSign_sound ht hb) hc)))
  exact hedges.elim (fun h => finish true h.2) (fun h => finish false h.2)

end

end Heilbronn.Ten.OneCorner.LowerCentralSidePair
