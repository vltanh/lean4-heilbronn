module

public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.Hull
public import Heilbronn.Ten.SignTrace

/-! Initial orientations from the convex octagon and the two strict central placements. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.CentralPairThreeCaps

open Nine.C1OneLowerEightHull (octagonOneEach)
open TwoLowerSideTop (coordinates physicalPoint)
open Cover SignTrace

def hullLabels : Fin 8 → ℕ := ![0,2,7,3,8,4,9,1]

def hullName (n : ℕ) : ℕ := hullLabels ⟨n%8,Nat.mod_lt _ (by decide)⟩

def hullFacts : List SFact :=
  (lexTriples 8).map (fun t => Bracket.fact (hullName t.1,hullName t.2.1,hullName t.2.2) true)

def centralFacts (i : ℕ) : List SFact :=
  [(0,2),(2,7),(7,3),(3,8),(8,4),(4,9),(9,1),(1,0),(1,2),(2,3),(3,4),(4,1)].map
    (fun (a,b) => Bracket.fact (a,b,i) true)

def initial : List SFact := hullFacts ++ centralFacts 5 ++ centralFacts 6 ++ [Bracket.fact (0,5,6) true]

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)

private theorem hull_eq (i : Fin 8) : V (hullName i.val) = octagonOneEach h c d f P Q R i := by
  fin_cases i <;> rfl

theorem Core.hull_facts (S : Core h c d f Y Z P Q R) : AllHold (SFact.Holds V) hullFacts := by
  intro s hs
  obtain ⟨⟨a,b,c⟩,ht,rfl⟩ := List.mem_map.mp hs
  obtain ⟨hab,hbc,hc⟩ := mem_lexTriples ht
  have ha₁ : a < 8 := hab.trans (hbc.trans hc)
  have hb₁ : b < 8 := hbc.trans hc
  apply Bracket.fact_intro (hullName a,hullName b,hullName c) true
  change 0 < sarea (V (hullName a)) (V (hullName b)) (V (hullName c))
  rw [hull_eq ⟨a,ha₁⟩,hull_eq ⟨b,hb₁⟩,hull_eq ⟨c,hc⟩]
  exact S.hull_convex ⟨a,ha₁⟩ ⟨b,hb₁⟩ ⟨c,hc⟩ hab hbc

private theorem Core.central_facts (S : Core h c d f Y Z P Q R) (i : Fin 5)
    (hi : i = 0 ∨ i = 1) (hp : InCell h c d f (![Y,Z,P,Q,R] i) .central) :
    AllHold (SFact.Holds V) (centralFacts (5+i.val)) := by
  have hv : V (5+i.val) = ![Y,Z,P,Q,R] i := by rcases hi with rfl | rfl <;> rfl
  have ⟨oc,cp,pd,dq,qf,fr,rh,ho⟩ := S.central_edges i hi hp
  intro s hs
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := List.mem_map.mp hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hab
  rcases hab with e | e | e | e | e | e | e | e | e | e | e | e
  all_goals cases e
  all_goals
    apply Bracket.fact_intro _ true
    simp only [Bracket.eval,OrientHolds,ite_true,hv]
  · exact oc
  · exact cp
  · exact pd
  · exact dq
  · exact qf
  · exact fr
  · exact rh
  · exact ho
  · exact hp.1
  · exact hp.2.1
  · exact hp.2.2.1
  · exact hp.2.2.2

theorem Core.initial_signs (S : Core h c d f Y Z P Q R) : AllHold (SFact.Holds V) initial := by
  apply ((S.hull_facts.append (S.central_facts 0 (Or.inl rfl) S.centralY)).append
    (S.central_facts 1 (Or.inr rfl) S.centralZ)).append
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  exact Bracket.fact_intro (0,5,6) true S.radial

end

end Heilbronn.Ten.OneCorner.CentralPairThreeCaps
