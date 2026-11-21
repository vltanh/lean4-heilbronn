module

public import Heilbronn.Ten.SixBoundary.TwoLowerCaps.Setting

/-! Starting signs for the mixed cap pair and the normalized lower pair. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.TwoLowerCaps

open TwoLowerSide Cover SignTrace
open Nine.SixBoundary (InHexagon)

def lowerSigns : List SFact :=
  [6,7].flatMap fun i => hexagonEdges.map fun (j,k) => Bracket.fact (j,k,i) true

def capSigns (u : Cap) (i : ℕ) : List SFact :=
  [Bracket.fact (0,2,i) true, Bracket.fact (2,3,i) true,
    Bracket.fact (3,4,i) (decide (u ≠ .right)), Bracket.fact (4,5,i) (decide (u ≠ .top)),
    Bracket.fact (5,1,i) (decide (u ≠ .left)), Bracket.fact (1,0,i) true,
    Bracket.fact (1,4,i) (decide (u ≠ .right)), Bracket.fact (3,5,i) (decide (u = .left))]

def startingSigns (m : Model) (mixed : Bool) : List SFact :=
  anchorSigns ++ lowerSigns ++ capSigns m.first 8 ++ capSigns m.second 9 ++
    diagonalSigns mixed ++ crossSigns

section
variable {a h b c e f : ℝ} {X : Fin 4 → Point} {m : Model} {mixed : Bool}
local notation "W" => vertices a h b c e f X

/-- Actual distinct vertices cannot be collinear at the competitive clearance. -/
theorem Placement.noncollinear (p : Placement a h b c e f X m)
    (i j k : ℕ) (hi : i < 10) (hj : j < 10) (hk : k < 10)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    Bracket.eval W (i,j,k) ≠ 0 := by
  simp only [Bracket.eval,vertices,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hk]
  exact p.lower.area_ne ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ (fun h => hij (congrArg Fin.val h))
    (fun h => hjk (congrArg Fin.val h)) (fun h => hik (congrArg Fin.val h))

private theorem lowerSigns_hold (p : LowerData a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) (if mixed then .I else .II))
    (hQ : InLowerSupportCell a h b c (X 1) .II) :
    AllHold (SFact.Holds W) lowerSigns := by
  have heP : InTriangle (X 0) (0,h) (0,a) (c,0) := by
    cases mixed
    · exact hP.2
    · exact hP.2
  have inside (i : ℕ) (hi : i ∈ [6,7]) : InHexagon a h b c e f (W i) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact p.lower_in_hex 0 heP
    · exact p.lower_in_hex 1 hQ.2
  intro fact hf
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp hf
  obtain ⟨⟨j,k⟩,he,rfl⟩ := List.mem_map.mp hm
  have hh := inside i hi
  apply Bracket.fact_intro
  simp only [hexagonEdges,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with he | he | he | he | he | he <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exacts [hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2]

private theorem capSigns_hold (p : LowerData a h b c e f X) (u : Cap)
    (j : Fin 4) (i : ℕ) (hij : W i = X j) (hu : u.Outside h c e f (X j)) :
    AllHold (SFact.Holds W) (capSigns u i) := by
  obtain ⟨hab,hbc,hha⟩ := p.bottom_signs j
  have sign (r s : ℕ) (b : Bool) (ht : OrientHolds b (sarea (W r) (W s) (X j))) :
      (Bracket.fact (r,s,i) b).Holds W :=
    Bracket.fact_intro (r,s,i) b (by simpa only [Bracket.eval,hij] using ht)
  intro fact hf
  cases u
  · obtain ⟨_,_,hef,hfh,hhe,hcf,_⟩ := SidePairCases.right_signs p.anchors (p.square j) hu
    simp only [capSigns,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [sign 0 2 true hab,sign 2 3 true hbc,sign 3 4 false hu,sign 4 5 true hef,
      sign 5 1 true hfh,sign 1 0 true hha,sign 1 4 false hhe,sign 3 5 false hcf]
  · obtain ⟨_,_,hce,hfh,hhe,hcf,_⟩ := SidePairCases.top_signs p.anchors (p.square j) hu
    simp only [capSigns,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [sign 0 2 true hab,sign 2 3 true hbc,sign 3 4 true hce,sign 4 5 false hu,
      sign 5 1 true hfh,sign 1 0 true hha,sign 1 4 true hhe,sign 3 5 false hcf]
  · obtain ⟨_,_,hce,hef,hhe,hcf,_⟩ := SidePairCases.left_signs p.anchors (p.square j) hu
    simp only [capSigns,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [sign 0 2 true hab,sign 2 3 true hbc,sign 3 4 true hce,sign 4 5 true hef,
      sign 5 1 false hu,sign 1 0 true hha,sign 1 4 true hhe,sign 3 5 true hcf]

theorem startingSigns_hold (p : Placement a h b c e f X m)
    (hP : InLowerSupportCell a h b c (X 0) (if mixed then .I else .II))
    (hQ : InLowerSupportCell a h b c (X 1) .II) :
    AllHold (SFact.Holds W) (startingSigns m mixed) := by
  intro fact hf
  simp only [startingSigns,List.mem_append] at hf
  rcases hf with (((((ha | hp) | hr) | hS) | hd) | hc)
  · exact anchorSigns_hold p.lower.anchors _ ha
  · exact lowerSigns_hold p.lower hP hQ _ hp
  · exact capSigns_hold p.lower _ 2 8 rfl p.capR _ hr
  · exact capSigns_hold p.lower _ 3 9 rfl p.capS _ hS
  · exact p.lower.diagonalSigns_hold hP hQ _ hd
  · exact p.lower.crossSigns_hold _ hc

end

end Heilbronn.Ten.SixBoundary.TwoLowerCaps
