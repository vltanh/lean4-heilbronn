module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Geometry
public import Heilbronn.Ten.SignTrace

/-! Initial orientation facts and the checked determinant deductions. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.TwoLowerSide

open Cover SignTrace
open Nine.SixBoundary (InHexagon)

def vertices (a h b c e f : ℝ) (X : Fin 4 → Point) (i : ℕ) : Point :=
  sixConfig a h b c e f X ⟨i % 10, Nat.mod_lt _ (by decide)⟩

def anchorLabel (i : ℕ) : ℕ := [0,2,3,4,5,1][i]?.getD 0

def anchorSigns : List SFact :=
  (lexTriples 6).map fun (i,j,k) => Bracket.fact (anchorLabel i, anchorLabel j, anchorLabel k) true

def hexagonEdges : List (ℕ × ℕ) := [(0,2),(2,3),(3,4),(4,5),(5,1),(1,0)]

def interiorSigns : List SFact :=
  [6,7,8].flatMap fun i => hexagonEdges.map fun (a,b) => Bracket.fact (a,b,i) true

def exteriorSigns (u : Side) : List SFact :=
  [orient 0 2 9 true, orient 2 3 9 true, orient 3 4 9 (u == .left),
    orient 4 5 9 true, orient 5 1 9 (u == .right), orient 1 0 9 true,
    orient 1 4 9 (u == .left), orient 3 5 9 (u == .left)]

def diagonalSigns (mixed : Bool) : List SFact :=
  [orient 1 3 6 false, orient 1 3 7 false, orient 1 3 8 true, orient 1 3 9 true,
    orient 0 3 6 true, orient 0 3 7 true, orient 1 2 6 (!mixed), orient 1 2 7 true]

def lowerUpperPairs : List (ℕ × ℕ) := [(6,8),(6,9),(7,8),(7,9)]

def crossSigns : List SFact :=
  lowerUpperPairs.flatMap fun (i,j) => [orient 1 i j true, orient 3 i j false]

def startingSigns (u : Side) (mixed : Bool) : List SFact :=
  anchorSigns ++ interiorSigns ++ exteriorSigns u ++ diagonalSigns mixed ++ crossSigns

section
variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => vertices a h b c e f X

theorem Placement.noncollinear {u : Side} (p : Placement a h b c e f X u)
    (i j k : ℕ) (hi : i < 10) (hj : j < 10) (hk : k < 10)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : sarea (V i) (V j) (V k) ≠ 0 := by
  have coord (l : ℕ) (hl : l < 10) : V l = sixConfig a h b c e f X ⟨l,hl⟩ :=
    congrArg _ (Fin.ext (Nat.mod_eq_of_lt hl))
  rw [coord _ hi, coord _ hj, coord _ hk]
  exact p.area_ne ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩
    (fun e => hij (congrArg Fin.val e)) (fun e => hjk (congrArg Fin.val e))
    (fun e => hik (congrArg Fin.val e))

theorem anchorSigns_hold (hA : NAnchors a h b c e f) :
    AllHold (SFact.Holds V) anchorSigns := by
  intro f₀ hf
  obtain ⟨⟨i,j,k⟩, hijk, rfl⟩ := List.mem_map.mp hf
  obtain ⟨hij,hjk,hk⟩ := mem_lexTriples hijk
  let I : Fin 6 := ⟨i,(hij.trans hjk).trans hk⟩
  let J : Fin 6 := ⟨j,hjk.trans hk⟩
  let K : Fin 6 := ⟨k,hk⟩
  have he (i : Fin 6) : V (anchorLabel i) = Nine.SixBoundaryHull.hexagon a h b c e f i := by
    fin_cases i <;> rfl
  apply Bracket.fact_intro
  change 0 < sarea (V (anchorLabel I)) (V (anchorLabel J)) (V (anchorLabel K))
  rw [he, he, he]
  exact Nine.SixBoundaryHull.hexagon_convex hA I J K hij hjk

private theorem interiorSigns_hold {u : Side} {mixed : Bool} (p : Placement a h b c e f X u)
    (hP : InLowerSupportCell a h b c (X 0) (if mixed then .I else .II))
    (hQ : InLowerSupportCell a h b c (X 1) .II) :
    AllHold (SFact.Holds V) interiorSigns := by
  have heP : InTriangle (X 0) (0,h) (0,a) (c,0) := by
    cases mixed
    · exact hP.2
    · exact hP.2
  have inside (i : ℕ) (hi : i ∈ [6,7,8]) : InHexagon a h b c e f (V i) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact p.lower_in_hex 0 heP
    · exact p.lower_in_hex 1 hQ.2
    · exact p.upper_in_hex
  intro fact hf
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp hf
  obtain ⟨⟨j,k⟩,he,rfl⟩ := List.mem_map.mp hm
  have hh := inside i hi
  apply Bracket.fact_intro
  simp only [hexagonEdges,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with he | he | he | he | he | he <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exacts [hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.1, hh.2.2.2.2.2]

private theorem rightSigns_hold (p : Placement a h b c e f X .right) :
    AllHold (SFact.Holds V) (exteriorSigns .right) := by
  intro fact hf
  obtain ⟨hab,hbc,hha⟩ := p.bottom_signs 3
  obtain ⟨hef,hfh,hhe,hcf,_,_,_⟩ := p.right_signs
  simp only [exteriorSigns,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [Bracket.fact_intro (0,2,9) true hab, Bracket.fact_intro (2,3,9) true hbc,
    Bracket.fact_intro (3,4,9) false p.sideS, Bracket.fact_intro (4,5,9) true hef,
    Bracket.fact_intro (5,1,9) true hfh, Bracket.fact_intro (1,0,9) true hha,
    Bracket.fact_intro (1,4,9) false hhe, Bracket.fact_intro (3,5,9) false hcf]

private theorem leftSigns_hold (p : Placement a h b c e f X .left) :
    AllHold (SFact.Holds V) (exteriorSigns .left) := by
  intro fact hf
  obtain ⟨hab,hbc,hha⟩ := p.bottom_signs 3
  obtain ⟨hce,hef,hhe,hcf,_,_,_⟩ := p.left_signs
  simp only [exteriorSigns,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [Bracket.fact_intro (0,2,9) true hab, Bracket.fact_intro (2,3,9) true hbc,
    Bracket.fact_intro (3,4,9) true hce, Bracket.fact_intro (4,5,9) true hef,
    Bracket.fact_intro (5,1,9) false p.sideS, Bracket.fact_intro (1,0,9) true hha,
    Bracket.fact_intro (1,4,9) true hhe, Bracket.fact_intro (3,5,9) true hcf]

theorem LowerData.diagonalSigns_hold {mixed : Bool} (p : LowerData a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) (if mixed then .I else .II))
    (hQ : InLowerSupportCell a h b c (X 1) .II) :
    AllHold (SFact.Holds V) (diagonalSigns mixed) := by
  have hcp : sarea (0,h) (c,0) (X 0) < 0 := by
    rw [sarea_swap₁₂]
    exact neg_lt_zero.mpr p.lowerP.2.2.2
  have hcq : sarea (0,h) (c,0) (X 1) < 0 := by
    rw [sarea_swap₁₂]
    exact neg_lt_zero.mpr p.lowerQ.2.2.2
  have hap : 0 < sarea (0,a) (c,0) (X 0) := by
    cases mixed
    · exact hP.2.2.1
    · exact hP.2.2.1
  have hbp : OrientHolds (!mixed) (Bracket.eval V (1,2,6)) := by
    cases mixed
    · exact hP.1.1
    · change sarea (0,h) (b,0) (X 0) < 0
      rw [sarea_swap₁₂]
      exact neg_lt_zero.mpr hP.1.2.2
  intro fact hf
  simp only [diagonalSigns,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [Bracket.fact_intro (1,3,6) false hcp, Bracket.fact_intro (1,3,7) false hcq,
    Bracket.fact_intro (1,3,8) true p.aboveR, Bracket.fact_intro (1,3,9) true p.aboveS,
    Bracket.fact_intro (0,3,6) true hap, Bracket.fact_intro (0,3,7) true hQ.2.2.1,
    Bracket.fact_intro (1,2,6) (!mixed) hbp, Bracket.fact_intro (1,2,7) true hQ.1.1]

theorem LowerData.crossSigns_hold (p : LowerData a h b c e f X) :
    AllHold (SFact.Holds V) crossSigns := by
  have hpR := p.cross_signs 0 2 p.lowerP p.aboveR
  have hpS := p.cross_signs 0 3 p.lowerP p.aboveS
  have hqR := p.cross_signs 1 2 p.lowerQ p.aboveR
  have hqS := p.cross_signs 1 3 p.lowerQ p.aboveS
  intro fact hf
  simp only [crossSigns,lowerUpperPairs,List.flatMap_cons,List.flatMap_nil,List.mem_append,
    List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with (rfl | rfl) | (rfl | rfl) | (rfl | rfl) | rfl | rfl
  exacts [Bracket.fact_intro (1,6,8) true hpR.1, Bracket.fact_intro (3,6,8) false hpR.2,
    Bracket.fact_intro (1,6,9) true hpS.1, Bracket.fact_intro (3,6,9) false hpS.2,
    Bracket.fact_intro (1,7,8) true hqR.1, Bracket.fact_intro (3,7,8) false hqR.2,
    Bracket.fact_intro (1,7,9) true hqS.1, Bracket.fact_intro (3,7,9) false hqS.2]

theorem startingSigns_hold {u : Side} {mixed : Bool} (p : Placement a h b c e f X u)
    (hP : InLowerSupportCell a h b c (X 0) (if mixed then .I else .II))
    (hQ : InLowerSupportCell a h b c (X 1) .II) :
    AllHold (SFact.Holds V) (startingSigns u mixed) := by
  intro fact hf
  simp only [startingSigns,List.mem_append] at hf
  rcases hf with ((((ha | hi) | he) | hd) | hc)
  · exact anchorSigns_hold p.anchors _ ha
  · exact interiorSigns_hold p hP hQ _ hi
  · cases u
    · exact rightSigns_hold p _ he
    · exact leftSigns_hold p _ he
  · exact p.lowerData.diagonalSigns_hold hP hQ _ hd
  · exact p.lowerData.crossSigns_hold _ hc

end

/-- Tests for actual strict containment in the stated counterclockwise triangle. -/
def triangleTests (table : List SFact) (a b c x : ℕ) : Bool :=
  (Bracket.read (a,b,x) table == some true) &&
    (Bracket.read (b,c,x) table == some true) && (Bracket.read (c,a,x) table == some true)

theorem triangleTests_sound {P : ℕ → Point} {table : List SFact}
    {a b c x : ℕ} (h : AllHold (SFact.Holds P) table)
    (ht : triangleTests table a b c x = true) : InTriangle (P x) (P a) (P b) (P c) := by
  simp only [triangleTests, Bool.and_eq_true, beq_iff_eq] at ht
  exact ⟨Bracket.read_sound h ht.1.1, Bracket.read_sound h ht.1.2, Bracket.read_sound h ht.2⟩

/-- The chord test on a triangle vertex is weak at either chord endpoint. -/
def vertexTest (table : List SFact) (i j k : ℕ) : Bool :=
  k == i || k == j || Bracket.read (i,j,k) table == some true

theorem vertexTest_sound {P : ℕ → Point} {table : List SFact} {i j k : ℕ}
    (h : AllHold (SFact.Holds P) table) (ht : vertexTest table i j k = true) :
    0 ≤ sarea (P i) (P j) (P k) := by
  simp only [vertexTest,Bool.or_eq_true,beq_iff_eq] at ht
  rcases ht with (rfl | rfl) | hpos
  · rw [sarea_self₁₃]
  · rw [sarea_self₂₃]
  · exact (show 0 < sarea (P i) (P j) (P k) from Bracket.read_sound h hpos).le

/-- The nine barycentric deductions in the appendix are instances of this rule. -/
structure Via where
  a : ℕ
  b : ℕ
  c : ℕ
  x : ℕ
  i : ℕ
  j : ℕ

def Via.check (v : Via) (tb : List SFact) : Bool :=
  decide (v.i < 10 ∧ v.j < 10 ∧ v.x < 10 ∧ v.i ≠ v.j ∧ v.j ≠ v.x ∧ v.i ≠ v.x) &&
    triangleTests tb v.a v.b v.c v.x &&
    vertexTest tb v.i v.j v.a && vertexTest tb v.i v.j v.b && vertexTest tb v.i v.j v.c

def Via.fact (v : Via) : SFact := Bracket.fact (v.i,v.j,v.x) true

theorem Via.sound {P : ℕ → Point} {tb : List SFact} {v : Via}
    (hn : ∀ i j k : ℕ, i < 10 → j < 10 → k < 10 → i ≠ j → j ≠ k → i ≠ k →
      sarea (P i) (P j) (P k) ≠ 0)
    (h : AllHold (SFact.Holds P) tb) (hc : v.check tb = true) : SFact.Holds P v.fact := by
  simp only [Via.check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hi,hj,hx,hij,hjx,hix⟩,ht⟩,ha⟩,hb⟩,hc⟩ := hc
  apply Bracket.fact_intro
  exact lt_of_le_of_ne (QuadrilateralThree.chord_nonneg (triangleTests_sound h ht)
    (vertexTest_sound h ha) (vertexTest_sound h hb) (vertexTest_sound h hc))
    (hn _ _ _ hi hj hx hij hjx hix).symm

inductive Deduction
  | plucker (p : Plucker) (f : SFact)
  | via (v : Via)

def Deduction.check (d : Deduction) (tb : List SFact) : Bool :=
  match d with
  | .plucker p f => p.infer tb == some f
  | .via v => v.check tb

def Deduction.fact (d : Deduction) : SFact :=
  match d with
  | .plucker _ f => f
  | .via v => v.fact

def replay (tb : List SFact) : List Deduction → Option (List SFact)
  | [] => some tb
  | d :: tail => if d.check tb then replay (d.fact :: tb) tail else none

theorem replay_sound {P : ℕ → Point} {tb result : List SFact} {steps : List Deduction}
    (hn : ∀ i j k : ℕ, i < 10 → j < 10 → k < 10 → i ≠ j → j ≠ k → i ≠ k →
      sarea (P i) (P j) (P k) ≠ 0)
    (hh : AllHold (SFact.Holds P) tb) (he : replay tb steps = some result) :
    AllHold (SFact.Holds P) result := by
  induction steps generalizing tb with
  | nil =>
    have e : tb = result := by simpa only [replay, Option.some.injEq] using he
    rwa [← e]
  | cons d tail ih =>
    simp only [replay] at he
    split_ifs at he with hc
    apply ih ?_ he
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · cases d with
      | plucker p f =>
        change SFact.Holds P f
        exact Plucker.infer_sound hh (by simpa only [Deduction.check,beq_iff_eq] using hc)
      | via v => exact v.sound hn hh hc
    · exact hh f hf

end Heilbronn.Ten.SixBoundary.TwoLowerSide
