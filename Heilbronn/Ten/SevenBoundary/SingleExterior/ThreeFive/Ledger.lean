module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Affines
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcFactors.Geometry
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcTrace

/-! Coverage and replay for the two sets of three-vertex arc tables. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive

open Cover SignTrace
open SameUpperCap (capHull)
open EightBoundary (lineWord)
open OneCorner.Pentagon (hasSign hasSign_sound triangleInside triangleInside_sound)
open TopThreeFive (coordinates realPoint nonzero)

abbrev Split := {t : Bracket //
  t.1 < 10 ∧ t.2.1 < 10 ∧ t.2.2 < 10 ∧ t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2}

structure Ledger (rows directRows : ℕ) where
  tree : Fin 8 → Cover.Tree Split
  start : Fin (rows+directRows) → Fin 8
  path : Fin (rows+directRows) → List SFact
  chart : Fin rows → Chart
  trace : Fin rows → List ArcStep
  factors : Fin rows → List ArcFactors.Factor

variable {n m : ℕ}

def Ledger.spec (L : Ledger n m) (start : Fin 8) : Spec SFact Split where
  atoms := fun _ => []
  branches := fun _ t => [[t.val.fact false],[t.val.fact true]]
  closedOK := fun fs tag =>
    if h : tag < n+m then (L.start ⟨tag,h⟩ == start) && (L.path ⟨tag,h⟩ == fs) else false

def Ledger.rowCheck (L : Ledger n m) (projected : Bool) (row : Fin n) : Bool :=
  let C := L.chart row
  C.intervalOK && (C.projected == projected) && (C.start == L.start (row.castAdd m)) &&
    (match arcTrace (arcBaseSigns C.start 2 ++ L.path (row.castAdd m)) (L.trace row) with
    | none => false
    | some signs =>
      (L.factors row).all (ArcFactors.Factor.valid C.affineCount signs) &&
      (match C.occupant with
      | none => true
      | some isO => triangleInside signs (0,6,7) true (if isO then 8 else 9)))

def Ledger.directCheck (L : Ledger n m) (row : Fin m) : Bool :=
  hasSign (L.path (Fin.natAdd n row)) (5,7,8) false ||
    hasSign (L.path (Fin.natAdd n row)) (5,7,9) false

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "u" => (coordinates a h b c d e f G O P)
local notation "W" => (realPoint u)
local notation "V" => (capHull a h b c d e f G)

private theorem occupant_of_signs (S : Setting a h b c d e f G O P)
    {signs : List SFact} (hs : AllHold (SFact.Holds W) signs) {C : Chart}
    (hcheck : (match C.occupant with
      | none => true
      | some isO => triangleInside signs (0,6,7) true (if isO then 8 else 9)) = true) :
    Occupant C a h G O P := by
  intro who he
  have hIn : triangleInside signs (0,6,7) true (if who then 8 else 9) = true := by
    simpa [he] using hcheck
  have hpos := S.hull_convex 0 6 7 (by decide) (by decide)
  change 0 < sarea (0,a) G (0,h) at hpos
  have hg (p : ℕ) (hh : triangleInside signs (0,6,7) true p = true) :
      InTriangle (W p) (0,a) G (0,h) := by
    rcases triangleInside_sound hs hh with hT | hT
    · exact hT
    · have hn := inTri_pos hT
      change 0 < sarea (0,a) (0,h) G at hn
      rw [sarea_swap₂₃] at hn
      linarith only [hn,hpos]
  cases who
  · exact hg 9 hIn
  · exact hg 8 hIn

theorem Ledger.row_false (L : Ledger n m) (projected : Bool)
    (S : Setting a h b c d e f G O P) (horder : if projected then e ≤ h else h ≤ e)
    (row : Fin n) (hcheck : L.rowCheck projected row = true)
    (hw : ∀ i, lineWord V O P i = arcWord (L.start (row.castAdd m)) 2 i)
    (hp : AllHold (SFact.Holds W) (L.path (row.castAdd m)))
    (hfalse : let C := L.chart row
      C.Box u → (∀ f ∈ L.factors row, 0 ≤ (f.expr C.coord C.affine).eval (C.unitCoordinates u)) → False) :
    False := by
  simp only [Ledger.rowCheck,Bool.and_eq_true,beq_iff_eq] at hcheck
  obtain ⟨⟨⟨hinterval,hHeight⟩,hStart⟩,hF⟩ := hcheck
  let C := L.chart row
  have hW : ∀ i, lineWord V O P i = arcWord C.start 2 i := by
    intro i
    exact (hw i).trans (congrArg (fun j => arcWord j 2 i) hStart.symm)
  have horderC : if C.projected then e ≤ h else h ≤ e := by
    change (if (L.chart row).projected then e ≤ h else h ≤ e)
    rwa [hHeight]
  rcases ht : arcTrace (arcBaseSigns C.start 2 ++ L.path (row.castAdd m)) (L.trace row) with _ | signs
  · change arcTrace (arcBaseSigns (L.chart row).start 2 ++ L.path (row.castAdd m)) (L.trace row) = none at ht
    simp [ht] at hF
  change arcTrace (arcBaseSigns (L.chart row).start 2 ++ L.path (row.castAdd m)) (L.trace row) = some signs at ht
  simp only [ht,Bool.and_eq_true,List.all_eq_true] at hF
  have hs := arcTrace_sound S ((arc_base_sound S hW).append hp) ht
  have ho : Occupant C a h G O P := occupant_of_signs S hs hF.2
  have hb := box S C ho horderC hW
  apply hfalse hb
  intro f hf
  exact ArcFactors.factor_nonneg S (C.eval_coord hinterval u)
    (affine_nonneg S C ho horderC hinterval hb hW) hs (hF.1 f hf)

theorem Ledger.direct_false (L : Ledger n m) (S : Setting a h b c d e f G O P)
    (row : Fin m) (hf : L.directCheck row = true)
    (hp : AllHold (SFact.Holds W) (L.path (Fin.natAdd n row))) : False := by
  simp only [Ledger.directCheck,Bool.or_eq_true] at hf
  rcases hf with h | h
  · exact (not_lt_of_ge S.O_in.2.2.2.2.2.1.le) (hasSign_sound hp h)
  · exact (not_lt_of_ge S.P_in.2.2.2.2.2.1.le) (hasSign_sound hp h)

theorem Ledger.sound (L : Ledger n m) (projected : Bool)
    (S : Setting a h b c d e f G O P) (horder : if projected then e ≤ h else h ≤ e) (start : Fin 8)
    (hw : ∀ i, lineWord V O P i = arcWord start 2 i)
    (ht : checkTree (L.spec start) [] (L.tree start) = true)
    (hr : ∀ row, L.rowCheck projected row = true)
    (hd : ∀ row, L.directCheck row = true)
    (hfalse : ∀ (row : Fin n) {z : ℕ → ℝ}, let C := L.chart row
      C.Box z → (∀ f ∈ L.factors row, 0 ≤ (f.expr C.coord C.affine).eval (C.unitCoordinates z)) → False) :
    False := by
  have branch {fs : List SFact} (t : Split) (sg : Bool) (hs : OrientHolds sg (t.val.eval W)) :
      ∃ br ∈ (L.spec start).branches fs t, AllHold (SFact.Holds W) br := by
    refine ⟨[t.val.fact sg],by cases sg <;> simp [Ledger.spec],?_⟩
    intro p hp
    obtain rfl : p = t.val.fact sg := List.mem_singleton.mp hp
    exact Bracket.fact_intro t.val sg hs
  apply checkTree_sound (σ := L.spec start) (z := fun _ => (0 : ℝ)) (Holds := SFact.Holds W)
    (fun _ => ⟨le_rfl,zero_le_one⟩) (fun _ _ _ he => by simp [Ledger.spec] at he)
    ?_ ?_ (by simp [AllHold]) ht
  · intro fs t _
    obtain ⟨hi,hj,hk,hij,hjk,hik⟩ := t.property
    rcases lt_or_gt_of_ne (nonzero S hi hj hk hij hjk hik) with h | h
    · exact branch t false h
    · exact branch t true h
  · intro fs tag hp hc
    unfold Ledger.spec at hc
    dsimp only at hc
    split_ifs at hc with h
    simp only [Bool.and_eq_true,beq_iff_eq] at hc
    by_cases hn : tag < n
    · let row : Fin n := ⟨tag,hn⟩
      exact L.row_false projected S horder row (hr row) (hc.1.symm ▸ hw) (hc.2.symm ▸ hp) (hfalse row)
    · let row : Fin m := ⟨tag-n,by omega⟩
      have he : Fin.natAdd n row = ⟨tag,h⟩ := by apply Fin.ext; dsimp [row]; omega
      exact L.direct_false S row (hd row) (he.symm ▸ (hc.2.symm ▸ hp))

end
end Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive
