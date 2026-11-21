module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.UpperSidePairTop.Costs

/-! Exhaustive sign and coordinate splits in the opposite-side tables. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps

open Cover SignTrace
open TwoLowerSide (vertices physical)
open IntervalCertificate
open UpperSidePairTop (coords)

structure ActualBracket where
  i : Fin 10
  j : Fin 10
  k : Fin 10
  ij : i ≠ j
  jk : j ≠ k
  ik : i ≠ k

def ActualBracket.bracket (t : ActualBracket) : Bracket := (t.i.val,t.j.val,t.k.val)

structure CoordinateCut where
  axis : Fin 14
  limit : ℚ
  upper : Bool
  deriving DecidableEq

def CoordinateCut.Holds (z : Fin 14 → ℝ) (c : CoordinateCut) : Prop :=
  if c.upper then z c.axis ≤ c.limit else (c.limit : ℝ) ≤ z c.axis

structure Path where
  signs : List SFact
  cuts : List CoordinateCut

def Path.Holds (W : ℕ → Point) (z : Fin 14 → ℝ) (path : Path) : Prop :=
  AllHold (SFact.Holds W) path.signs ∧ AllHold (CoordinateCut.Holds z) path.cuts

structure Route where
  name : String
  path : Path

inductive CaseTree
  | terminal (name : String)
  | sign (t : ActualBracket) (neg pos : CaseTree)
  | coord (axis : Fin 14) (limit : ℚ) (low high : CaseTree)

def CaseTree.routes : CaseTree → Path → List Route
  | .terminal name, path => [⟨name,path⟩]
  | .sign t neg pos, path =>
      neg.routes {path with signs := t.bracket.fact false :: path.signs} ++
      pos.routes {path with signs := t.bracket.fact true :: path.signs}
  | .coord axis limit low high, path =>
      low.routes {path with cuts := ⟨axis,limit,true⟩ :: path.cuts} ++
      high.routes {path with cuts := ⟨axis,limit,false⟩ :: path.cuts}

def CaseTree.frontier (t : CaseTree) : List Route := t.routes ⟨[],[]⟩

private theorem holds_cons {F : Type} {H : F → Prop} {f : F} {fs : List F}
    (hf : H f) (hs : AllHold H fs) : AllHold H (f :: fs) :=
  List.forall_mem_cons.mpr ⟨hf,hs⟩

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => vertices a h b c e f X
local notation "z" => physical a h b c e f X

/-- Every actual placement lies in at least one of the printed terminal routes. -/
theorem CaseTree.reaches (t : CaseTree) (p : Placement a h b c e f X)
    (path : Path) (hpath : path.Holds W z) :
    ∃ r ∈ t.routes path, r.path.Holds W z := by
  induction t generalizing path with
  | terminal name => exact ⟨⟨name,path⟩,by simp [routes],hpath⟩
  | sign test low high ilow ihigh =>
    have hn := p.actual_noncollinear test.i test.j test.k test.ij test.jk test.ik
    rw [show sarea (W test.i.val) (W test.j.val) (W test.k.val) = test.bracket.eval W from rfl] at hn
    rcases lt_or_gt_of_ne hn with hm | hp
    · have h : OrientHolds false (test.bracket.eval W) := hm
      obtain ⟨r,hr,hh⟩ := ilow {path with signs := test.bracket.fact false :: path.signs}
        ⟨holds_cons (test.bracket.fact_intro false h) hpath.1,hpath.2⟩
      exact ⟨r,List.mem_append_left _ hr,hh⟩
    · have h : OrientHolds true (test.bracket.eval W) := hp
      obtain ⟨r,hr,hh⟩ := ihigh {path with signs := test.bracket.fact true :: path.signs}
        ⟨holds_cons (test.bracket.fact_intro true h) hpath.1,hpath.2⟩
      exact ⟨r,List.mem_append_right _ hr,hh⟩
  | coord axis limit low high ilow ihigh =>
    rcases le_total (z axis) (limit : ℝ) with hl | hh
    · have hl' : CoordinateCut.Holds z ⟨axis,limit,true⟩ := hl
      obtain ⟨r,hr,hs⟩ := ilow {path with cuts := ⟨axis,limit,true⟩ :: path.cuts}
        ⟨hpath.1,holds_cons hl' hpath.2⟩
      exact ⟨r,List.mem_append_left _ hr,hs⟩
    · have hh' : CoordinateCut.Holds z ⟨axis,limit,false⟩ := hh
      obtain ⟨r,hr,hs⟩ := ihigh {path with cuts := ⟨axis,limit,false⟩ :: path.cuts}
        ⟨hpath.1,holds_cons hh' hpath.2⟩
      exact ⟨r,List.mem_append_right _ hr,hs⟩

def CaseTree.residual (t : CaseTree) (closed : List String) : List Route :=
  t.frontier.filter fun r => !(closed.contains r.name)

/-- Verified terminals can be removed from the frontier. -/
theorem CaseTree.reaches_residual (t : CaseTree) (p : Placement a h b c e f X) (closed : List String)
    (hexcluded : ∀ r ∈ t.frontier, r.name ∈ closed → r.path.Holds W z → False) :
    ∃ r ∈ t.residual closed, r.path.Holds W z := by
  obtain ⟨r,hr,hh⟩ := t.reaches p ⟨[],[]⟩ ⟨by simp [AllHold],by simp [AllHold]⟩
  have hn : r.name ∉ closed := fun he => hexcluded r hr he hh
  have hfalse : closed.contains r.name = false := by
    cases he : closed.contains r.name
    · rfl
    · exact (hn (List.contains_iff_mem.mp he)).elim
  exact ⟨r,List.mem_filter.mpr ⟨hr,by rw [hfalse]; rfl⟩,hh⟩

/-- Read the ancestor sign of a printed leaf from its route in the tree. -/
theorem CaseTree.route_sign {t : CaseTree} {r : Route} {name : String} {test : Bracket} {sg : Bool}
    (hr : r ∈ t.frontier) (hn : r.name = name) (hs : AllHold (SFact.Holds W) r.path.signs)
    (hcheck : t.frontier.all (fun s => (s.name != name) || s.path.signs.contains (test.fact sg)) = true) :
    OrientHolds sg (test.eval W) := by
  have he := List.all_eq_true.mp hcheck r hr
  simp only [hn,bne_self_eq_false,Bool.false_or,List.contains_iff_mem] at he
  exact test.fact_sound sg (hs _ he)

/-- Read a coordinate cut from the route selected by the case tree. -/
theorem CaseTree.route_cut {t : CaseTree} {r : Route} {name : String} {cut : CoordinateCut}
    (hr : r ∈ t.frontier) (hn : r.name = name) (hs : AllHold (CoordinateCut.Holds z) r.path.cuts)
    (hcheck : t.frontier.all (fun s => (s.name != name) || decide (cut ∈ s.path.cuts)) = true) :
    cut.Holds z := by
  have he := List.all_eq_true.mp hcheck r hr
  simp only [hn,bne_self_eq_false,Bool.false_or,decide_eq_true_eq] at he
  exact hs cut he

/-- The intersection of the previous interval with the side of the cut. -/
def CoordinateCut.result (cut : CoordinateCut) (b : Box) : Box :=
  let i := cut.axis.val
  b.set i (if cut.upper then (b.lower i,min (b.upper i) cut.limit)
    else (max (b.lower i) cut.limit,b.upper i))

/-- A coordinate decision supplies the new endpoint for subsequent area rows. -/
theorem CoordinateCut.sound {cut : CoordinateCut} {box : Box}
    (hb : box.Holds (coords a h b c e f X)) (hc : cut.Holds z)
    (hs : cut.axis.val < box.length) : (cut.result box).Holds (coords a h b c e f X) := by
  have he : coords a h b c e f X cut.axis.val = z cut.axis := by
    simp only [coords,cut.axis.isLt,dite_eq_left,Fin.eta]
  intro i
  by_cases hi : i = cut.axis.val
  · subst i
    have hl := hb cut.axis.val
    cases hu : cut.upper
    · simp only [CoordinateCut.Holds,hu,Bool.false_eq_true,ite_false,← he] at hc
      simpa only [CoordinateCut.result,Box.lower,Box.upper,List.getD_eq_getElem?_getD,
        List.getElem?_set_self hs,hu,Bool.false_eq_true,ite_false,Option.getD_some,Rat.cast_max]
        using And.intro (max_le hl.1 hc) hl.2
    · simp only [CoordinateCut.Holds,hu,ite_true,← he] at hc
      simpa only [CoordinateCut.result,Box.lower,Box.upper,List.getD_eq_getElem?_getD,
        List.getElem?_set_self hs,hu,ite_true,Option.getD_some,Rat.cast_min]
        using And.intro hl.1 (le_min hl.2 hc)
  · simpa only [CoordinateCut.result,Box.lower,Box.upper,List.getD_eq_getElem?_getD,
      List.getElem?_set_ne (Ne.symm hi)] using hb i

end Heilbronn.Ten.SixBoundary.OppositeCaps
