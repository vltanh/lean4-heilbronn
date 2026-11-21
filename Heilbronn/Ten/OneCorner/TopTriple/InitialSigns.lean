module

public import Heilbronn.Ten.OneCorner.TopTriple.Hull

/-! Initial orientations for the three nine-point trees and the final lower-point tree. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace
open TwoLowerSideTop (coordinates physicalPoint)
open ThreeLowerTwoTop (top_edges)

inductive Scope
  | mmmm | mmpm | ppmp | bittt
  deriving DecidableEq, Repr

def Scope.chamber : Scope → Chamber
  | .mmmm => .mmmm
  | .mmpm => .mmpm
  | .ppmp => .ppmp
  | .bittt => .pmmp

def Scope.triangular : Scope → Bool
  | .mmmm | .mmpm => true
  | _ => false

def Scope.hasLower (scope : Scope) : Bool := scope == .bittt

structure Setting (scope : Scope) (h c d f : ℝ) (Y Z P Q R : Point) : Prop
    extends Frame h c d f Y Z P Q R where
  word : WordHolds scope.chamber.bits f P Q R
  lower : scope = .bittt → InCell h c d f Y .lower
  order : scope = .mmpm ∨ scope = .bittt → c ≤ h

def hullLabels (triangular : Bool) : List ℕ :=
  if triangular then [0,2,3,7,4,1] else [0,2,3,7,8,4,1]

def hullFacts (triangular : Bool) : List SFact :=
  let ls := hullLabels triangular
  (lexTriples ls.length).map fun (a,b,c) =>
    Bracket.fact (ls[a]?.getD 0,ls[b]?.getD 0,ls[c]?.getD 0) true

def edgeFacts (label : ℕ) (es : List (ℕ × ℕ)) (sg : Bool := true) : List SFact :=
  es.map fun (a,b) => Bracket.fact (a,b,label) sg

def hullEdges (triangular : Bool) : List (ℕ × ℕ) :=
  [(0,2),(2,3),(3,7)] ++ (if triangular then [(7,4)] else [(7,8),(8,4)]) ++ [(4,1),(1,0)]

def topEdges (triangular : Bool) : List (ℕ × ℕ) :=
  [(3,7)] ++ (if triangular then [(7,4)] else [(7,8),(8,4)]) ++ [(4,3)]

def initial (scope : Scope) : List SFact :=
  let tr := scope.triangular
  hullFacts tr ++
    edgeFacts 6 (hullEdges tr ++ [(1,2),(2,3),(3,4),(4,1)]) ++
    edgeFacts 9 (hullEdges tr ++ topEdges tr) ++
    (if tr then edgeFacts 8 (hullEdges tr ++ topEdges tr) else []) ++
    (if scope.hasLower then edgeFacts 5 (hullEdges tr) ++ edgeFacts 5 [(0,1),(1,2),(2,0)] false else []) ++
    (rayFacts ++ orientedFacts scope.chamber.bits)

section

variable {scope : Scope} {h c d f : ℝ} {Y Z P Q R : Point}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)
local notation "O" => ((0,0) : Point)
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)

private theorem Setting.positive_FPQ (S : Setting scope h c d f Y Z P Q R)
    (hc : scope.triangular = false) : 0 < sarea F P Q := by
  cases scope <;> simp [Scope.triangular] at hc
  all_goals exact S.word.1

private theorem hull_tri (S : Frame h c d f Y Z P Q R) : AllHold (SFact.Holds V) (hullFacts true) := by
  intro t ht
  obtain ⟨⟨a,b,c⟩,hm,rfl⟩ := List.mem_map.mp ht
  obtain ⟨hab,hbc,hc⟩ := mem_lexTriples hm
  change c < 6 at hc
  let L : Fin 6 → Point := ![O,C,D,P,F,H]
  have e (i : Fin 6) : V ((hullLabels true)[i.val]?.getD 0) = L i := by fin_cases i <;> rfl
  apply Bracket.fact_intro _ true
  change 0 < sarea (V ((hullLabels true)[a]?.getD 0)) (V ((hullLabels true)[b]?.getD 0))
    (V ((hullLabels true)[c]?.getD 0))
  rw [e ⟨a,hab.trans (hbc.trans hc)⟩,e ⟨b,hbc.trans hc⟩,e ⟨c,hc⟩]
  exact S.triangle_polygon _ _ _ hab hbc

private theorem hull_quad (S : Frame h c d f Y Z P Q R) (turn : 0 < sarea F P Q) :
    AllHold (SFact.Holds V) (hullFacts false) := by
  intro t ht
  obtain ⟨⟨a,b,c⟩,hm,rfl⟩ := List.mem_map.mp ht
  obtain ⟨hab,hbc,hc⟩ := mem_lexTriples hm
  change c < 7 at hc
  let L : Fin 7 → Point := ![O,C,D,P,Q,F,H]
  have e (i : Fin 7) : V ((hullLabels false)[i.val]?.getD 0) = L i := by fin_cases i <;> rfl
  apply Bracket.fact_intro _ true
  change 0 < sarea (V ((hullLabels false)[a]?.getD 0)) (V ((hullLabels false)[b]?.getD 0))
    (V ((hullLabels false)[c]?.getD 0))
  rw [e ⟨a,hab.trans (hbc.trans hc)⟩,e ⟨b,hbc.trans hc⟩,e ⟨c,hc⟩]
  exact S.quad_polygon turn _ _ _ hab hbc

private theorem edges_sound {es : List (ℕ × ℕ)} {label : ℕ} {sg : Bool}
    (ht : ∀ a b, (a,b) ∈ es → OrientHolds sg (sarea (V a) (V b) (V label))) :
    AllHold (SFact.Holds V) (edgeFacts label es sg) := by
  intro t hm
  obtain ⟨⟨a,b⟩,hmem,hEq⟩ :=
    (List.mem_map (f := fun p : ℕ × ℕ => Bracket.fact (p.1,p.2,label) sg)
      (l := es) (b := t)).mp hm
  rw [← hEq]
  exact Bracket.fact_intro _ sg (ht a b hmem)

private theorem below_edges (S : Setting scope h c d f Y Z P Q R) {T : Point} {label : ℕ}
    (he : V label = T) (hs : T ∈ unitSquare) (hx : T.1 < 1) (hy : T.2 < 1)
    (oco : 0 < sarea O C T) (cd : 0 < sarea C D T) (df : 0 < sarea D F T)
    (fh : 0 < sarea F H T) (ho : 0 < sarea H O T) :
    AllHold (SFact.Holds V) (edgeFacts label (hullEdges scope.triangular)) := by
  apply edges_sound
  intro a b hm
  have pa := inserted_edges S.anchors (S.square 2) S.topP hx hy df.le
  have qa := inserted_edges S.anchors (S.square 3) S.topQ hx hy df.le
  rcases hsco : scope.triangular
  · have pq := S.toFrame.top_pair_inward (S.positive_FPQ hsco) hs df.le
    simp [hsco,hullEdges] at hm
    rcases hm with e | e | e | e | e | e | e <;> rcases e with ⟨rfl,rfl⟩
    all_goals simp only [OrientHolds,ite_true,he]
    all_goals first | exact oco | exact cd | exact pa.1 | exact pq | exact qa.2 | exact fh | exact ho
  · simp [hsco,hullEdges] at hm
    rcases hm with e | e | e | e | e | e <;> rcases e with ⟨rfl,rfl⟩
    all_goals simp only [OrientHolds,ite_true,he]
    all_goals first | exact oco | exact cd | exact pa.1 | exact pa.2 | exact fh | exact ho

private theorem hiTop_facts (S : Setting scope h c d f Y Z P Q R) {label : ℕ} {T : Point}
    (he : V label = T) (ht : T ∈ unitSquare) (top : InCell h c d f T .top)
    (edge : 0 < sarea D P T)
    (tri : scope.triangular = true → 0 < sarea P F T)
    (quad : scope.triangular = false → 0 < sarea P Q T ∧ 0 < sarea Q F T) :
    AllHold (SFact.Holds V) (edgeFacts label (hullEdges scope.triangular ++ topEdges scope.triangular)) := by
  obtain ⟨ty,tx,_,cd,_,fh,_,_,_,_⟩ := top_edges S.anchors ht top
  have oc : 0 < sarea O C T := by
    simpa [sarea] using mul_pos (S.anchors.2.2.2.1.trans_le S.anchors.2.2.2.2.1) (S.anchors.1.trans ty)
  have ho : 0 < sarea H O T := by
    simp only [sarea]
    simpa using mul_pos (S.anchors.1.trans_le S.anchors.2.1) (S.anchors.2.2.2.1.trans tx)
  have fd : 0 < sarea F D T := by rw [sarea_swap₁₂]; exact neg_pos.mpr top
  apply edges_sound
  intro a b hm
  rcases hsco : scope.triangular
  · obtain ⟨pq,qf⟩ := quad hsco
    simp [hsco,hullEdges,topEdges] at hm
    rcases hm with e | e | e | e | e | e | e | e | e | e | e <;> rcases e with ⟨rfl,rfl⟩
    all_goals simp only [OrientHolds,ite_true,he]
    all_goals first | exact oc | exact cd | exact edge | exact pq | exact qf | exact fh | exact ho | exact fd
  · have pf := tri hsco
    simp [hsco,hullEdges,topEdges] at hm
    rcases hm with e | e | e | e | e | e | e | e | e <;> rcases e with ⟨rfl,rfl⟩
    all_goals simp only [OrientHolds,ite_true,he]
    all_goals first | exact oc | exact cd | exact edge | exact pf | exact fh | exact ho | exact fd

theorem Setting.initial_signs (S : Setting scope h c d f Y Z P Q R) : AllHold (SFact.Holds V) (initial scope) := by
  have hf : AllHold (SFact.Holds V) (hullFacts scope.triangular) := by
    rcases hs : scope.triangular
    · exact hull_quad S.toFrame (S.positive_FPQ hs)
    · exact hull_tri S.toFrame
  have hp : AllHold (SFact.Holds V) (edgeFacts 6 (hullEdges scope.triangular ++ [(1,2),(2,3),(3,4),(4,1)])) := by
    have z := S.toFrame.centralZ
    have zl := S.toFrame.leg_signs 1
    have ho : 0 < sarea H O Z := by rw [sarea_swap₁₂]; exact neg_pos.mpr zl.1
    have bounds : Z.1 ≤ 1-93/1000 ∧ Z.2 ≤ 1-93/1000 := S.toFrame.central_upper 1 (.inr rfl) z
    have ih := below_edges S (label := 6) (T := Z) rfl (S.toFrame.square 1)
      (by linarith only [bounds.1]) (by linarith only [bounds.2]) zl.2 z.2.1 z.2.2.1 z.2.2.2 ho
    rw [edgeFacts,List.map_append]
    apply ih.append
    apply edges_sound
    intro a b hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with e | e | e | e
    all_goals cases e
    exacts [z.1,z.2.1,z.2.2.1,z.2.2.2]
  have hr := hiTop_facts S (label := 9) (T := R) rfl (S.toFrame.square 4) S.toFrame.topR S.toFrame.rayPR
    (by
      intro hs
      rw [sarea_swap₁₂ F P]
      apply neg_pos.mpr
      cases scope <;> simp [Scope.triangular] at hs
      all_goals exact S.word.2.1)
    (by
      intro hs
      have wp : 0 < sarea P Q R ∧ sarea F Q R < 0 := by
        cases scope <;> simp [Scope.triangular] at hs
        all_goals exact ⟨S.word.2.2.2,S.word.2.2.1⟩
      exact ⟨wp.1,by rw [sarea_swap₁₂ F Q]; exact neg_pos.mpr wp.2⟩)
  have hq : AllHold (SFact.Holds V)
      (if scope.triangular then edgeFacts 8 (hullEdges scope.triangular ++ topEdges scope.triangular) else []) := by
    split_ifs with hs
    · apply hiTop_facts S (label := 8) (T := Q) rfl (S.toFrame.square 3) S.toFrame.topQ S.toFrame.rayPQ
      · intro _
        rw [sarea_swap₁₂ F P]
        apply neg_pos.mpr
        cases scope <;> simp [Scope.triangular] at hs
        all_goals exact S.word.1
      · intro he
        simp [hs] at he
    · simp [AllHold]
  have hy : AllHold (SFact.Holds V)
      (if scope.hasLower then edgeFacts 5 (hullEdges scope.triangular) ++ edgeFacts 5 [(0,1),(1,2),(2,0)] false else []) := by
    split_ifs with hs
    · have hscope : scope = .bittt := by simpa [Scope.hasLower] using hs
      have low := S.lower hscope
      obtain ⟨cd,df,fh⟩ := S.toFrame.lower_edges low
      have bound := S.toFrame.lower_costs low
      apply (below_edges S (label := 5) (T := Y) rfl (S.toFrame.square 0)
        (by linarith only [bound.2.2.1]) (by linarith only [bound.2.2.2.1]) low.1 cd df fh low.2.2).append
      apply edges_sound
      intro a b hm
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with e | e | e
      all_goals cases e
      · change sarea O H Y < 0
        rw [sarea_swap₁₂]
        exact neg_neg_of_pos low.2.2
      · change sarea H C Y < 0
        rw [sarea_swap₁₂]
        exact neg_neg_of_pos low.2.1
      · change sarea C O Y < 0
        rw [sarea_swap₁₂]
        exact neg_neg_of_pos low.1
    · simp [AllHold]
  exact ((((hf.append hp).append hr).append hq).append hy).append (S.toFrame.word_facts S.word)

end

end Heilbronn.Ten.OneCorner.TopTriple
