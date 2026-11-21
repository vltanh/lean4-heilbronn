module

public import Heilbronn.Ten.OneCorner.TopTriple.AreaBounds

/-! Quadrilateral capacity in a physical coordinate box. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open TwoLowerSideTop (physicalPoint)
open LowerCentralSidePair (Domain signedPoly signedPoly_eval opposite_orient orient_of_side)
open Pentagon (QuadLabels areaQuadOK labelsOK labelsOK_sound hasSign hasSign_sound quadConvex quadConvex_sound
  quadInside quadInside_sound quadCost)
open Nine.QuadrilateralHull (InQuad quadArea)

def quadPolynomial (q : QuadLabels) : Polynomial :=
  signedPoly (q.1,q.2.1,q.2.2.1) true ++ signedPoly (q.1,q.2.2.1,q.2.2.2) true

def quadCap (scope : Scope) (b : Box) (q : QuadLabels) (cap : ℚ) : Bool :=
  let p := quadPolynomial q
  tableSupport scope p.support && p.multiaffine &&
    (endpoints b.lower b.upper p.support).all (fun w => decide (p.cornerValue w ≤ cap))

theorem quadCap_sound {scope : Scope} {b : Box} {q : QuadLabels} {cap : ℚ} {x : ℕ → ℝ}
    (hb : b.Holds (tableCoordinates scope.hasLower x)) (hc : quadCap scope b q cap = true) :
    2*quadArea (physicalPoint x q.1) (physicalPoint x q.2.1) (physicalPoint x q.2.2.1)
      (physicalPoint x q.2.2.2) ≤ (cap : ℝ) := by
  simp only [quadCap,Bool.and_eq_true] at hc
  have h := (quadPolynomial q).le_of_corners hc.1.2 _ _ _ _ (fun i _ => hb i) hc.2
  rw [eval_tableCoordinates hc.1.1] at h
  have eq (p q : Polynomial) : (p++q).eval x = p.eval x+q.eval x := by
    let term (t : ℚ × List ℕ) : ℝ := (t.1 : ℝ)*(t.2.map x).prod
    change ((p++q).map term).sum = (p.map term).sum+(q.map term).sum
    rw [List.map_append,List.sum_append]
  simp only [quadPolynomial,eq,signedPoly_eval,sgArea,ite_true,Bracket.eval] at h
  unfold quadArea
  linarith only [h]

structure QuadCapacity where
  hull : QuadLabels
  occupants : List ℕ
  candidate : ℕ
  target : SFact
  ceiling : ℚ

def QuadCapacity.edgeCheck (v : QuadCapacity) (tb : List SFact) : Bool :=
  let (a,b,c,d) := v.hull
  let p := v.candidate
  let w := v.target
  let e := fun i j => hasSign tb (i,j,p) true
  (w == Bracket.fact (a,b,p) false && e b c && e c d && e d a) ||
  (w == Bracket.fact (b,c,p) false && e a b && e c d && e d a) ||
  (w == Bracket.fact (c,d,p) false && e a b && e b c && e d a) ||
  (w == Bracket.fact (d,a,p) false && e a b && e b c && e c d)

def QuadCapacity.check (scope : Scope) (box : Box) (tb : List SFact) (v : QuadCapacity) : Bool :=
  let (a,b,c,d) := v.hull
  let ps := v.occupants
  labelsOK (a::b::c::d::v.candidate::ps) && decide (ps.length < 3) && quadConvex tb v.hull &&
    ps.all (quadInside tb v.hull) && quadCap scope box v.hull v.ceiling &&
    decide (v.ceiling < quadCost (ps.length+1)) && v.edgeCheck tb

theorem QuadCapacity.sound {scope : Scope} {box : Box} {x : ℕ → ℝ}
    (S : Domain (physicalPoint x)) (hb : box.Holds (tableCoordinates scope.hasLower x)) {tb : List SFact}
    (ht : AllHold (SFact.Holds (physicalPoint x)) tb) {v : QuadCapacity} (hc : v.check scope box tb = true) :
    SFact.Holds (physicalPoint x) v.target := by
  let V := physicalPoint x
  rcases v with ⟨⟨a,b,c,d⟩,ps,p,t,r⟩
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨lab,len⟩,cv⟩,inn⟩,cap⟩,gap⟩,edges⟩ := hc
  obtain ⟨hl,hn⟩ := labelsOK_sound lab
  have contra (hi : InQuad (V p) (V a) (V b) (V c) (V d)) : False := by
    have low := S.quad_cost (ps := p::ps) (by simp; omega) hl hn (quadConvex_sound ht cv)
      (fun k hk => by
        rcases List.mem_cons.mp hk with rfl | hk
        · exact hi
        · exact quadInside_sound ht (inn k hk))
    have up := quadCap_sound hb cap
    have bad : (r : ℝ) < (quadCost (ps.length+1) : ℝ) := by exact_mod_cast gap
    exact (low.trans up).not_gt bad
  have dist : a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ d ≠ a ∧ a ≠ p ∧ b ≠ p ∧ c ≠ p ∧ d ≠ p := by
    simp only [List.nodup_cons,List.mem_cons,not_or] at hn
    tauto
  have neg (i j : ℕ) (hi : i ∈ [a,b,c,d]) (hj : j ∈ [a,b,c,d]) (hij : i ≠ j)
      (ip : i ≠ p) (jp : j ≠ p) (hi' : 0 < sarea (V i) (V j) (V p) → False) :
      SFact.Holds V (Bracket.fact (i,j,p) false) := by
    have lt (k : ℕ) (hk : k ∈ [a,b,c,d]) : k < 10 := hl _ (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hk ⊢
      tauto)
    have hn' := S.nonzero (lt i hi) (lt j hj) (hl _ (by simp)) hij jp ip
    exact Bracket.fact_intro _ false (orient_of_side (opposite_orient (sg := true) hn' hi'))
  simp only [edgeCheck,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at edges
  rcases dist with ⟨ab,bc,cd,da,ap,bp,cp,dp⟩
  rcases edges with ((⟨⟨⟨rfl,bc'⟩,cd'⟩,da'⟩ | ⟨⟨⟨rfl,ab'⟩,cd'⟩,da'⟩) |
    ⟨⟨⟨rfl,ab'⟩,bc'⟩,da'⟩) | ⟨⟨⟨rfl,ab'⟩,bc'⟩,cd'⟩
  · exact neg a b (by simp) (by simp) ab ap bp
      (fun ab' => contra ⟨ab',hasSign_sound ht bc',hasSign_sound ht cd',hasSign_sound ht da'⟩)
  · exact neg b c (by simp) (by simp) bc bp cp
      (fun bc' => contra ⟨hasSign_sound ht ab',bc',hasSign_sound ht cd',hasSign_sound ht da'⟩)
  · exact neg c d (by simp) (by simp) cd cp dp
      (fun cd' => contra ⟨hasSign_sound ht ab',hasSign_sound ht bc',cd',hasSign_sound ht da'⟩)
  · exact neg d a (by simp) (by simp) da dp ap
      (fun da' => contra ⟨hasSign_sound ht ab',hasSign_sound ht bc',hasSign_sound ht cd',da'⟩)

end Heilbronn.Ten.OneCorner.TopTriple
