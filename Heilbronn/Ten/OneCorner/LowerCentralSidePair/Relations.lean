module

public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.ScalarAreas
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.Mesh
public import Heilbronn.Ten.OneCorner.Pentagon.MeshBounds
public import Heilbronn.Ten.Hulls.QuadrilateralSupport
public import Heilbronn.Ten.Hulls.PentagonSupport

/-! Actual determinant identities and area inequalities underlying scalar interval updates. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralSidePair

open TwoLowerSideTop (coordinates physicalPoint)
open TwoLowerBothSides (positiveOrder meshOK)
open Pentagon (MeshLabels QuadLabels labelsOK labelsOK_sound hasSign hasSign_sound triangleInside
  triangleInside_sound atLabels areaQuadOK quadCost quadConvex_sound quadInside_sound mesh_bounds)
open Cover SignTrace IntervalCertificate

abbrev SignedPoly := List (ℚ × List Bracket)

def polarity (sg : Bool) : ℚ := if sg then 1 else -1

def SignedPoly.evaluate (p : SignedPoly) (V : ℕ → Point) : ℝ :=
  (p.map (fun (r,ts) => (r : ℝ)*(ts.map (Bracket.eval V)).prod)).sum

def indexFactors (tb : List SFact) : List Bracket → Option (ℚ × List ℕ)
  | [] => some (1,[])
  | t :: ts => do
    if !valid t then none else
      let sg ← t.read tb
      let (sign,rest) ← indexFactors tb ts
      some (polarity sg*sign,areaIndex t::rest)

def SignedPoly.index (tb : List SFact) : SignedPoly → Option Polynomial
  | [] => some []
  | (coeff,ts) :: ps => do
    let (sg,args) ← indexFactors tb ts
    let rest ← SignedPoly.index tb ps
    some ((coeff*sg,args)::rest)

section
variable {V : ℕ → Point}

private theorem indexFactors_sound {tb : List SFact} (ht : AllHold (SFact.Holds V) tb)
    {ts : List Bracket} {sg : ℚ} {args : List ℕ} (hc : indexFactors tb ts = some (sg,args)) :
    (ts.map (Bracket.eval V)).prod = (sg : ℝ)*(args.map (areaVars V)).prod := by
  induction ts generalizing sg args with
  | nil =>
    simp [indexFactors] at hc
    obtain ⟨rfl,rfl⟩ := hc
    norm_num
  | cons t ts ih =>
    by_cases hv : valid t = true
    · rcases hs : t.read tb with _ | sign
      · simp [indexFactors,hv,hs] at hc
      rcases hr : indexFactors tb ts with _ | ⟨value,rest⟩
      · simp [indexFactors,hv,hs,hr] at hc
      simp only [indexFactors,hv,Bool.not_true,Bool.false_eq_true,ite_false,hs,Option.bind_some,
        hr,Option.some.injEq,Prod.mk.injEq] at hc
      obtain ⟨rfl,rfl⟩ := hc
      have h := signed_areaVars_index t sign ht hv hs
      cases sign <;> simp [polarity,sgArea] at h ⊢ <;> rw [ih hr] <;> linarith only
        [congrArg (fun x => x * ((value : ℝ)*(rest.map (areaVars V)).prod)) h]
    · have hv' : valid t = false := Bool.eq_false_of_not_eq_true hv
      simp [indexFactors,hv'] at hc

theorem SignedPoly.index_sound {tb : List SFact} (ht : AllHold (SFact.Holds V) tb)
    {p : SignedPoly} {q : Polynomial} (hc : SignedPoly.index tb p = some q) :
    q.eval (areaVars V) = SignedPoly.evaluate p V := by
  induction p generalizing q with
  | nil =>
    have he : q = [] := Option.some.inj hc.symm
    subst q
    rfl
  | cons t p ih =>
    obtain ⟨r,ts⟩ := t
    rcases h₁ : indexFactors tb ts with _ | ⟨sg,args⟩
    · simp [SignedPoly.index,h₁] at hc
    rcases h₂ : SignedPoly.index tb p with _ | rest
    · simp [SignedPoly.index,h₁,h₂] at hc
    simp only [SignedPoly.index,h₁,h₂] at hc
    change some ((r*sg,args)::rest) = some q at hc
    obtain rfl := Option.some.inj hc
    simp only [IntervalCertificate.Polynomial.eval,SignedPoly.evaluate,List.map_cons,List.sum_cons,Rat.cast_mul]
    have he := ih h₂
    simp only [IntervalCertificate.Polynomial.eval,SignedPoly.evaluate] at he
    rw [he,indexFactors_sound ht h₁]
    ring

end

abbrev PentagonLabels := ℕ × ℕ × ℕ × ℕ × ℕ

inductive Relation
  | fan (t : Bracket) (r : ℕ)
  | affine (q : QuadLabels)
  | plucker (p : Plucker)
  | six (i j a b c p : ℕ)
  | contact (i : Fin 3)
  | anchorQuad (alternate : Bool)
  | quad (q : QuadLabels) (ps : List ℕ) (alternate : Bool)
  | supportPent (p : PentagonLabels) (sg : Bool)
  | supportQuad (q : QuadLabels) (ps : List ℕ) (sg : Bool) (mode : Fin 3)
  | mesh (l : MeshLabels) (sg : Bool) (i : Fin 4)

def Relation.equation : Relation → Bool
  | .fan .. | .affine .. | .plucker .. | .six .. => true
  | _ => false

def supportRate : Fin 3 → ℚ
  | 0 => 29/5
  | 1 => 1142/125
  | _ => 299/31

def Relation.terms : Relation → SignedPoly
  | .fan (a,b,c) r => [(1,[(a,b,c)]),(-1,[(a,b,r)]),(-1,[(b,c,r)]),(-1,[(c,a,r)])]
  | .affine (a,b,c,d) => [(1,[(a,b,c)]),(1,[(a,c,d)]),(-1,[(a,b,d)]),(-1,[(b,c,d)])]
  | .plucker ⟨p,a,b,c,d⟩ => [(1,[(p,a,b),(p,c,d)]),(-1,[(p,a,c),(p,b,d)]),(1,[(p,a,d),(p,b,c)])]
  | .six i j a b c p =>
    [(1,[(a,b,c),(i,j,p)]),(-1,[(p,b,c),(i,j,a)]),(-1,[(a,p,c),(i,j,b)]),(-1,[(a,b,p),(i,j,c)])]
  | .contact 0 => [(1,[(1,0,3)]),(-1,[(0,2,4)])]
  | .contact 1 => [(1,[(1,0,2)]),(-1,[(0,2,3)])]
  | .contact _ => [(1,[(1,0,2)]),(-1,[(1,0,4)])]
  | .anchorQuad false => [(1,[]),(-1,[(1,2,3)]),(-1,[(1,3,4)])]
  | .anchorQuad true => [(1,[]),(-1,[(1,2,4)]),(-1,[(2,3,4)])]
  | .quad (a,b,c,d) ps alt =>
    (-(quadCost ps.length),[])::if alt then [(1,[(a,b,d)]),(1,[(b,c,d)])] else [(1,[(a,b,c)]),(1,[(a,c,d)])]
  | .supportPent (a,b,c,d,e) sg =>
    [(1,[(a,b,e),(a,d,e)]),(-(11*(93/1000))*polarity sg,[(a,b,e)]),(11*(93/1000)*polarity sg,[(a,b,d)])]
  | .supportQuad (a,b,c,d) _ sg mode =>
    let k := supportRate mode*(93/1000)*polarity sg
    [(1,[(a,b,d),(a,b,c)]),(-k,[(a,b,d)]),(k,[(a,c,d)])]
  | .mesh l sg i =>
    let (a,b,c,y,z,x) := positiveOrder l sg
    if i = 3 then [((8/5)*(93/1000),[]),(-1,[(z,x,y)])]
    else
      let ear := if i = 0 then (a,b,z) else if i = 1 then (b,c,x) else (c,a,y)
      [(1,[(a,b,c)]),(-1,[ear]),(-(3927/500)*(93/1000),[])]

def polygon5OK (tb : List SFact) (p : PentagonLabels) (sg : Bool) : Bool :=
  let (a,b,c,d,e) := p
  [(a,b,c),(a,b,d),(a,b,e),(a,c,d),(a,c,e),(a,d,e),(b,c,d),(b,c,e),(b,d,e),(c,d,e)].all
    (fun t => hasSign tb t sg)

def Relation.premise (r : Relation) (tb : List SFact) : Bool :=
  match r with
  | .quad q ps _ => areaQuadOK tb q true ps
  | .mesh l sg _ => meshOK tb l sg
  | .supportPent (a,b,c,d,e) sg => labelsOK [a,b,c,d,e] && polygon5OK tb (a,b,c,d,e) sg
  | .supportQuad (a,b,c,d) ps sg mode =>
    areaQuadOK tb (a,b,c,d) sg ps && decide (ps.length = if mode = 0 then 1 else 2) &&
      (if mode = 2 then ps.all (fun p => triangleInside tb (a,b,c) sg p && triangleInside tb (a,b,d) sg p) else true)
  | _ => true

def SignedPoly.negate (p : SignedPoly) : SignedPoly :=
  p.map (fun (c,ts) => (-c,ts))

def Relation.index (r : Relation) (tb : List SFact) (positive : Bool) : Option Polynomial :=
  if r.premise tb && (positive || r.equation) then
    SignedPoly.index tb (if positive then r.terms else r.terms.negate) else none

theorem SignedPoly.negate_eval (p : SignedPoly) (V : ℕ → Point) :
    SignedPoly.evaluate p.negate V = -SignedPoly.evaluate p V := by
  induction p with
  | nil => norm_num [SignedPoly.negate,SignedPoly.evaluate]
  | cons t p ih =>
    obtain ⟨a,ts⟩ := t
    simp only [SignedPoly.negate,SignedPoly.evaluate,List.map_cons,List.sum_cons,Rat.cast_neg,neg_mul] at *
    rw [ih,neg_add]

theorem Relation.eq_zero_of_equation {r : Relation} (hc : r.equation = true) (V : ℕ → Point) :
    SignedPoly.evaluate r.terms V = 0 := by
  cases r with
  | fan t s =>
    obtain ⟨a,b,c⟩ := t
    norm_num [Relation.terms,SignedPoly.evaluate,Bracket.eval]
    linarith only [sarea_add_sarea_add_sarea (V a) (V b) (V c) (V s)]
  | affine q =>
    obtain ⟨a,b,c,d⟩ := q
    norm_num [Relation.terms,SignedPoly.evaluate,Bracket.eval,sarea]
    ring
  | plucker p =>
    cases p
    norm_num [Relation.terms,SignedPoly.evaluate,Bracket.eval,sarea]
    ring
  | six =>
    norm_num [Relation.terms,SignedPoly.evaluate,Bracket.eval,sarea]
    ring
  | _ => cases hc

end Heilbronn.Ten.OneCorner.LowerCentralSidePair
