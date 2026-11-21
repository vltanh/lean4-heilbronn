module

public import Heilbronn.Ten.OneCorner.TopTriple.ScalarRelations
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.Hulls.PentagonEarBounds

/-! The support relations with the exact ear floors and contact gap from a stage. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open TwoLowerSideTop (physicalPoint)
open Pentagon (hasSign hasSign_sound QuadLabels areaQuadOK areaTriangleOK triangleCost)
open LowerCentralSidePair (Domain Seed Endpoint Seed.endpoint valid areaIndex areaVars signed_areaVars_index
  PentagonLabels SignedPoly polygon5OK polarity orientedPoint orientedPoint_area)

def supportTerms (p : PentagonLabels) (sg : Bool) (rate : ℚ) : SignedPoly :=
  let (a,b,_,d,e) := p
  [(1,[(a,b,e),(a,d,e)]),(-rate*polarity sg,[(a,b,e)]),(rate*polarity sg,[(a,b,d)])]

inductive BoundOrigin
  | seed (s : Seed)
  | record (i : ℕ)

structure SignedSeed where
  source : BoundOrigin
  value : ℚ

def SignedSeed.check (scope : Scope) (b : Box) (tb : List SFact) (rs : Array Endpoint)
    (t : Bracket) (sg lower : Bool) (u : SignedSeed) : Bool :=
  let target : Endpoint := ⟨areaIndex t,lower,u.value⟩
  valid t && t.read tb == some sg && match u.source with
  | .seed seed => seedCheck scope b tb u.value seed && decide (seed.endpoint u.value = target)
  | .record i => decide (rs[i]? = some target)

theorem SignedSeed.sound {scope : Scope} {b : Box} {x : ℕ → ℝ} {tb : List SFact}
    (S : Domain (physicalPoint x)) (ht : AllHold (SFact.Holds (physicalPoint x)) tb)
    (hb : b.Holds (tableCoordinates scope.hasLower x)) {rs : Array Endpoint}
    (hr : ∀ i (hi : i < rs.size), rs[i].Holds (areaVars (physicalPoint x)))
    {t : Bracket} {sg lower : Bool} {u : SignedSeed} (hc : u.check scope b tb rs t sg lower = true) :
    if lower then (u.value : ℝ) ≤ sgArea sg (t.eval (physicalPoint x))
    else sgArea sg (t.eval (physicalPoint x)) ≤ (u.value : ℝ) := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at hc
  have hh : (⟨areaIndex t,lower,u.value⟩ : Endpoint).Holds (areaVars (physicalPoint x)) := by
    cases hu : u.source with
    | seed src =>
      simp only [hu,Bool.and_eq_true,decide_eq_true_eq] at hc
      have h := seed_sound S ht hb hc.2.1
      rwa [hc.2.2] at h
    | record i =>
      have hx : rs[i]? = some ⟨areaIndex t,lower,u.value⟩ := by simpa only [hu,decide_eq_true_eq] using hc.2
      have hi := Array.getElem?_eq_some_iff.mp hx
      exact hi.2 ▸ hr i hi.1
  simp only [Endpoint.Holds] at hh
  rwa [signed_areaVars_index t sg ht hc.1.1 hc.1.2]

structure PentagonEars where
  hull : PentagonLabels
  positive : Bool
  roots : ℚ × ℚ × ℚ
  first : SignedSeed
  second : SignedSeed
  third : SignedSeed
  xLower : SignedSeed
  zUpper : SignedSeed
  yLower : SignedSeed
  otherUpper : SignedSeed

def PentagonEars.gain (p : PentagonEars) : ℚ :=
  max 0 (max (p.xLower.value-p.zUpper.value) (p.yLower.value-p.otherUpper.value))

def PentagonEars.rate (p : PentagonEars) : ℚ :=
  (p.roots.1+p.roots.2.1+p.roots.2.2)^2+p.gain

def PentagonEars.terms (p : PentagonEars) : SignedPoly := supportTerms p.hull p.positive p.rate

def PentagonEars.check (scope : Scope) (box : Box) (tb : List SFact) (rs : Array Endpoint) (p : PentagonEars) : Bool :=
  let (a,b,c,d,e) := p.hull
  let sg := p.positive
  polygon5OK tb p.hull sg &&
    p.first.check scope box tb rs (a,b,c) sg true &&
    p.second.check scope box tb rs (b,c,d) sg true &&
    p.third.check scope box tb rs (c,d,e) sg true &&
    p.xLower.check scope box tb rs (a,b,e) sg true &&
    p.zUpper.check scope box tb rs (a,b,d) sg false &&
    p.yLower.check scope box tb rs (a,d,e) sg true &&
    p.otherUpper.check scope box tb rs (b,d,e) sg false &&
    decide (p.roots.1^2 ≤ p.first.value ∧ p.roots.2.1^2 ≤ p.second.value ∧ p.roots.2.2^2 ≤ p.third.value)

private theorem positive_turns {V : ℕ → Point} {tb : List SFact} (ht : AllHold (SFact.Holds V) tb) {sg : Bool}
    {a b c d e : ℕ} (hp : polygon5OK tb (a,b,c,d,e) sg = true) :
    IsConvexPolygon ![orientedPoint sg (V a),orientedPoint sg (V b),orientedPoint sg (V c),
      orientedPoint sg (V d),orientedPoint sg (V e)] := by
  have pos {i j k : ℕ} (hg : hasSign tb (i,j,k) sg = true) :
      0 < sarea (orientedPoint sg (V i)) (orientedPoint sg (V j)) (orientedPoint sg (V k)) := by
    rw [orientedPoint_area]
    change 0 < sgArea sg (Bracket.eval V (i,j,k))
    rw [sgArea_eq_abs (hasSign_sound ht hg)]
    exact abs_pos.mpr (orient_ne_zero (hasSign_sound ht hg))
  simp only [polygon5OK,List.all_eq_true] at hp
  intro i j k hij hjk
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals
    first | exact False.elim (by revert hij hjk; decide)
          | exact pos (hp _ (by simp))

theorem PentagonEars.nonneg {scope : Scope} {box : Box} {x : ℕ → ℝ} {tb : List SFact}
    (S : Domain (physicalPoint x)) (ht : AllHold (SFact.Holds (physicalPoint x)) tb)
    (hb : box.Holds (tableCoordinates scope.hasLower x)) {rs : Array Endpoint}
    (hr : ∀ i (hi : i < rs.size), rs[i].Holds (areaVars (physicalPoint x))) {p : PentagonEars}
    (hc : p.check scope box tb rs = true) :
    0 ≤ p.terms.evaluate (physicalPoint x) := by
  let V := physicalPoint x
  rcases p with ⟨⟨a,b,c,d,e⟩,sg,⟨u,v,w⟩,i,j,k,xl,zu,yl,ou⟩
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨poly,hi⟩,hj⟩,hk⟩,hX⟩,hZ⟩,hY⟩,hO⟩,⟨hu,hv,hw⟩⟩ := hc
  have hpoly := positive_turns ht poly
  let A := orientedPoint sg (V a)
  let B := orientedPoint sg (V b)
  let C := orientedPoint sg (V c)
  let D := orientedPoint sg (V d)
  let E := orientedPoint sg (V e)
  have bound {t : Bracket} {s : SignedSeed} {r : ℚ} (hs : s.check scope box tb rs t sg true = true)
      (hroot : r^2 ≤ s.value) : (r : ℝ)^2 ≤ sgArea sg (t.eval V) :=
    (show (r : ℝ)^2 ≤ s.value by exact_mod_cast hroot).trans (SignedSeed.sound S ht hb hr hs)
  have eu := bound hi hu
  have ev := bound hj hv
  have ew := bound hk hw
  have xlo : (xl.value : ℝ) ≤ sarea A B E := by
    simpa only [A,B,E,orientedPoint_area,Bracket.eval,ite_true] using SignedSeed.sound S ht hb hr hX
  have zhi : sarea A B D ≤ (zu.value : ℝ) := by
    simpa only [A,B,D,orientedPoint_area,Bracket.eval,Bool.false_eq_true,ite_false] using SignedSeed.sound S ht hb hr hZ
  have ylo : (yl.value : ℝ) ≤ sarea A D E := by
    simpa only [A,D,E,orientedPoint_area,Bracket.eval,ite_true] using SignedSeed.sound S ht hb hr hY
  have ohi : sarea B D E ≤ (ou.value : ℝ) := by
    simpa only [B,D,E,orientedPoint_area,Bracket.eval,Bool.false_eq_true,ite_false] using SignedSeed.sound S ht hb hr hO
  let g : ℝ := max 0 (max ((xl.value : ℝ)-zu.value) ((yl.value : ℝ)-ou.value))
  have g₀ : 0 ≤ g := le_max_left _ _
  have gap (h : 0 < sarea A B E-sarea A B D) : g ≤ sarea A B E-sarea A B D := by
    have e : sarea A D E-sarea B D E = sarea A B E-sarea A B D := by
      dsimp [sarea]
      ring
    apply max_le h.le
    exact max_le (by linarith only [xlo,zhi]) (by linarith only [ylo,ohi,e])
  have product := PentagonSupport.ear_product_bound hpoly (g := g)
    (by simpa only [A,B,C,orientedPoint_area,Bracket.eval] using eu)
    (by simpa only [B,C,D,orientedPoint_area,Bracket.eval] using ev)
    (by simpa only [C,D,E,orientedPoint_area,Bracket.eval] using ew) g₀ gap
  simp only [orientedPoint_area] at product
  cases sg <;> norm_num [terms,rate,gain,supportTerms,SignedPoly.evaluate,Bracket.eval,polarity,sgArea,g] at product ⊢ <;>
    nlinarith only [product]

theorem PentagonEars.index_nonneg {scope : Scope} {box : Box} {x : ℕ → ℝ} {tb : List SFact}
    (S : Domain (physicalPoint x)) (ht : AllHold (SFact.Holds (physicalPoint x)) tb)
    (hb : box.Holds (tableCoordinates scope.hasLower x)) {rs : Array Endpoint}
    (hr : ∀ i (hi : i < rs.size), rs[i].Holds (areaVars (physicalPoint x))) {p : PentagonEars} {r : Polynomial}
    (hc : p.check scope box tb rs = true) (he : p.terms.index tb = some r) : 0 ≤ r.eval (areaVars (physicalPoint x)) := by
  rw [SignedPoly.index_sound ht he]
  exact p.nonneg S ht hb hr hc

structure OppositeEars where
  hull : QuadLabels
  positive : Bool
  inside : List ℕ
  first : List ℕ
  second : List ℕ
  rate : ℚ

def earMultiplier : ℕ → ℚ
  | 0 => 1
  | 1 => 3
  | _ => 149/20

def OppositeEars.terms (r : OppositeEars) : SignedPoly :=
  let (a,b,c,d) := r.hull
  let q := r.rate * (93/1000) * polarity r.positive
  [(1,[(a,b,d),(a,b,c)]),(-q,[(a,b,d)]),(q,[(a,c,d)])]

def OppositeEars.check (tb : List SFact) (r : OppositeEars) : Bool :=
  let (a,b,c,d) := r.hull
  let k := earMultiplier r.first.length
  let l := earMultiplier r.second.length
  areaQuadOK tb r.hull r.positive r.inside &&
    areaTriangleOK tb (a,c,d) r.positive r.first && areaTriangleOK tb (b,c,d) r.positive r.second &&
    decide (0 ≤ r.rate ∧ 0 < k ∧ (r.rate-k-l)^2 ≤ 4*k*l ∧
      k*(93/1000) ≤ triangleCost r.first.length ∧ l*(93/1000) ≤ triangleCost r.second.length)

theorem OppositeEars.nonneg {V : ℕ → Point} (S : Domain V) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {r : OppositeEars} (hc : r.check tb = true) :
    0 ≤ r.terms.evaluate V := by
  rcases r with ⟨⟨a,b,c,d⟩,sg,ps,x,y,q⟩
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hq,hx⟩,hy⟩,⟨q₀,k₀,disc,kCost,lCost⟩⟩ := hc
  let k : ℚ := earMultiplier x.length
  let l : ℚ := earMultiplier y.length
  have pos : 0 < (k : ℝ) := by exact_mod_cast k₀
  have posq : 0 ≤ (q : ℝ) := by exact_mod_cast q₀
  have e : ((q : ℝ)-k-l)^2 ≤ 4*(k : ℝ)*l := by exact_mod_cast disc
  have lo₁ : (k : ℝ)*(93/1000) ≤ (triangleCost x.length : ℝ) := by
    have h : (↑(k*(93/1000 : ℚ)) : ℝ) ≤ (triangleCost x.length : ℝ) := by exact_mod_cast kCost
    norm_num at h
    exact h
  have lo₂ : (l : ℝ)*(93/1000) ≤ (triangleCost y.length : ℝ) := by
    have h : (↑(l*(93/1000 : ℚ)) : ℝ) ≤ (triangleCost y.length : ℝ) := by exact_mod_cast lCost
    norm_num at h
    exact h
  have hp := SixBoundary.LowerUpperPairSide.opposite_triangle_support S ht a b c d sg ps x y
    q k l hq hx hy posq pos e lo₁ lo₂
  cases sg <;> norm_num [terms,SignedPoly.evaluate,Bracket.eval,polarity,sgArea] at hp ⊢ <;>
    linarith only [hp]

theorem OppositeEars.index_nonneg {V : ℕ → Point} (S : Domain V) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {r : OppositeEars} {p : Polynomial}
    (hc : r.check tb = true) (he : r.terms.index tb = some p) : 0 ≤ p.eval (areaVars V) := by
  rw [SignedPoly.index_sound ht he]
  exact r.nonneg S ht hc

end Heilbronn.Ten.OneCorner.TopTriple
