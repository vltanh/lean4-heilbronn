module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.Metric.Factors
public import Heilbronn.Ten.SignTrace.Interpolation

/-! Polynomial factors common to the remaining seven-contact line classes. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ArcFactors

open Cert Cert.Expr SignTrace Cover

abbrev σ : ℚ := Metric.σ
abbrev Quad := ℕ × ℕ × ℕ × ℕ

def point (C : ℕ → Expr) : ℕ → Expr × Expr
  | 0 => (0,C 0)
  | 1 => (C 1,0)
  | 2 => (C 2,0)
  | 3 => (1,C 3)
  | 4 => (1,C 4)
  | 5 => (C 5,1)
  | 6 => (C 6,C 8)
  | 7 => (0,C 7)
  | 8 => (C 9,C 10)
  | 9 => (C 11,C 12)
  | _ => (0,0)

def triangle (C : ℕ → Expr) (t : Bracket) : Expr :=
  esarea (point C t.1) (point C t.2.1) (point C t.2.2)

def quad (C : ℕ → Expr) (q : Quad) : Expr :=
  let (a,b,c,d) := q
  triangle C (a,b,c)+triangle C (a,c,d)

def signed (s : Bool) (x : Expr) : Expr := if s then x else 0-x

inductive Ear
  | ABC | ABH | BCD | CDE

def Ear.triple : Ear → Bracket
  | .ABC => (0,1,2)
  | .ABH => (0,1,7)
  | .BCD => (1,2,3)
  | .CDE => (2,3,4)

def Ear.left : Ear → Bool
  | .ABC | .ABH => true
  | .BCD | .CDE => false

inductive Factor
  | affine (i : ℕ)
  | tri (t : Bracket) (sg : Bool)
  | triOne (t : Bracket) (r : ℕ)
  | triTwo (t : Bracket)
  | quadOne (q : Quad) (r : ℕ)
  | quadBoth (q : Quad)
  | spread (q : Quad) (i j : ℕ) (sg strong : Bool)
  | EP | EL | ER | SUP | pairBL | pairBR
  | occupiedEar (ear : Ear) (p : ℕ)
  | AHGFE | BCDEF | DEFGH | HABCD | ABCDE
  | UABCD | UCDEF | UEFGH | UGHAB | UBR
  | triangleCap (t : Bracket) (b : ℚ)
  | chain (t : Fin 5 → Fin 8) (forY : Bool) (b : ℚ)
  | square (denominator : ℕ) (constant : ℤ) (coefficients : List ℤ)

def Factor.expr (C affine : ℕ → Expr) : Factor → Expr :=
  let T := triangle C
  let Q := quad C
  fun v => match v with
  | .affine i => affine i
  | .tri t sg => signed sg (T t)-k σ
  | .triOne t _ => T t-k (3*σ)
  | .triTwo t => T t-k ((149/20)*σ)
  | .quadOne q _ => Q q-k ((24/5)*σ)
  | .quadBoth q => Q q-k (8*σ)
  | .spread q i j sg strong =>
    Q q-k ((if strong then 6 else 29/5)*σ)-signed sg (T (i,j,8)-T (i,j,9))
  | .EP => C 5*(1-C 0)-k (4*σ)
  | .EL => C 7*C 2-k (4*σ)
  | .ER => C 4*(1-C 1)-k (4*σ)
  | .SUP => C 5*C 5*(C 8-C 0)-C 5*C 6*(1-C 0)-k (4*σ)*(C 5-C 6)
  | .pairBL => C 7*C 2-T (0,1,2)-T (0,1,7)-k (2*σ)
  | .pairBR => C 4*(1-C 1)-T (1,2,3)-T (2,3,4)-k (2*σ)
  | .occupiedEar e _ => (if e.left then C 7*C 2 else C 4*(1-C 1))-k ((149/20)*σ)
  | .AHGFE => C 5*(1-C 4)+(1-C 5)*(1-C 0-k (11*σ))
  | .BCDEF => C 4*(1-C 5)+(1-C 4)*(1-C 1-k (11*σ))
  | .DEFGH => C 6*(C 7-C 3)+C 8-C 7-k (11*σ)*C 6
  | .HABCD => (C 7-k (11*σ))*(1-C 2)+C 3*C 2
  | .ABCDE => (C 4-k (11*σ))*C 1+C 0*(1-C 1)
  | .UABCD => k (8*σ)-Q (0,1,2,3)
  | .UCDEF => k (8*σ)-Q (2,3,4,5)
  | .UEFGH => k (8*σ)-Q (4,5,6,7)
  | .UGHAB => k (8*σ)-Q (6,7,0,1)
  | .UBR => k (9*σ)-C 4*(1-C 1)
  | .triangleCap t b => k b-T t
  | .chain t forY b =>
    let X := T ((t 0).val,(t 1).val,(t 4).val)
    let Y := T ((t 0).val,(t 3).val,(t 4).val)
    let Z := T ((t 0).val,(t 1).val,(t 3).val)
    if forY then k (11*σ)*Z-k (11*σ-b)*X else k b*Y-k (11*σ)*(X-Z)
  | .square den constant coeffs =>
    let linear := coeffs.zipIdx.foldl
      (fun acc (coeff,i) => acc+k ((coeff : ℚ)/den)*C i) (k ((constant : ℚ)/den))
    linear*linear

end Heilbronn.Ten.SevenBoundary.SingleExterior.ArcFactors
