module

public import Heilbronn.Ten.OneCorner.TwoLowerBothSides.Setting
public import Heilbronn.Ten.OneCorner.TwoLowerSideTop.Factors
public import Heilbronn.Ten.OneCorner.Pentagon.CaseTypes

/-! The cubic factors and the two additional kinds of finite witnesses. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerBothSides

open Cert Expr SignTrace Cover
open Pentagon (σ triangleCost quadCost MeshLabels QuadLabels Split)
open TwoLowerSideTop (Endpoints coord point bracket withSign)

def baseList (m : Model) : List (ℚ × ℚ) :=
  let common := [(347/440,22/25),(347/440,22/25),(968/1735,22/25),(968/1735,22/25),
    (279/880,1471/2200),(93/880,503/1100),(93/880,503/1100),(93/880,1471/2200)]
  let central := [(93/880,907/1000),(93/880,907/1000)]
  let right := [(787/880,1),(93/880,11/25)]
  let left := [(93/880,11/25),(787/880,1)]
  common ++ match m with
  | .URL => central ++ right ++ left
  | .RUL => right ++ central ++ left
  | .RLU => right ++ left ++ central

def baseBounds (m : Model) (i : ℕ) : ℚ × ℚ := (baseList m)[i]?.getD (0,1)

structure CapacityStep where
  hull : Bracket
  inside : List ℕ
  candidate : ℕ
  target : SFact

inductive Step
  | plucker (p : Plucker) (target : SFact)
  | mesh (l : MeshLabels) (sg : Bool)
  | capacity (c : CapacityStep)

structure BoxUpdate where
  hull : Bracket
  index : ℕ
  bound : ℚ
  inside : List ℕ

inductive Factor
  | common (f : TwoLowerSideTop.Factor)
  | affineSum (index : Fin 3)
  | center
  | rightSupport
  | upperQuad (i : ℕ)
  | drop (vertical : Bool) (i : ℕ) (inside : List ℕ)
  | mesh (l : MeshLabels) (sg : Bool) (index : ℕ)
  | spread (q : QuadLabels) (u v i j : ℕ) (sg : Bool)

def Factor.expr (m : Model) (bounds : Endpoints) : Factor → Expr
  | .common f => f.expr bounds
  | .affineSum index =>
    let (u,v) := point bounds m.centralLabel
    match index.val with
    | 0 => u+v-k (787/880)
    | 1 => k (3407/4400)-coord bounds 4-coord bounds 5
    | _ => k (3407/4400)-coord bounds 6-coord bounds 7
  | .center => coord bounds 0*(coord bounds 4-coord bounds 6)+coord bounds 1*(coord bounds 5-coord bounds 7)
  | .rightSupport => coord bounds 2*coord bounds 1*(k 1-coord bounds 1)-k σ
  | .upperQuad i => coord bounds 0*(point bounds i).1+coord bounds 1*(point bounds i).2-k (8*σ)
  | .drop vertical i ps => (if vertical then (point bounds i).2 else (point bounds i).1)-k (triangleCost ps.length)
  | .mesh (a,b,c,y,z,x) sg i =>
    let w := withSign (!sg) (bracket bounds (a,b,c))
    match i with
    | 0 => w + withSign sg (bracket bounds (a,b,z))-k ((3927/500)*σ)
    | 1 => w - withSign sg (bracket bounds (a,c,x))-k ((3927/500)*σ)
    | 2 => w + withSign sg (bracket bounds (b,c,y))-k ((3927/500)*σ)
    | 3 => k ((8/5)*σ)-withSign sg (bracket bounds (y,z,x))
    | _ => withSign (!sg) (bracket bounds (b,y,z))+withSign (!sg) (bracket bounds (a,z,x))+
        withSign sg (bracket bounds (c,y,x))-k ((2427/500)*σ)
  | .spread (a,b,c,d) u v i j sg =>
    bracket bounds (a,b,c)+bracket bounds (a,c,d)-k ((1457/250)*σ)+
      withSign sg (bracket bounds (j,u,v)-bracket bounds (i,u,v))

end Heilbronn.Ten.OneCorner.TwoLowerBothSides
