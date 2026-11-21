module

public import Heilbronn.Ten.OneCorner.ThreeLowerSideCentral.Tables
public import Heilbronn.Ten.OneCorner.ThreeLowerSide.LineRoots
public import Heilbronn.Ten.OneCorner.Pentagon.CaseTypes
public import Heilbronn.Ten.OneCorner.ThreeLowerSide.Replay

/-! The roots and terminal sign deductions from C1_THREE_LOWER_ONE_SIDE.md. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.ThreeLowerSideCentral

open Pentagon ThreeLowerSide Cover SignTrace

def rootTrees : Fin 36 → Cover.Tree Split := ![
  .node ⟨(0,5,9), by decide⟩ [.closed 0, .closed 1],
  .closed 2,
  .closed 3,
  .closed 4,
  .closed 5,
  .closed 6,
  .closed 7,
  .closed 8,
  .closed 9,
  .closed 10,
  .closed 11,
  .closed 12,
  .closed 13,
  .closed 14,
  .closed 15,
  .node ⟨(0,5,8), by decide⟩ [.node ⟨(0,7,8), by decide⟩ [.closed 16, .node ⟨(0,7,9), by decide⟩ [.closed 17, .closed 18]], .closed 19],
  .node ⟨(0,5,8), by decide⟩ [.node ⟨(0,7,8), by decide⟩ [.closed 20, .node ⟨(0,7,9), by decide⟩ [.closed 21, .closed 22]], .node ⟨(0,6,8), by decide⟩ [.node ⟨(0,7,9), by decide⟩ [.closed 23, .closed 24], .closed 25]],
  .closed 26,
  .closed 27,
  .closed 28,
  .closed 29,
  .closed 30,
  .closed 31,
  .node ⟨(0,5,9), by decide⟩ [.closed 32, .closed 33],
  .closed 34,
  .node ⟨(0,5,9), by decide⟩ [.node ⟨(0,6,8), by decide⟩ [.closed 35, .node ⟨(0,7,9), by decide⟩ [.closed 36, .node ⟨(1,3,9), by decide⟩ [.node ⟨(2,4,9), by decide⟩ [.closed 37, .node ⟨(5,6,9), by decide⟩ [.closed 38, .closed 39]], .closed 40]]], .node ⟨(0,6,8), by decide⟩ [.closed 41, .node ⟨(0,6,9), by decide⟩ [.node ⟨(1,3,9), by decide⟩ [.node ⟨(2,4,9), by decide⟩ [.closed 42, .node ⟨(5,7,9), by decide⟩ [.closed 43, .closed 44]], .closed 45], .closed 46]]],
  .node ⟨(0,5,9), by decide⟩ [.closed 47, .node ⟨(0,6,8), by decide⟩ [.closed 48, .node ⟨(0,6,9), by decide⟩ [.node ⟨(2,4,9), by decide⟩ [.closed 49, .closed 50], .closed 51]]],
  .closed 52,
  .closed 53,
  .closed 54,
  .closed 55,
  .closed 56,
  .closed 57,
  .closed 58,
  .closed 59,
  .closed 60]

def pathFacts : ℕ → Option (List SFact)
  | 0 => some (rootSigns 0 ++ [Bracket.fact (0,5,9) false]) -- RU.R0m
  | 1 => some (rootSigns 0 ++ [Bracket.fact (0,5,9) true]) -- RU.R0p
  | 2 => some (rootSigns 1 ++ []) -- RU.R1
  | 3 => some (rootSigns 2 ++ []) -- RU.R2
  | 4 => some (rootSigns 3 ++ []) -- RU.R3
  | 5 => some (rootSigns 4 ++ []) -- RU.R4
  | 6 => some (rootSigns 5 ++ []) -- RU.R5
  | 7 => some (rootSigns 6 ++ []) -- RU.R6
  | 8 => some (rootSigns 7 ++ []) -- RU.R7
  | 9 => some (rootSigns 8 ++ []) -- RU.R8
  | 10 => some (rootSigns 0 ++ []) -- UR.R0
  | 11 => some (rootSigns 1 ++ []) -- UR.R1
  | 12 => some (rootSigns 2 ++ []) -- UR.R2
  | 13 => some (rootSigns 3 ++ []) -- UR.R3
  | 14 => some (rootSigns 4 ++ []) -- UR.R4
  | 15 => some (rootSigns 5 ++ []) -- UR.R5
  | 16 => some (rootSigns 6 ++ [Bracket.fact (0,5,8) false, Bracket.fact (0,7,8) false]) -- UR.R6mm
  | 17 => some (rootSigns 6 ++ [Bracket.fact (0,5,8) false, Bracket.fact (0,7,8) true, Bracket.fact (0,7,9) false]) -- UR.R6mpm
  | 18 => some (rootSigns 6 ++ [Bracket.fact (0,5,8) false, Bracket.fact (0,7,8) true, Bracket.fact (0,7,9) true]) -- UR.R6mpp
  | 19 => some (rootSigns 6 ++ [Bracket.fact (0,5,8) true]) -- UR.R6p
  | 20 => some (rootSigns 7 ++ [Bracket.fact (0,5,8) false, Bracket.fact (0,7,8) false]) -- UR.R7mm
  | 21 => some (rootSigns 7 ++ [Bracket.fact (0,5,8) false, Bracket.fact (0,7,8) true, Bracket.fact (0,7,9) false]) -- UR.R7mpm
  | 22 => some (rootSigns 7 ++ [Bracket.fact (0,5,8) false, Bracket.fact (0,7,8) true, Bracket.fact (0,7,9) true]) -- UR.R7mpp
  | 23 => some (rootSigns 7 ++ [Bracket.fact (0,5,8) true, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) false]) -- UR.R7pmm
  | 24 => some (rootSigns 7 ++ [Bracket.fact (0,5,8) true, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true]) -- UR.R7pmp
  | 25 => some (rootSigns 7 ++ [Bracket.fact (0,5,8) true, Bracket.fact (0,6,8) true]) -- UR.R7pp
  | 26 => some (rootSigns 8 ++ []) -- UR.R8
  | 27 => some (rootSigns 0 ++ []) -- LU.R0
  | 28 => some (rootSigns 1 ++ []) -- LU.R1
  | 29 => some (rootSigns 2 ++ []) -- LU.R2
  | 30 => some (rootSigns 3 ++ []) -- LU.R3
  | 31 => some (rootSigns 4 ++ []) -- LU.R4
  | 32 => some (rootSigns 5 ++ [Bracket.fact (0,5,9) false]) -- LU.R5m
  | 33 => some (rootSigns 5 ++ [Bracket.fact (0,5,9) true]) -- LU.R5p
  | 34 => some (rootSigns 6 ++ []) -- LU.R6
  | 35 => some (rootSigns 7 ++ [Bracket.fact (0,5,9) false, Bracket.fact (0,6,8) false]) -- LU.R7mm
  | 36 => some (rootSigns 7 ++ [Bracket.fact (0,5,9) false, Bracket.fact (0,6,8) true, Bracket.fact (0,7,9) false]) -- LU.R7mpm
  | 37 => some (rootSigns 7 ++ [Bracket.fact (0,5,9) false, Bracket.fact (0,6,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,3,9) false, Bracket.fact (2,4,9) false]) -- LU.R7mppmm
  | 38 => some (rootSigns 7 ++ [Bracket.fact (0,5,9) false, Bracket.fact (0,6,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,3,9) false, Bracket.fact (2,4,9) true, Bracket.fact (5,6,9) false]) -- LU.R7mppmpm
  | 39 => some (rootSigns 7 ++ [Bracket.fact (0,5,9) false, Bracket.fact (0,6,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,3,9) false, Bracket.fact (2,4,9) true, Bracket.fact (5,6,9) true]) -- LU.R7mppmpp
  | 40 => some (rootSigns 7 ++ [Bracket.fact (0,5,9) false, Bracket.fact (0,6,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,3,9) true]) -- LU.R7mppp
  | 41 => some (rootSigns 7 ++ [Bracket.fact (0,5,9) true, Bracket.fact (0,6,8) false]) -- LU.R7pm
  | 42 => some (rootSigns 7 ++ [Bracket.fact (0,5,9) true, Bracket.fact (0,6,8) true, Bracket.fact (0,6,9) false, Bracket.fact (1,3,9) false, Bracket.fact (2,4,9) false]) -- LU.R7ppmmm
  | 43 => some (rootSigns 7 ++ [Bracket.fact (0,5,9) true, Bracket.fact (0,6,8) true, Bracket.fact (0,6,9) false, Bracket.fact (1,3,9) false, Bracket.fact (2,4,9) true, Bracket.fact (5,7,9) false]) -- LU.R7ppmmpm
  | 44 => some (rootSigns 7 ++ [Bracket.fact (0,5,9) true, Bracket.fact (0,6,8) true, Bracket.fact (0,6,9) false, Bracket.fact (1,3,9) false, Bracket.fact (2,4,9) true, Bracket.fact (5,7,9) true]) -- LU.R7ppmmpp
  | 45 => some (rootSigns 7 ++ [Bracket.fact (0,5,9) true, Bracket.fact (0,6,8) true, Bracket.fact (0,6,9) false, Bracket.fact (1,3,9) true]) -- LU.R7ppmp
  | 46 => some (rootSigns 7 ++ [Bracket.fact (0,5,9) true, Bracket.fact (0,6,8) true, Bracket.fact (0,6,9) true]) -- LU.R7ppp
  | 47 => some (rootSigns 8 ++ [Bracket.fact (0,5,9) false]) -- LU.R8m
  | 48 => some (rootSigns 8 ++ [Bracket.fact (0,5,9) true, Bracket.fact (0,6,8) false]) -- LU.R8pm
  | 49 => some (rootSigns 8 ++ [Bracket.fact (0,5,9) true, Bracket.fact (0,6,8) true, Bracket.fact (0,6,9) false, Bracket.fact (2,4,9) false]) -- LU.R8ppmm
  | 50 => some (rootSigns 8 ++ [Bracket.fact (0,5,9) true, Bracket.fact (0,6,8) true, Bracket.fact (0,6,9) false, Bracket.fact (2,4,9) true]) -- LU.R8ppmp
  | 51 => some (rootSigns 8 ++ [Bracket.fact (0,5,9) true, Bracket.fact (0,6,8) true, Bracket.fact (0,6,9) true]) -- LU.R8ppp
  | 52 => some (rootSigns 0 ++ []) -- UL.R0
  | 53 => some (rootSigns 1 ++ []) -- UL.R1
  | 54 => some (rootSigns 2 ++ []) -- UL.R2
  | 55 => some (rootSigns 3 ++ []) -- UL.R3
  | 56 => some (rootSigns 4 ++ []) -- UL.R4
  | 57 => some (rootSigns 5 ++ []) -- UL.R5
  | 58 => some (rootSigns 6 ++ []) -- UL.R6
  | 59 => some (rootSigns 7 ++ []) -- UL.R7
  | 60 => some (rootSigns 8 ++ []) -- UL.R8
  | _ => none

def trace : ℕ → List Derivation
  | 0 => [
    .implication (0,6,8) false .ray,
    .implication (5,7,8) true .beyond,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (0,4,9) false .cluster,
    .via ⟨9,(0,1,8),1,3,false⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,false⟩,
    .via ⟨7,(0,1,2),3,8,false⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,9),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,5),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩]
  | 1 => [
    .implication (0,6,8) false .ray,
    .implication (5,7,8) true .beyond,
    .implication (0,7,9) true .ray,
    .implication (5,6,9) false .beyond,
    .implication (0,3,9) true .cluster,
    .mesh (0,1,8,9,6,5) true,
    .via ⟨9,(0,1,8),1,3,false⟩,
    .via ⟨5,(0,2,9),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,false⟩,
    .via ⟨7,(0,1,2),3,8,false⟩,
    .via ⟨7,(0,2,5),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,2,5),8,9,true⟩,
    .via ⟨5,(0,6,8),3,6,true⟩]
  | 2 => [
    .implication (0,6,8) false .ray,
    .implication (5,7,8) true .beyond,
    .via ⟨3,(2,8,9),0,9,false⟩,
    .via ⟨9,(0,1,8),1,3,false⟩,
    .via ⟨3,(2,8,9),6,7,true⟩,
    .via ⟨6,(0,1,2),3,8,false⟩,
    .via ⟨7,(0,1,2),3,8,false⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩]
  | 3 => [
    .implication (0,6,8) false .ray,
    .implication (5,7,8) true .beyond,
    .via ⟨3,(2,8,9),0,9,false⟩,
    .via ⟨9,(0,1,8),1,3,false⟩,
    .via ⟨3,(2,8,9),6,7,true⟩,
    .via ⟨6,(0,1,2),3,8,false⟩,
    .via ⟨7,(0,1,2),3,8,false⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨5,(0,2,4),8,9,true⟩,
    .via ⟨7,(0,2,4),8,9,true⟩,
    .via ⟨3,(2,8,9),5,9,false⟩,
    .via ⟨3,(2,8,9),7,9,false⟩]
  | 4 => [
    .implication (0,6,8) false .ray,
    .implication (5,7,8) true .beyond,
    .via ⟨9,(0,2,8),0,3,false⟩,
    .via ⟨9,(0,2,3),0,4,false⟩,
    .via ⟨5,(0,1,8),0,9,true⟩,
    .via ⟨6,(0,1,3),0,9,true⟩,
    .via ⟨9,(0,2,3),1,3,false⟩,
    .via ⟨5,(0,1,9),3,9,false⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,false⟩,
    .via ⟨6,(0,1,3),3,9,false⟩,
    .via ⟨7,(0,1,2),3,8,false⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,9),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,5),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,2,5),5,9,false⟩,
    .via ⟨5,(0,1,8),8,9,false⟩,
    .via ⟨6,(0,1,3),8,9,false⟩]
  | 5 => [
    .implication (0,6,8) false .ray,
    .implication (5,7,8) true .beyond,
    .via ⟨9,(0,2,8),0,3,false⟩,
    .via ⟨9,(0,2,3),0,4,false⟩,
    .via ⟨5,(0,1,8),0,9,true⟩,
    .via ⟨6,(0,1,3),0,9,true⟩,
    .via ⟨9,(0,2,3),1,3,false⟩,
    .via ⟨5,(0,1,8),3,9,false⟩,
    .via ⟨3,(2,8,9),6,7,true⟩,
    .via ⟨6,(0,1,2),3,8,false⟩,
    .via ⟨6,(0,1,3),3,9,false⟩,
    .via ⟨7,(0,1,2),3,8,false⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,9),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,5),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,2,5),5,9,false⟩,
    .via ⟨5,(0,1,8),8,9,false⟩,
    .via ⟨6,(0,1,5),8,9,false⟩,
    .via ⟨3,(2,8,9),0,5,false⟩,
    .via ⟨3,(2,8,9),5,7,true⟩]
  | 6 => [
    .implication (0,6,8) false .ray,
    .implication (5,7,8) true .beyond,
    .via ⟨9,(0,2,8),0,3,false⟩,
    .via ⟨9,(0,2,3),0,4,false⟩,
    .via ⟨5,(0,1,8),0,9,true⟩,
    .via ⟨6,(0,1,3),0,9,true⟩,
    .via ⟨9,(0,2,3),1,3,false⟩,
    .via ⟨5,(0,1,8),3,9,false⟩,
    .via ⟨3,(2,8,9),6,7,true⟩,
    .via ⟨6,(0,1,2),3,8,false⟩,
    .via ⟨6,(0,1,3),3,9,false⟩,
    .via ⟨7,(0,1,2),3,8,false⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,8),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,5),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,2,5),5,9,false⟩,
    .via ⟨5,(0,1,8),8,9,false⟩,
    .via ⟨6,(0,1,5),8,9,false⟩,
    .via ⟨3,(2,8,9),0,5,false⟩,
    .via ⟨3,(2,8,9),5,7,true⟩]
  | 7 => [
    .implication (0,6,8) false .ray,
    .implication (5,7,8) true .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .via ⟨5,(0,1,8),0,9,true⟩,
    .via ⟨6,(0,1,5),0,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,false⟩,
    .via ⟨7,(0,1,2),3,8,false⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨5,(1,7,8),7,9,true⟩,
    .implication (0,4,9) false .cluster,
    .via ⟨5,(0,1,9),4,9,false⟩,
    .via ⟨6,(0,1,5),4,9,false⟩]
  | 8 => [
    .implication (0,6,8) false .ray,
    .implication (5,7,8) true .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .via ⟨5,(0,1,8),0,9,true⟩,
    .via ⟨6,(0,1,5),0,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,false⟩,
    .via ⟨7,(0,1,2),3,8,false⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨5,(1,7,8),7,9,true⟩,
    .implication (0,4,9) false .cluster,
    .via ⟨5,(0,1,8),4,9,false⟩,
    .via ⟨6,(0,1,5),4,9,false⟩]
  | 9 => [
    .implication (0,6,8) false .ray,
    .implication (5,7,8) true .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .via ⟨9,(3,4,8),0,4,false⟩,
    .via ⟨5,(0,1,8),0,9,true⟩,
    .via ⟨6,(0,1,5),0,9,true⟩,
    .via ⟨9,(3,4,8),2,4,false⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,false⟩,
    .via ⟨7,(0,1,2),3,8,false⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,2),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨5,(1,7,8),7,9,true⟩]
  | 10 => [
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .via ⟨5,(0,1,9),0,8,true⟩,
    .via ⟨6,(0,1,5),0,8,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,9,false⟩,
    .via ⟨7,(0,1,2),3,9,false⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,2,5),5,8,false⟩]
  | 11 => [
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .via ⟨8,(3,4,9),0,4,false⟩,
    .via ⟨5,(0,1,9),0,8,true⟩,
    .via ⟨6,(0,1,5),0,8,true⟩,
    .via ⟨8,(3,4,9),2,4,false⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,9,false⟩,
    .via ⟨7,(0,1,2),3,9,false⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,2,5),5,8,false⟩,
    .via ⟨8,(3,4,9),5,9,true⟩,
    .via ⟨8,(3,4,9),6,9,true⟩,
    .via ⟨8,(3,4,9),7,9,true⟩]
  | 12 => [
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .via ⟨5,(0,1,9),0,8,true⟩,
    .via ⟨6,(0,1,5),0,8,true⟩,
    .via ⟨2,(3,8,9),4,8,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,9,false⟩,
    .via ⟨7,(0,1,2),3,9,false⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,2,5),5,8,false⟩,
    .via ⟨5,(0,2,4),8,9,true⟩,
    .via ⟨8,(1,4,9),6,9,true⟩,
    .via ⟨7,(0,2,4),8,9,true⟩]
  | 13 => [
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,9,false⟩,
    .via ⟨7,(0,1,2),3,9,false⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨5,(0,1,9),8,9,false⟩,
    .via ⟨6,(0,1,3),8,9,false⟩]
  | 14 => [
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .via ⟨8,(3,4,9),0,4,false⟩,
    .via ⟨8,(3,4,9),2,4,false⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,9,false⟩,
    .via ⟨7,(0,1,2),3,9,false⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨5,(0,1,9),8,9,false⟩,
    .via ⟨6,(0,1,5),8,9,false⟩,
    .via ⟨8,(3,4,9),7,9,true⟩]
  | 15 => [
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .via ⟨2,(3,8,9),4,8,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,9,false⟩,
    .via ⟨7,(0,1,2),3,9,false⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨5,(0,1,9),8,9,false⟩,
    .via ⟨6,(0,1,5),8,9,false⟩,
    .via ⟨8,(1,4,9),7,9,true⟩]
  | 16 => [
    .implication (0,6,8) false .ray,
    .implication (5,7,8) true .beyond,
    .implication (0,4,8) false .cluster,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .mesh (0,1,8,5,6,7) true,
    .via ⟨7,(0,1,8),0,9,true⟩,
    .via ⟨8,(3,4,9),2,4,false⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,9,false⟩,
    .via ⟨7,(0,1,2),3,9,false⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨5,(1,6,8),6,9,true⟩,
    .mesh (0,1,9,5,6,7) true]
  | 17 => [
    .implication (0,6,8) false .ray,
    .implication (5,7,8) true .beyond,
    .implication (0,4,8) false .cluster,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .mesh (0,1,9,5,6,7) true,
    .via ⟨8,(3,4,9),2,4,false⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,9,false⟩,
    .via ⟨7,(0,1,2),3,9,false⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩]
  | 18 => [
    .implication (0,6,8) false .ray,
    .implication (5,7,8) true .beyond,
    .implication (0,4,8) false .cluster,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .via ⟨7,(0,2,9),0,3,false⟩,
    .via ⟨8,(3,4,9),2,4,false⟩,
    .via ⟨6,(0,1,3),3,7,false⟩,
    .via ⟨6,(0,1,2),3,9,false⟩,
    .via ⟨7,(0,1,2),3,9,false⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩]
  | 19 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,3,8) true .cluster,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .via ⟨8,(3,4,9),0,4,false⟩,
    .via ⟨8,(3,4,9),2,4,false⟩,
    .via ⟨5,(0,2,8),3,8,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,9,false⟩,
    .via ⟨7,(0,2,5),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,false⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩]
  | 20 => [
    .implication (0,6,8) false .ray,
    .implication (5,7,8) true .beyond,
    .implication (0,4,8) false .cluster,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .mesh (0,1,8,5,6,7) true,
    .via ⟨7,(0,1,8),0,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,9,false⟩,
    .via ⟨7,(0,1,2),3,9,false⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,8),4,8,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,5),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,8),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨5,(1,6,8),6,9,true⟩]
  | 21 => [
    .implication (0,6,8) false .ray,
    .implication (5,7,8) true .beyond,
    .implication (0,4,8) false .cluster,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .mesh (0,1,9,5,6,7) true,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,9,false⟩,
    .via ⟨7,(0,1,2),3,9,false⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,8),4,8,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,5),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩]
  | 22 => [
    .implication (0,6,8) false .ray,
    .implication (5,7,8) true .beyond,
    .implication (0,4,8) false .cluster,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .via ⟨7,(0,2,9),0,3,false⟩,
    .via ⟨6,(0,1,3),3,7,false⟩,
    .via ⟨6,(0,1,2),3,9,false⟩,
    .via ⟨7,(0,1,2),3,9,false⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,8),4,8,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,5),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩]
  | 23 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,3,8) true .cluster,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .mesh (0,1,9,5,6,7) true,
    .via ⟨5,(0,2,8),3,8,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,9,false⟩,
    .via ⟨7,(0,2,5),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,false⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩]
  | 24 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,3,8) true .cluster,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .via ⟨7,(0,2,9),0,3,false⟩,
    .via ⟨5,(0,2,8),3,8,true⟩,
    .via ⟨6,(0,1,3),3,7,false⟩,
    .via ⟨6,(0,1,2),3,9,false⟩,
    .via ⟨7,(0,2,3),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,false⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩]
  | 25 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,3,8) true .cluster,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .mesh (0,2,8,5,7,6) false,
    .via ⟨5,(0,2,8),3,8,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,2,8),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,false⟩,
    .via ⟨7,(0,2,5),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,false⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩]
  | 26 => [
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .via ⟨3,(2,8,9),0,8,false⟩,
    .via ⟨3,(0,8,9),1,8,false⟩,
    .via ⟨3,(2,8,9),5,8,false⟩,
    .via ⟨3,(1,8,9),6,7,true⟩,
    .via ⟨3,(2,8,9),6,8,false⟩,
    .via ⟨3,(1,8,9),6,9,true⟩,
    .via ⟨3,(2,8,9),7,8,false⟩,
    .via ⟨3,(1,8,9),7,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩]
  | 27 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .via ⟨9,(0,1,8),0,3,true⟩,
    .via ⟨9,(0,1,8),0,4,true⟩,
    .via ⟨5,(0,2,4),0,9,false⟩,
    .via ⟨7,(0,2,4),0,9,false⟩,
    .via ⟨9,(0,1,4),2,4,true⟩,
    .via ⟨5,(0,2,8),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,2,5),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,2,4),4,9,true⟩,
    .via ⟨4,(1,8,9),6,7,true⟩,
    .via ⟨6,(0,1,2),4,8,true⟩,
    .via ⟨7,(0,1,2),4,8,true⟩,
    .via ⟨7,(0,2,4),4,9,true⟩,
    .via ⟨6,(0,1,5),5,9,true⟩,
    .via ⟨5,(0,2,8),8,9,true⟩,
    .via ⟨7,(0,2,5),8,9,true⟩]
  | 28 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .via ⟨9,(0,1,8),0,3,true⟩,
    .via ⟨9,(0,1,8),0,4,true⟩,
    .via ⟨5,(0,2,4),0,9,false⟩,
    .via ⟨7,(0,2,4),0,9,false⟩,
    .via ⟨9,(0,1,4),2,4,true⟩,
    .via ⟨5,(0,2,9),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,2,5),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,2,4),4,9,true⟩,
    .via ⟨4,(1,8,9),6,7,true⟩,
    .via ⟨6,(0,1,2),4,8,true⟩,
    .via ⟨7,(0,1,2),4,8,true⟩,
    .via ⟨7,(0,2,4),4,9,true⟩,
    .via ⟨6,(0,1,5),5,9,true⟩,
    .via ⟨5,(0,2,8),8,9,true⟩,
    .via ⟨7,(0,2,5),8,9,true⟩]
  | 29 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .via ⟨9,(0,1,8),0,3,true⟩,
    .via ⟨9,(0,1,8),0,4,true⟩,
    .via ⟨5,(0,2,4),0,9,false⟩,
    .via ⟨7,(0,2,4),0,9,false⟩,
    .via ⟨9,(0,1,4),2,4,true⟩,
    .via ⟨5,(0,2,9),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,2,5),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,2,4),4,9,true⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,true⟩,
    .via ⟨7,(0,1,2),4,8,true⟩,
    .via ⟨7,(0,2,4),4,9,true⟩,
    .via ⟨6,(0,1,5),5,9,true⟩,
    .via ⟨5,(0,2,4),8,9,true⟩,
    .via ⟨7,(0,2,4),8,9,true⟩]
  | 30 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .via ⟨4,(1,8,9),0,9,true⟩,
    .via ⟨9,(0,2,8),2,4,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨4,(1,8,9),6,7,true⟩,
    .via ⟨6,(0,1,2),4,8,true⟩,
    .via ⟨7,(0,1,2),4,8,true⟩,
    .via ⟨6,(0,1,3),8,9,false⟩,
    .via ⟨4,(1,8,9),6,9,true⟩]
  | 31 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .via ⟨4,(1,8,9),0,9,true⟩,
    .via ⟨9,(0,2,8),2,4,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨4,(1,8,9),6,7,true⟩,
    .via ⟨6,(0,1,2),4,8,true⟩,
    .via ⟨7,(0,1,2),4,8,true⟩]
  | 32 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (0,4,9) false .cluster,
    .mesh (0,2,8,9,7,5) false,
    .via ⟨9,(0,2,8),2,4,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,9),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,true⟩,
    .via ⟨6,(0,1,5),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,true⟩,
    .via ⟨6,(0,1,5),8,9,false⟩,
    .via ⟨5,(1,7,8),3,7,false⟩,
    .via ⟨5,(0,7,8),4,7,false⟩]
  | 33 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,7,9) true .ray,
    .implication (5,6,9) false .beyond,
    .implication (0,3,9) true .cluster,
    .via ⟨9,(0,2,8),2,4,true⟩,
    .via ⟨5,(0,2,9),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,2,5),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,true⟩,
    .via ⟨7,(0,1,2),4,8,true⟩]
  | 34 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .via ⟨4,(1,8,9),0,9,true⟩,
    .via ⟨4,(0,8,9),2,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨4,(1,8,9),5,9,true⟩,
    .via ⟨4,(1,8,9),6,7,true⟩,
    .via ⟨4,(2,8,9),6,8,false⟩,
    .via ⟨4,(1,8,9),6,9,true⟩,
    .via ⟨4,(2,8,9),7,8,false⟩,
    .via ⟨4,(1,8,9),7,9,true⟩]
  | 35 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (0,4,9) false .cluster,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .via ⟨6,(0,1,8),0,4,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨5,(0,2,4),4,6,true⟩,
    .via ⟨5,(0,1,9),4,9,false⟩,
    .via ⟨6,(0,1,4),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,true⟩,
    .via ⟨6,(0,1,4),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,true⟩]
  | 36 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (0,4,9) false .cluster,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .mesh (0,2,8,5,7,6) false,
    .mesh (0,1,9,5,6,7) true,
    .mesh (0,8,9,5,6,7) true,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,9),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,true⟩,
    .via ⟨6,(0,1,5),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,true⟩,
    .via ⟨7,(0,1,9),4,9,false⟩]
  | 37 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (0,4,9) false .cluster,
    .implication (0,3,9) false .cluster,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .mesh (0,2,8,5,7,6) false,
    .via ⟨7,(0,2,9),0,3,false⟩,
    .via ⟨5,(0,1,9),3,9,false⟩,
    .via ⟨6,(0,1,3),3,7,false⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,3),3,9,false⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,2),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,true⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,true⟩,
    .via ⟨7,(0,1,2),4,9,false⟩]
  | 38 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (0,4,9) false .cluster,
    .implication (0,3,9) false .cluster,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .mesh (0,2,8,5,7,6) false,
    .via ⟨7,(0,2,9),0,3,false⟩,
    .via ⟨5,(0,1,9),3,9,false⟩,
    .via ⟨6,(0,1,3),3,7,false⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,3),3,9,false⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,9),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,true⟩,
    .via ⟨6,(0,1,5),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,true⟩,
    .via ⟨5,(0,6,9),3,6,true⟩]
  | 39 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (0,4,9) false .cluster,
    .implication (0,3,9) false .cluster,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .mesh (0,2,8,5,7,6) false,
    .via ⟨7,(0,2,9),0,3,false⟩,
    .via ⟨5,(0,1,9),3,9,false⟩,
    .via ⟨6,(0,1,3),3,7,false⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,3),3,9,false⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,9),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,true⟩,
    .via ⟨6,(0,1,5),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,true⟩]
  | 40 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (0,4,9) false .cluster,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .mesh (0,2,8,5,7,6) false,
    .via ⟨9,(1,3,4),0,3,true⟩,
    .via ⟨5,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,9),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,true⟩,
    .via ⟨6,(0,1,5),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,true⟩,
    .via ⟨5,(0,1,9),0,3,true⟩,
    .via ⟨5,(1,7,9),3,7,false⟩]
  | 41 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,7,9) true .ray,
    .implication (5,6,9) false .beyond,
    .implication (0,3,9) true .cluster,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .via ⟨6,(0,1,8),0,4,true⟩,
    .via ⟨6,(0,1,8),0,9,true⟩,
    .via ⟨5,(0,2,9),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,2,5),3,9,true⟩,
    .via ⟨5,(0,2,4),4,6,true⟩,
    .via ⟨6,(0,1,4),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,true⟩,
    .via ⟨7,(0,1,2),4,8,true⟩]
  | 42 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,7,9) true .ray,
    .implication (5,6,9) false .beyond,
    .implication (0,3,9) true .cluster,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .mesh (0,2,8,5,7,6) false,
    .via ⟨9,(2,3,4),0,4,false⟩,
    .via ⟨5,(0,2,9),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,2,5),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,2),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,true⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,true⟩,
    .via ⟨7,(0,1,2),4,9,false⟩]
  | 43 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,7,9) true .ray,
    .implication (5,6,9) false .beyond,
    .implication (0,3,9) true .cluster,
    .implication (0,4,9) true .cluster,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .mesh (0,2,8,5,7,6) false,
    .via ⟨6,(0,1,9),0,4,true⟩,
    .via ⟨5,(0,2,9),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,2,5),3,9,true⟩,
    .via ⟨5,(0,2,4),4,6,true⟩,
    .via ⟨5,(0,2,4),4,9,true⟩,
    .via ⟨6,(0,1,4),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,true⟩,
    .via ⟨7,(0,1,2),4,8,true⟩,
    .via ⟨7,(0,2,4),4,9,true⟩]
  | 44 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,7,9) true .ray,
    .implication (5,6,9) false .beyond,
    .implication (0,3,9) true .cluster,
    .implication (0,4,9) true .cluster,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .mesh (0,2,8,5,7,6) false,
    .via ⟨6,(0,1,9),0,4,true⟩,
    .via ⟨5,(0,2,9),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,2,5),3,9,true⟩,
    .via ⟨5,(0,2,4),4,6,true⟩,
    .via ⟨5,(0,2,4),4,9,true⟩,
    .via ⟨6,(0,1,4),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,true⟩,
    .via ⟨7,(0,1,2),4,8,true⟩,
    .via ⟨7,(0,2,4),4,9,true⟩,
    .via ⟨5,(1,7,9),3,7,false⟩,
    .via ⟨5,(0,7,9),4,7,false⟩]
  | 45 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,7,9) true .ray,
    .implication (5,6,9) false .beyond,
    .implication (0,3,9) true .cluster,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .mesh (0,2,8,5,7,6) false,
    .via ⟨5,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,true⟩,
    .via ⟨7,(0,1,2),4,8,true⟩]
  | 46 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,7,9) true .ray,
    .implication (5,6,9) false .beyond,
    .implication (0,3,9) true .cluster,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .mesh (0,2,8,5,7,6) false,
    .mesh (0,2,9,5,7,6) false,
    .via ⟨5,(0,2,9),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,2,9),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,2,5),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,true⟩,
    .via ⟨7,(0,1,2),4,8,true⟩]
  | 47 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (0,4,9) false .cluster,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .via ⟨9,(3,4,8),0,3,true⟩,
    .via ⟨9,(3,4,8),1,3,true⟩,
    .via ⟨5,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,9),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,true⟩,
    .via ⟨6,(0,1,5),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,true⟩,
    .via ⟨5,(0,1,9),0,3,true⟩,
    .via ⟨5,(1,7,9),3,7,false⟩]
  | 48 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,7,9) true .ray,
    .implication (5,6,9) false .beyond,
    .implication (0,3,9) true .cluster,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .via ⟨6,(0,1,8),0,4,true⟩,
    .via ⟨6,(0,1,8),0,9,true⟩,
    .via ⟨9,(3,4,8),1,3,true⟩,
    .via ⟨5,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨5,(0,2,4),4,6,true⟩,
    .via ⟨6,(0,1,4),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,true⟩,
    .via ⟨7,(0,1,2),4,8,true⟩]
  | 49 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,7,9) true .ray,
    .implication (5,6,9) false .beyond,
    .implication (0,3,9) true .cluster,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .mesh (0,2,8,5,7,6) false,
    .via ⟨9,(2,3,4),0,4,false⟩,
    .via ⟨9,(3,4,8),1,3,true⟩,
    .via ⟨5,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,2),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,true⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,true⟩,
    .via ⟨7,(0,1,2),4,9,false⟩]
  | 50 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,7,9) true .ray,
    .implication (5,6,9) false .beyond,
    .implication (0,3,9) true .cluster,
    .implication (0,4,9) true .cluster,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .mesh (0,2,8,5,7,6) false,
    .via ⟨6,(0,1,9),0,4,true⟩,
    .via ⟨9,(3,4,8),1,3,true⟩,
    .via ⟨5,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨5,(0,2,4),4,6,true⟩,
    .via ⟨5,(0,2,4),4,9,true⟩,
    .via ⟨6,(0,1,4),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,true⟩,
    .via ⟨7,(0,1,2),4,8,true⟩,
    .via ⟨7,(0,2,4),4,9,true⟩]
  | 51 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,7,9) true .ray,
    .implication (5,6,9) false .beyond,
    .implication (0,3,9) true .cluster,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .mesh (0,2,8,5,7,6) false,
    .mesh (0,2,9,5,7,6) false,
    .via ⟨9,(3,4,8),1,3,true⟩,
    .via ⟨5,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,true⟩,
    .via ⟨7,(0,1,2),4,8,true⟩]
  | 52 => [
    .implication (0,7,9) true .ray,
    .implication (5,6,9) false .beyond,
    .via ⟨1,(4,8,9),3,8,false⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,9,true⟩,
    .via ⟨7,(0,1,2),4,9,true⟩,
    .via ⟨5,(0,2,9),8,9,true⟩,
    .via ⟨8,(2,3,9),6,9,false⟩,
    .via ⟨7,(0,2,5),8,9,true⟩]
  | 53 => [
    .implication (0,7,9) true .ray,
    .implication (5,6,9) false .beyond,
    .via ⟨8,(3,4,9),0,3,true⟩,
    .via ⟨8,(3,4,9),1,3,true⟩,
    .via ⟨5,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,9,true⟩,
    .via ⟨7,(0,1,2),4,9,true⟩,
    .via ⟨5,(0,2,9),8,9,true⟩,
    .via ⟨8,(3,4,9),6,9,false⟩,
    .via ⟨7,(0,2,5),8,9,true⟩]
  | 54 => [
    .implication (0,7,9) true .ray,
    .implication (5,6,9) false .beyond,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,9,true⟩,
    .via ⟨7,(0,1,2),4,9,true⟩,
    .via ⟨5,(0,2,4),8,9,true⟩,
    .via ⟨7,(0,2,4),8,9,true⟩]
  | 55 => [
    .implication (0,7,9) true .ray,
    .implication (5,6,9) false .beyond,
    .via ⟨5,(0,2,9),0,8,false⟩,
    .via ⟨7,(0,2,5),0,8,false⟩,
    .via ⟨1,(4,8,9),3,8,false⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,9,true⟩,
    .via ⟨7,(0,1,2),4,9,true⟩,
    .via ⟨6,(0,1,5),5,8,true⟩,
    .via ⟨8,(2,3,9),5,9,false⟩,
    .via ⟨6,(0,1,3),8,9,false⟩,
    .via ⟨8,(2,3,9),7,9,false⟩]
  | 56 => [
    .implication (0,7,9) true .ray,
    .implication (5,6,9) false .beyond,
    .via ⟨8,(3,4,9),0,3,true⟩,
    .via ⟨5,(0,2,9),0,8,false⟩,
    .via ⟨7,(0,2,5),0,8,false⟩,
    .via ⟨8,(3,4,9),1,3,true⟩,
    .via ⟨5,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,9,true⟩,
    .via ⟨7,(0,1,2),4,9,true⟩,
    .via ⟨6,(0,1,5),5,8,true⟩,
    .via ⟨8,(3,4,9),5,9,false⟩,
    .via ⟨8,(3,4,9),6,9,false⟩,
    .via ⟨8,(3,4,9),7,9,false⟩]
  | 57 => [
    .implication (0,7,9) true .ray,
    .implication (5,6,9) false .beyond,
    .via ⟨5,(0,2,9),0,8,false⟩,
    .via ⟨7,(0,2,5),0,8,false⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,9,true⟩,
    .via ⟨7,(0,1,2),4,9,true⟩,
    .via ⟨6,(0,1,5),5,8,true⟩]
  | 58 => [
    .implication (0,7,9) true .ray,
    .implication (5,6,9) false .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .via ⟨8,(3,4,9),0,3,true⟩,
    .via ⟨5,(0,2,9),0,8,false⟩,
    .via ⟨7,(0,2,5),0,8,false⟩,
    .via ⟨8,(3,4,9),1,3,true⟩,
    .via ⟨5,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,9,true⟩,
    .via ⟨7,(0,1,2),4,9,true⟩,
    .via ⟨5,(2,6,9),6,8,false⟩]
  | 59 => [
    .implication (0,7,9) true .ray,
    .implication (5,6,9) false .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .via ⟨5,(0,2,9),0,8,false⟩,
    .via ⟨7,(0,2,5),0,8,false⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,9,true⟩,
    .via ⟨7,(0,1,2),4,9,true⟩,
    .via ⟨5,(2,6,9),6,8,false⟩,
    .implication (0,3,8) true .cluster,
    .via ⟨5,(0,2,8),3,8,true⟩,
    .via ⟨7,(0,2,5),3,8,true⟩]
  | 60 => [
    .implication (0,7,9) true .ray,
    .implication (5,6,9) false .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .via ⟨5,(0,2,9),0,8,false⟩,
    .via ⟨7,(0,2,5),0,8,false⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,9,true⟩,
    .via ⟨7,(0,1,2),4,9,true⟩,
    .via ⟨5,(2,6,9),6,8,false⟩,
    .implication (0,3,8) true .cluster,
    .via ⟨5,(0,2,8),3,8,true⟩,
    .via ⟨7,(0,2,5),3,8,true⟩]
  | _ => []

def geometricClosure : ℕ → Option Closure
  | 0 => some (.geometric (.clustered (0,1,8) 9 (0,1,9) (5,6)))
  | 10 => some (.geometric (.clustered (0,1,8) 9 (0,1,9) (5,6)))
  | 11 => some (.geometric (.clustered (0,1,8) 9 (0,1,9) (5,6)))
  | 12 => some (.geometric (.clustered (0,1,8) 9 (0,1,9) (5,6)))
  | 20 => some (.geometric (.clustered (0,4,9) 8 (0,4,8) (5,7)))
  | 33 => some (.geometric (.clustered (0,2,8) 9 (0,2,9) (5,7)))
  | 40 => some (.geometric (.clustered (0,3,8) 9 (0,8,9) (5,6)))
  | 55 => some (.geometric (.clustered (0,2,8) 9 (0,2,9) (5,7)))
  | 56 => some (.geometric (.clustered (0,2,8) 9 (0,2,9) (5,7)))
  | 57 => some (.geometric (.clustered (0,2,8) 9 (0,2,9) (5,7)))
  | _ => none

def polynomialFactors : ℕ → Option (List SideFactor)
  | 1 => some factorsRUR0p
  | 2 => some factorsRUR1
  | 3 => some factorsRUR2
  | 4 => some factorsRUR3
  | 5 => some factorsRUR4
  | 6 => some factorsRUR5
  | 7 => some factorsRUR6
  | 8 => some factorsRUR7
  | 9 => some factorsRUR8
  | 13 => some factorsURR3
  | 14 => some factorsURR4
  | 15 => some factorsURR5
  | 16 => some factorsURR6mm
  | 17 => some factorsURR6mpm
  | 18 => some factorsURR6mpp
  | 19 => some factorsURR6p
  | 21 => some factorsURR7mpm
  | 22 => some factorsURR7mpp
  | 23 => some factorsURR7pmm
  | 24 => some factorsURR7pmp
  | 25 => some factorsURR7pp
  | 26 => some factorsURR8
  | 27 => some factorsLUR0
  | 28 => some factorsLUR1
  | 29 => some factorsLUR2
  | 30 => some factorsLUR3
  | 31 => some factorsLUR4
  | 32 => some factorsLUR5m
  | 34 => some factorsLUR6
  | 35 => some factorsLUR7mm
  | 36 => some factorsLUR7mpm
  | 37 => some factorsLUR7mppmm
  | 38 => some factorsLUR7mppmpm
  | 39 => some factorsLUR7mppmpp
  | 41 => some factorsLUR7pm
  | 42 => some factorsLUR7ppmmm
  | 43 => some factorsLUR7ppmmpm
  | 44 => some factorsLUR7ppmmpp
  | 45 => some factorsLUR7ppmp
  | 46 => some factorsLUR7ppp
  | 47 => some factorsLUR8m
  | 48 => some factorsLUR8pm
  | 49 => some factorsLUR8ppmm
  | 50 => some factorsLUR8ppmp
  | 51 => some factorsLUR8ppp
  | 52 => some factorsULR0
  | 53 => some factorsULR1
  | 54 => some factorsULR2
  | 58 => some factorsULR6
  | 59 => some factorsULR7
  | 60 => some factorsULR8
  | _ => none

def locations : ℕ → Location × Location
  | 0 => (.right,.central)
  | 1 => (.right,.central)
  | 2 => (.right,.central)
  | 3 => (.right,.central)
  | 4 => (.right,.central)
  | 5 => (.right,.central)
  | 6 => (.right,.central)
  | 7 => (.right,.central)
  | 8 => (.right,.central)
  | 9 => (.right,.central)
  | 10 => (.central,.right)
  | 11 => (.central,.right)
  | 12 => (.central,.right)
  | 13 => (.central,.right)
  | 14 => (.central,.right)
  | 15 => (.central,.right)
  | 16 => (.central,.right)
  | 17 => (.central,.right)
  | 18 => (.central,.right)
  | 19 => (.central,.right)
  | 20 => (.central,.right)
  | 21 => (.central,.right)
  | 22 => (.central,.right)
  | 23 => (.central,.right)
  | 24 => (.central,.right)
  | 25 => (.central,.right)
  | 26 => (.central,.right)
  | 27 => (.left,.central)
  | 28 => (.left,.central)
  | 29 => (.left,.central)
  | 30 => (.left,.central)
  | 31 => (.left,.central)
  | 32 => (.left,.central)
  | 33 => (.left,.central)
  | 34 => (.left,.central)
  | 35 => (.left,.central)
  | 36 => (.left,.central)
  | 37 => (.left,.central)
  | 38 => (.left,.central)
  | 39 => (.left,.central)
  | 40 => (.left,.central)
  | 41 => (.left,.central)
  | 42 => (.left,.central)
  | 43 => (.left,.central)
  | 44 => (.left,.central)
  | 45 => (.left,.central)
  | 46 => (.left,.central)
  | 47 => (.left,.central)
  | 48 => (.left,.central)
  | 49 => (.left,.central)
  | 50 => (.left,.central)
  | 51 => (.left,.central)
  | 52 => (.central,.left)
  | 53 => (.central,.left)
  | 54 => (.central,.left)
  | 55 => (.central,.left)
  | 56 => (.central,.left)
  | 57 => (.central,.left)
  | 58 => (.central,.left)
  | 59 => (.central,.left)
  | 60 => (.central,.left)
  | _ => (.central,.central)

theorem polynomial_false {z : ℕ → ℝ} (hz : Box z) {leaf : ℕ} {fs : List SideFactor}
    (hfs : polynomialFactors leaf = some fs)
    (hf : ∀ f ∈ fs, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  match leaf with
  | 1 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowRUR0p_false hz hf
  | 2 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowRUR1_false hz hf
  | 3 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowRUR2_false hz hf
  | 4 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowRUR3_false hz hf
  | 5 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowRUR4_false hz hf
  | 6 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowRUR5_false hz hf
  | 7 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowRUR6_false hz hf
  | 8 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowRUR7_false hz hf
  | 9 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowRUR8_false hz hf
  | 13 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowURR3_false hz hf
  | 14 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowURR4_false hz hf
  | 15 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowURR5_false hz hf
  | 16 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowURR6mm_false hz hf
  | 17 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowURR6mpm_false hz hf
  | 18 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowURR6mpp_false hz hf
  | 19 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowURR6p_false hz hf
  | 21 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowURR7mpm_false hz hf
  | 22 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowURR7mpp_false hz hf
  | 23 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowURR7pmm_false hz hf
  | 24 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowURR7pmp_false hz hf
  | 25 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowURR7pp_false hz hf
  | 26 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowURR8_false hz hf
  | 27 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowLUR0_false hz hf
  | 28 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowLUR1_false hz hf
  | 29 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowLUR2_false hz hf
  | 30 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowLUR3_false hz hf
  | 31 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowLUR4_false hz hf
  | 32 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowLUR5m_false hz hf
  | 34 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowLUR6_false hz hf
  | 35 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowLUR7mm_false hz hf
  | 36 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowLUR7mpm_false hz hf
  | 37 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowLUR7mppmm_false hz hf
  | 38 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowLUR7mppmpm_false hz hf
  | 39 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowLUR7mppmpp_false hz hf
  | 41 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowLUR7pm_false hz hf
  | 42 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowLUR7ppmmm_false hz hf
  | 43 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowLUR7ppmmpm_false hz hf
  | 44 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowLUR7ppmmpp_false hz hf
  | 45 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowLUR7ppmp_false hz hf
  | 46 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowLUR7ppp_false hz hf
  | 47 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowLUR8m_false hz hf
  | 48 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowLUR8pm_false hz hf
  | 49 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowLUR8ppmm_false hz hf
  | 50 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowLUR8ppmp_false hz hf
  | 51 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowLUR8ppp_false hz hf
  | 52 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowULR0_false hz hf
  | 53 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowULR1_false hz hf
  | 54 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowULR2_false hz hf
  | 58 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowULR6_false hz hf
  | 59 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowULR7_false hz hf
  | 60 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowULR8_false hz hf
  | 0 | 10 | 11 | 12 | 20 | 33 | 40 | 55 | 56 | 57 | _ + 61 => simp [polynomialFactors] at hfs

end Heilbronn.Ten.OneCorner.ThreeLowerSideCentral
