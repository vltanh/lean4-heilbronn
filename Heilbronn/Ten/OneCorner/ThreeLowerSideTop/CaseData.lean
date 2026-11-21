module

public import Heilbronn.Ten.OneCorner.ThreeLowerSideTop.Tables
public import Heilbronn.Ten.OneCorner.ThreeLowerSide.LineRoots
public import Heilbronn.Ten.OneCorner.Pentagon.CaseTypes
public import Heilbronn.Ten.OneCorner.ThreeLowerSide.Replay

/-! The roots and terminal sign deductions from C1_THREE_LOWER_SIDE_TOP.md. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.ThreeLowerSideTop

open Pentagon ThreeLowerSide Cover SignTrace

def rootTrees : Fin 40 → Cover.Tree Split := ![
  .closed 0,
  .closed 1,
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
  .closed 16,
  .closed 17,
  .closed 18,
  .closed 19,
  .closed 20,
  .closed 21,
  .closed 22,
  .closed 23,
  .closed 24,
  .closed 25,
  .closed 26,
  .closed 27,
  .closed 28,
  .closed 29,
  .closed 30,
  .closed 31,
  .closed 32,
  .closed 33,
  .closed 34,
  .closed 35,
  .closed 36,
  .closed 37,
  .closed 38,
  .closed 39]

def pathFacts : ℕ → Option (List SFact)
  | 0 => some (mixedRoot 0 ++ []) -- RT.R0
  | 1 => some (mixedRoot 1 ++ []) -- RT.R1
  | 2 => some (mixedRoot 2 ++ []) -- RT.R2
  | 3 => some (mixedRoot 3 ++ []) -- RT.R3
  | 4 => some (mixedRoot 4 ++ []) -- RT.R4
  | 5 => some (mixedRoot 5 ++ []) -- RT.R5
  | 6 => some (mixedRoot 6 ++ []) -- RT.R6
  | 7 => some (mixedRoot 7 ++ []) -- RT.R7
  | 8 => some (mixedRoot 8 ++ []) -- RT.R8
  | 9 => some (mixedRoot 9 ++ []) -- RT.R9
  | 10 => some (mixedRoot 0 ++ []) -- TR.R0
  | 11 => some (mixedRoot 1 ++ []) -- TR.R1
  | 12 => some (mixedRoot 2 ++ []) -- TR.R2
  | 13 => some (mixedRoot 3 ++ []) -- TR.R3
  | 14 => some (mixedRoot 4 ++ []) -- TR.R4
  | 15 => some (mixedRoot 5 ++ []) -- TR.R5
  | 16 => some (mixedRoot 6 ++ []) -- TR.R6
  | 17 => some (mixedRoot 7 ++ []) -- TR.R7
  | 18 => some (mixedRoot 8 ++ []) -- TR.R8
  | 19 => some (mixedRoot 9 ++ []) -- TR.R9
  | 20 => some (mixedRoot 0 ++ []) -- LT.R0
  | 21 => some (mixedRoot 1 ++ []) -- LT.R1
  | 22 => some (mixedRoot 2 ++ []) -- LT.R2
  | 23 => some (mixedRoot 3 ++ []) -- LT.R3
  | 24 => some (mixedRoot 4 ++ []) -- LT.R4
  | 25 => some (mixedRoot 5 ++ []) -- LT.R5
  | 26 => some (mixedRoot 6 ++ []) -- LT.R6
  | 27 => some (mixedRoot 7 ++ []) -- LT.R7
  | 28 => some (mixedRoot 8 ++ []) -- LT.R8
  | 29 => some (mixedRoot 9 ++ []) -- LT.R9
  | 30 => some (mixedRoot 0 ++ []) -- TL.R0
  | 31 => some (mixedRoot 1 ++ []) -- TL.R1
  | 32 => some (mixedRoot 2 ++ []) -- TL.R2
  | 33 => some (mixedRoot 3 ++ []) -- TL.R3
  | 34 => some (mixedRoot 4 ++ []) -- TL.R4
  | 35 => some (mixedRoot 5 ++ []) -- TL.R5
  | 36 => some (mixedRoot 6 ++ []) -- TL.R6
  | 37 => some (mixedRoot 7 ++ []) -- TL.R7
  | 38 => some (mixedRoot 8 ++ []) -- TL.R8
  | 39 => some (mixedRoot 9 ++ []) -- TL.R9
  | _ => none

def trace : ℕ → List Derivation
  | 1 => [
    .implication (0,6,8) false .ray,
    .implication (5,7,8) true .beyond,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,false⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,false⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨4,(3,8,9),6,7,true⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩]
  | 2 => [
    .implication (0,6,8) false .ray,
    .implication (5,7,8) true .beyond,
    .via ⟨3,(2,8,9),6,7,true⟩,
    .via ⟨6,(0,1,2),3,8,false⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,false⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩]
  | 3 => [
    .implication (0,6,8) false .ray,
    .implication (5,7,8) true .beyond,
    .via ⟨3,(2,8,9),6,7,true⟩,
    .via ⟨6,(0,1,2),3,8,false⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,false⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨5,(0,2,4),8,9,true⟩,
    .via ⟨8,(1,4,9),6,9,true⟩,
    .via ⟨7,(0,2,4),8,9,true⟩,
    .via ⟨9,(2,6,8),0,6,false⟩]
  | 10 => [
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .via ⟨3,(1,8,9),6,7,true⟩,
    .via ⟨3,(2,8,9),6,8,false⟩,
    .via ⟨3,(1,8,9),6,9,true⟩,
    .via ⟨3,(2,8,9),7,8,false⟩,
    .via ⟨3,(1,8,9),7,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩]
  | 14 => [
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .via ⟨3,(1,8,9),6,7,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,false⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,false⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨5,(0,1,9),8,9,false⟩,
    .via ⟨6,(0,1,3),8,9,false⟩]
  | 15 => [
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,false⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,false⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨5,(0,1,9),8,9,false⟩,
    .via ⟨6,(0,1,5),8,9,false⟩]
  | 16 => [
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,false⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,false⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨4,(3,8,9),6,7,true⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨5,(0,1,9),8,9,false⟩,
    .via ⟨6,(0,1,5),8,9,false⟩,
    .via ⟨8,(1,4,9),7,9,true⟩]
  | 17 => [
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,false⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,false⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩]
  | 18 => [
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,false⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,false⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨4,(3,8,9),6,7,true⟩,
    .via ⟨4,(3,8,9),6,8,false⟩,
    .via ⟨4,(3,6,8),6,9,true⟩,
    .via ⟨4,(3,8,9),7,8,false⟩,
    .via ⟨4,(3,6,8),7,9,true⟩,
    .via ⟨5,(2,4,6),6,8,false⟩,
    .via ⟨8,(1,4,6),0,5,true⟩,
    .via ⟨7,(0,2,5),0,8,false⟩]
  | 19 => [
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .via ⟨3,(1,8,9),6,7,true⟩,
    .via ⟨3,(2,8,9),6,8,false⟩,
    .via ⟨3,(1,8,9),6,9,true⟩,
    .via ⟨3,(2,8,9),7,8,false⟩,
    .via ⟨3,(1,8,9),7,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩]
  | 20 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨4,(1,8,9),6,7,true⟩,
    .via ⟨4,(2,8,9),6,8,false⟩,
    .via ⟨4,(1,8,9),6,9,true⟩,
    .via ⟨4,(2,8,9),7,8,false⟩,
    .via ⟨4,(1,8,9),7,9,true⟩]
  | 24 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨4,(1,8,9),6,7,true⟩,
    .via ⟨6,(0,1,2),4,8,true⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,true⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨8,(2,3,9),5,9,false⟩,
    .via ⟨6,(0,1,3),8,9,false⟩,
    .via ⟨8,(2,3,9),7,9,false⟩,
    .via ⟨9,(1,5,8),0,5,true⟩,
    .via ⟨7,(0,2,5),0,9,false⟩,
    .via ⟨6,(0,1,5),5,9,true⟩]
  | 25 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨4,(1,8,9),6,7,true⟩,
    .via ⟨6,(0,1,2),4,8,true⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,true⟩,
    .via ⟨7,(0,1,2),4,9,false⟩]
  | 26 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,true⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,true⟩,
    .via ⟨7,(0,1,2),4,9,false⟩]
  | 27 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨4,(1,8,9),6,7,true⟩,
    .via ⟨4,(2,8,9),6,8,false⟩,
    .via ⟨4,(1,8,9),6,9,true⟩,
    .via ⟨4,(2,8,9),7,8,false⟩,
    .via ⟨4,(1,8,9),7,9,true⟩]
  | 28 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,true⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,true⟩,
    .via ⟨7,(0,1,2),4,9,false⟩]
  | 29 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,true⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,true⟩,
    .via ⟨7,(0,1,2),4,9,false⟩]
  | 31 => [
    .implication (0,7,9) true .ray,
    .implication (5,6,9) false .beyond,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,true⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,true⟩,
    .via ⟨5,(0,2,9),8,9,true⟩,
    .via ⟨8,(2,3,9),6,9,false⟩,
    .via ⟨7,(0,2,5),8,9,true⟩]
  | 32 => [
    .implication (0,7,9) true .ray,
    .implication (5,6,9) false .beyond,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,true⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,true⟩,
    .via ⟨5,(0,2,9),8,9,true⟩,
    .via ⟨7,(0,2,5),8,9,true⟩]
  | 33 => [
    .implication (0,7,9) true .ray,
    .implication (5,6,9) false .beyond,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨4,(2,8,9),6,7,true⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,true⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,true⟩,
    .via ⟨5,(0,2,4),8,9,true⟩,
    .via ⟨7,(0,2,4),8,9,true⟩]
  | _ => []

def geometricClosure : ℕ → Option Closure
  | 0 => some (.geometric (.four (3,8,9) (0,1,2,4)))
  | 4 => some (.rays (3,8,9) false)
  | 5 => some (.rays (3,8,9) false)
  | 6 => some (.rays (3,8,9) false)
  | 7 => some (.rays (3,8,9) false)
  | 8 => some (.rays (3,8,9) false)
  | 9 => some (.rays (3,8,9) false)
  | 11 => some (.rays (3,8,9) true)
  | 12 => some (.rays (3,8,9) true)
  | 13 => some (.rays (3,8,9) true)
  | 21 => some (.rays (4,8,9) true)
  | 22 => some (.rays (4,8,9) true)
  | 23 => some (.rays (4,8,9) true)
  | 24 => some (.geometric (.clustered (0,2,8) 9 (0,2,9) (5,7)))
  | 30 => some (.geometric (.four (4,8,9) (0,1,2,3)))
  | 34 => some (.rays (4,8,9) false)
  | 35 => some (.rays (4,8,9) false)
  | 36 => some (.rays (4,8,9) false)
  | 37 => some (.rays (4,8,9) false)
  | 38 => some (.rays (4,8,9) false)
  | 39 => some (.rays (4,8,9) false)
  | _ => none

def polynomialFactors : ℕ → Option (List SideFactor)
  | 1 => some factorsRTR1
  | 2 => some factorsRTR2
  | 3 => some factorsRTR3
  | 10 => some factorsTRR0
  | 14 => some factorsTRR4
  | 15 => some factorsTRR5
  | 16 => some factorsTRR6
  | 17 => some factorsTRR7
  | 18 => some factorsTRR8
  | 19 => some factorsTRR9
  | 20 => some factorsLTR0
  | 25 => some factorsLTR5
  | 26 => some factorsLTR6
  | 27 => some factorsLTR7
  | 28 => some factorsLTR8
  | 29 => some factorsLTR9
  | 31 => some factorsTLR1
  | 32 => some factorsTLR2
  | 33 => some factorsTLR3
  | _ => none

def locations : ℕ → Location × Location
  | 0 => (.right,.top)
  | 1 => (.right,.top)
  | 2 => (.right,.top)
  | 3 => (.right,.top)
  | 4 => (.right,.top)
  | 5 => (.right,.top)
  | 6 => (.right,.top)
  | 7 => (.right,.top)
  | 8 => (.right,.top)
  | 9 => (.right,.top)
  | 10 => (.top,.right)
  | 11 => (.top,.right)
  | 12 => (.top,.right)
  | 13 => (.top,.right)
  | 14 => (.top,.right)
  | 15 => (.top,.right)
  | 16 => (.top,.right)
  | 17 => (.top,.right)
  | 18 => (.top,.right)
  | 19 => (.top,.right)
  | 20 => (.left,.top)
  | 21 => (.left,.top)
  | 22 => (.left,.top)
  | 23 => (.left,.top)
  | 24 => (.left,.top)
  | 25 => (.left,.top)
  | 26 => (.left,.top)
  | 27 => (.left,.top)
  | 28 => (.left,.top)
  | 29 => (.left,.top)
  | 30 => (.top,.left)
  | 31 => (.top,.left)
  | 32 => (.top,.left)
  | 33 => (.top,.left)
  | 34 => (.top,.left)
  | 35 => (.top,.left)
  | 36 => (.top,.left)
  | 37 => (.top,.left)
  | 38 => (.top,.left)
  | 39 => (.top,.left)
  | _ => (.central,.central)

theorem polynomial_false {z : ℕ → ℝ} (hz : Box z) {leaf : ℕ} {fs : List SideFactor}
    (hfs : polynomialFactors leaf = some fs)
    (hf : ∀ f ∈ fs, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  match leaf with
  | 1 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowRTR1_false hz hf
  | 2 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowRTR2_false hz hf
  | 3 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowRTR3_false hz hf
  | 10 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowTRR0_false hz hf
  | 14 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowTRR4_false hz hf
  | 15 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowTRR5_false hz hf
  | 16 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowTRR6_false hz hf
  | 17 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowTRR7_false hz hf
  | 18 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowTRR8_false hz hf
  | 19 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowTRR9_false hz hf
  | 20 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowLTR0_false hz hf
  | 25 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowLTR5_false hz hf
  | 26 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowLTR6_false hz hf
  | 27 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowLTR7_false hz hf
  | 28 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowLTR8_false hz hf
  | 29 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowLTR9_false hz hf
  | 31 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowTLR1_false hz hf
  | 32 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowTLR2_false hz hf
  | 33 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowTLR3_false hz hf
  | 0 | 4 | 5 | 6 | 7 | 8 | 9 | 11 | 12 | 13 | 21 | 22 | 23 | 24 | 30 | 34 | 35 | 36 | 37 | 38 | 39 | _ + 40 => simp [polynomialFactors] at hfs

end Heilbronn.Ten.OneCorner.ThreeLowerSideTop
