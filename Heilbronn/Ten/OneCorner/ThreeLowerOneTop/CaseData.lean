module

public import Heilbronn.Ten.OneCorner.ThreeLowerOneTop.Tables
public import Heilbronn.Ten.OneCorner.ThreeLowerSide.LineRoots
public import Heilbronn.Ten.OneCorner.Pentagon.CaseTypes
public import Heilbronn.Ten.OneCorner.ThreeLowerSide.Replay

/-! The roots and terminal sign deductions from C1_THREE_LOWER_ONE_TOP.md. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.ThreeLowerOneTop

open Pentagon ThreeLowerSide Cover SignTrace

def rootTrees : Fin 18 → Cover.Tree Split := ![
  .closed 0,
  .node ⟨(0,5,8), by decide⟩ [.node ⟨(0,5,9), by decide⟩ [.closed 1, .node ⟨(0,7,8), by decide⟩ [.closed 2, .node ⟨(1,3,9), by decide⟩ [.closed 3, .node ⟨(2,4,9), by decide⟩ [.closed 4, .node ⟨(5,7,9), by decide⟩ [.closed 5, .closed 6]]]]], .node ⟨(0,6,8), by decide⟩ [.node ⟨(0,6,9), by decide⟩ [.node ⟨(1,3,9), by decide⟩ [.node ⟨(2,4,9), by decide⟩ [.node ⟨(5,7,8), by decide⟩ [.closed 7, .node ⟨(5,7,9), by decide⟩ [.closed 8, .closed 9]], .closed 10], .node ⟨(2,4,9), by decide⟩ [.closed 11, .node ⟨(5,7,8), by decide⟩ [.closed 12, .node ⟨(5,7,9), by decide⟩ [.closed 13, .closed 14]]]], .node ⟨(1,3,9), by decide⟩ [.closed 15, .closed 16]], .closed 17]],
  .closed 18,
  .closed 19,
  .node ⟨(0,5,8), by decide⟩ [.node ⟨(0,7,8), by decide⟩ [.closed 20, .closed 21], .node ⟨(0,5,9), by decide⟩ [.node ⟨(0,6,8), by decide⟩ [.node ⟨(1,3,9), by decide⟩ [.node ⟨(2,4,9), by decide⟩ [.node ⟨(5,6,9), by decide⟩ [.closed 22, .closed 23], .closed 24], .closed 25], .closed 26], .closed 27]],
  .closed 28,
  .node ⟨(0,5,8), by decide⟩ [.closed 29, .node ⟨(0,5,9), by decide⟩ [.node ⟨(0,6,8), by decide⟩ [.node ⟨(0,7,9), by decide⟩ [.closed 30, .node ⟨(1,3,9), by decide⟩ [.closed 31, .closed 32]], .closed 33], .closed 34]],
  .closed 35,
  .closed 36,
  .closed 37,
  .closed 38,
  .closed 39,
  .closed 40,
  .closed 41,
  .closed 42,
  .closed 43,
  .closed 44,
  .node ⟨(0,5,8), by decide⟩ [.closed 45, .node ⟨(0,5,9), by decide⟩ [.node ⟨(0,6,8), by decide⟩ [.node ⟨(0,7,9), by decide⟩ [.closed 46, .node ⟨(2,4,8), by decide⟩ [.closed 47, .closed 48]], .closed 49], .closed 50]]]

def pathFacts : ℕ → Option (List SFact)
  | 0 => some (rootSigns 0 ++ []) -- TU.R0
  | 1 => some (rootSigns 1 ++ [Bracket.fact (0,5,8) false, Bracket.fact (0,5,9) false]) -- TU.R1mm
  | 2 => some (rootSigns 1 ++ [Bracket.fact (0,5,8) false, Bracket.fact (0,5,9) true, Bracket.fact (0,7,8) false]) -- TU.R1mpm
  | 3 => some (rootSigns 1 ++ [Bracket.fact (0,5,8) false, Bracket.fact (0,5,9) true, Bracket.fact (0,7,8) true, Bracket.fact (1,3,9) false]) -- TU.R1mppm
  | 4 => some (rootSigns 1 ++ [Bracket.fact (0,5,8) false, Bracket.fact (0,5,9) true, Bracket.fact (0,7,8) true, Bracket.fact (1,3,9) true, Bracket.fact (2,4,9) false]) -- TU.R1mpppm
  | 5 => some (rootSigns 1 ++ [Bracket.fact (0,5,8) false, Bracket.fact (0,5,9) true, Bracket.fact (0,7,8) true, Bracket.fact (1,3,9) true, Bracket.fact (2,4,9) true, Bracket.fact (5,7,9) false]) -- TU.R1mppppm
  | 6 => some (rootSigns 1 ++ [Bracket.fact (0,5,8) false, Bracket.fact (0,5,9) true, Bracket.fact (0,7,8) true, Bracket.fact (1,3,9) true, Bracket.fact (2,4,9) true, Bracket.fact (5,7,9) true]) -- TU.R1mppppp
  | 7 => some (rootSigns 1 ++ [Bracket.fact (0,5,8) true, Bracket.fact (0,6,8) false, Bracket.fact (0,6,9) false, Bracket.fact (1,3,9) false, Bracket.fact (2,4,9) false, Bracket.fact (5,7,8) false]) -- TU.R1pmmmmm
  | 8 => some (rootSigns 1 ++ [Bracket.fact (0,5,8) true, Bracket.fact (0,6,8) false, Bracket.fact (0,6,9) false, Bracket.fact (1,3,9) false, Bracket.fact (2,4,9) false, Bracket.fact (5,7,8) true, Bracket.fact (5,7,9) false]) -- TU.R1pmmmmpm
  | 9 => some (rootSigns 1 ++ [Bracket.fact (0,5,8) true, Bracket.fact (0,6,8) false, Bracket.fact (0,6,9) false, Bracket.fact (1,3,9) false, Bracket.fact (2,4,9) false, Bracket.fact (5,7,8) true, Bracket.fact (5,7,9) true]) -- TU.R1pmmmmpp
  | 10 => some (rootSigns 1 ++ [Bracket.fact (0,5,8) true, Bracket.fact (0,6,8) false, Bracket.fact (0,6,9) false, Bracket.fact (1,3,9) false, Bracket.fact (2,4,9) true]) -- TU.R1pmmmp
  | 11 => some (rootSigns 1 ++ [Bracket.fact (0,5,8) true, Bracket.fact (0,6,8) false, Bracket.fact (0,6,9) false, Bracket.fact (1,3,9) true, Bracket.fact (2,4,9) false]) -- TU.R1pmmpm
  | 12 => some (rootSigns 1 ++ [Bracket.fact (0,5,8) true, Bracket.fact (0,6,8) false, Bracket.fact (0,6,9) false, Bracket.fact (1,3,9) true, Bracket.fact (2,4,9) true, Bracket.fact (5,7,8) false]) -- TU.R1pmmppm
  | 13 => some (rootSigns 1 ++ [Bracket.fact (0,5,8) true, Bracket.fact (0,6,8) false, Bracket.fact (0,6,9) false, Bracket.fact (1,3,9) true, Bracket.fact (2,4,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,7,9) false]) -- TU.R1pmmpppm
  | 14 => some (rootSigns 1 ++ [Bracket.fact (0,5,8) true, Bracket.fact (0,6,8) false, Bracket.fact (0,6,9) false, Bracket.fact (1,3,9) true, Bracket.fact (2,4,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,7,9) true]) -- TU.R1pmmpppp
  | 15 => some (rootSigns 1 ++ [Bracket.fact (0,5,8) true, Bracket.fact (0,6,8) false, Bracket.fact (0,6,9) true, Bracket.fact (1,3,9) false]) -- TU.R1pmpm
  | 16 => some (rootSigns 1 ++ [Bracket.fact (0,5,8) true, Bracket.fact (0,6,8) false, Bracket.fact (0,6,9) true, Bracket.fact (1,3,9) true]) -- TU.R1pmpp
  | 17 => some (rootSigns 1 ++ [Bracket.fact (0,5,8) true, Bracket.fact (0,6,8) true]) -- TU.R1pp
  | 18 => some (rootSigns 2 ++ []) -- TU.R2
  | 19 => some (rootSigns 3 ++ []) -- TU.R3
  | 20 => some (rootSigns 4 ++ [Bracket.fact (0,5,8) false, Bracket.fact (0,7,8) false]) -- TU.R4mm
  | 21 => some (rootSigns 4 ++ [Bracket.fact (0,5,8) false, Bracket.fact (0,7,8) true]) -- TU.R4mp
  | 22 => some (rootSigns 4 ++ [Bracket.fact (0,5,8) true, Bracket.fact (0,5,9) false, Bracket.fact (0,6,8) false, Bracket.fact (1,3,9) false, Bracket.fact (2,4,9) false, Bracket.fact (5,6,9) false]) -- TU.R4pmmmmm
  | 23 => some (rootSigns 4 ++ [Bracket.fact (0,5,8) true, Bracket.fact (0,5,9) false, Bracket.fact (0,6,8) false, Bracket.fact (1,3,9) false, Bracket.fact (2,4,9) false, Bracket.fact (5,6,9) true]) -- TU.R4pmmmmp
  | 24 => some (rootSigns 4 ++ [Bracket.fact (0,5,8) true, Bracket.fact (0,5,9) false, Bracket.fact (0,6,8) false, Bracket.fact (1,3,9) false, Bracket.fact (2,4,9) true]) -- TU.R4pmmmp
  | 25 => some (rootSigns 4 ++ [Bracket.fact (0,5,8) true, Bracket.fact (0,5,9) false, Bracket.fact (0,6,8) false, Bracket.fact (1,3,9) true]) -- TU.R4pmmp
  | 26 => some (rootSigns 4 ++ [Bracket.fact (0,5,8) true, Bracket.fact (0,5,9) false, Bracket.fact (0,6,8) true]) -- TU.R4pmp
  | 27 => some (rootSigns 4 ++ [Bracket.fact (0,5,8) true, Bracket.fact (0,5,9) true]) -- TU.R4pp
  | 28 => some (rootSigns 5 ++ []) -- TU.R5
  | 29 => some (rootSigns 6 ++ [Bracket.fact (0,5,8) false]) -- TU.R6m
  | 30 => some (rootSigns 6 ++ [Bracket.fact (0,5,8) true, Bracket.fact (0,5,9) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) false]) -- TU.R6pmmm
  | 31 => some (rootSigns 6 ++ [Bracket.fact (0,5,8) true, Bracket.fact (0,5,9) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (1,3,9) false]) -- TU.R6pmmpm
  | 32 => some (rootSigns 6 ++ [Bracket.fact (0,5,8) true, Bracket.fact (0,5,9) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (1,3,9) true]) -- TU.R6pmmpp
  | 33 => some (rootSigns 6 ++ [Bracket.fact (0,5,8) true, Bracket.fact (0,5,9) false, Bracket.fact (0,6,8) true]) -- TU.R6pmp
  | 34 => some (rootSigns 6 ++ [Bracket.fact (0,5,8) true, Bracket.fact (0,5,9) true]) -- TU.R6pp
  | 35 => some (rootSigns 7 ++ []) -- TU.R7
  | 36 => some (rootSigns 8 ++ []) -- TU.R8
  | 37 => some (rootSigns 0 ++ []) -- UT.R0
  | 38 => some (rootSigns 1 ++ []) -- UT.R1
  | 39 => some (rootSigns 2 ++ []) -- UT.R2
  | 40 => some (rootSigns 3 ++ []) -- UT.R3
  | 41 => some (rootSigns 4 ++ []) -- UT.R4
  | 42 => some (rootSigns 5 ++ []) -- UT.R5
  | 43 => some (rootSigns 6 ++ []) -- UT.R6
  | 44 => some (rootSigns 7 ++ []) -- UT.R7
  | 45 => some (rootSigns 8 ++ [Bracket.fact (0,5,8) false]) -- UT.R8m
  | 46 => some (rootSigns 8 ++ [Bracket.fact (0,5,8) true, Bracket.fact (0,5,9) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) false]) -- UT.R8pmmm
  | 47 => some (rootSigns 8 ++ [Bracket.fact (0,5,8) true, Bracket.fact (0,5,9) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,8) false]) -- UT.R8pmmpm
  | 48 => some (rootSigns 8 ++ [Bracket.fact (0,5,8) true, Bracket.fact (0,5,9) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,8) true]) -- UT.R8pmmpp
  | 49 => some (rootSigns 8 ++ [Bracket.fact (0,5,8) true, Bracket.fact (0,5,9) false, Bracket.fact (0,6,8) true]) -- UT.R8pmp
  | 50 => some (rootSigns 8 ++ [Bracket.fact (0,5,8) true, Bracket.fact (0,5,9) true]) -- UT.R8pp
  | _ => none

def trace : ℕ → List Derivation
  | 0 => [
    .via ⟨9,(0,1,8),0,3,true⟩,
    .via ⟨3,(4,8,9),1,9,true⟩,
    .via ⟨3,(1,8,9),6,7,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩]
  | 1 => [
    .implication (0,6,8) false .ray,
    .implication (5,7,8) true .beyond,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (0,4,9) false .cluster,
    .via ⟨5,(0,1,8),0,3,true⟩,
    .via ⟨9,(0,1,8),0,3,true⟩,
    .via ⟨7,(0,2,5),3,5,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,9),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,5),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩]
  | 2 => [
    .implication (0,6,8) false .ray,
    .implication (5,7,8) true .beyond,
    .implication (0,7,9) true .ray,
    .implication (5,6,9) false .beyond,
    .implication (0,3,9) true .cluster,
    .mesh (0,1,8,9,6,5) true]
  | 3 => [
    .implication (0,6,8) false .ray,
    .implication (5,7,8) true .beyond,
    .implication (0,7,9) true .ray,
    .implication (5,6,9) false .beyond,
    .implication (0,3,9) true .cluster,
    .mesh (0,1,8,9,6,5) true,
    .via ⟨5,(0,1,8),0,3,true⟩,
    .via ⟨7,(0,2,5),3,5,true⟩,
    .via ⟨5,(0,2,9),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨9,(1,6,8),3,6,false⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,2,5),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,2,5),8,9,true⟩]
  | 4 => [
    .implication (0,6,8) false .ray,
    .implication (5,7,8) true .beyond,
    .implication (0,7,9) true .ray,
    .implication (5,6,9) false .beyond,
    .implication (0,3,9) true .cluster,
    .mesh (0,1,8,9,6,5) true,
    .via ⟨5,(0,1,8),0,3,true⟩,
    .via ⟨9,(2,3,4),0,4,false⟩,
    .via ⟨7,(0,2,5),3,5,true⟩,
    .via ⟨5,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,2),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,2,5),8,9,true⟩]
  | 5 => [
    .implication (0,6,8) false .ray,
    .implication (5,7,8) true .beyond,
    .implication (0,7,9) true .ray,
    .implication (5,6,9) false .beyond,
    .implication (0,3,9) true .cluster,
    .implication (0,4,9) true .cluster,
    .mesh (0,1,8,9,6,5) true,
    .via ⟨5,(0,1,8),0,3,true⟩,
    .via ⟨6,(0,1,9),0,4,true⟩,
    .via ⟨7,(0,2,5),3,5,true⟩,
    .via ⟨5,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨5,(0,2,4),4,6,true⟩,
    .via ⟨5,(0,2,4),4,9,true⟩,
    .via ⟨6,(0,1,4),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,2,4),4,9,true⟩,
    .via ⟨7,(0,2,5),8,9,true⟩]
  | 6 => [
    .implication (0,6,8) false .ray,
    .implication (5,7,8) true .beyond,
    .implication (0,7,9) true .ray,
    .implication (5,6,9) false .beyond,
    .implication (0,3,9) true .cluster,
    .implication (0,4,9) true .cluster,
    .mesh (0,1,8,9,6,5) true,
    .via ⟨5,(0,1,8),0,3,true⟩,
    .via ⟨6,(0,1,9),0,4,true⟩,
    .via ⟨7,(0,2,5),3,5,true⟩,
    .via ⟨5,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨5,(0,2,4),4,6,true⟩,
    .via ⟨5,(0,2,4),4,9,true⟩,
    .via ⟨6,(0,1,4),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,2,4),4,9,true⟩,
    .via ⟨7,(0,2,5),8,9,true⟩,
    .via ⟨5,(0,7,9),4,7,false⟩]
  | 7 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .via ⟨9,(0,1,8),0,3,true⟩,
    .via ⟨9,(2,3,4),0,4,false⟩,
    .via ⟨5,(0,2,8),0,9,false⟩,
    .via ⟨7,(0,2,5),0,9,false⟩,
    .via ⟨5,(0,2,9),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,2,5),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,2),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨5,(0,2,9),6,9,false⟩,
    .via ⟨9,(0,1,8),5,7,false⟩,
    .via ⟨5,(0,2,8),8,9,true⟩,
    .via ⟨7,(0,2,5),8,9,true⟩,
    .via ⟨5,(2,7,8),4,7,true⟩]
  | 8 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .via ⟨9,(0,1,8),0,3,true⟩,
    .via ⟨9,(2,3,4),0,4,false⟩,
    .via ⟨5,(0,2,8),0,9,false⟩,
    .via ⟨7,(0,2,5),0,9,false⟩,
    .via ⟨5,(0,2,9),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,2,5),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,2),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨5,(0,2,9),6,9,false⟩,
    .via ⟨5,(0,2,8),8,9,true⟩,
    .via ⟨7,(0,2,5),8,9,true⟩,
    .via ⟨5,(1,7,8),3,7,false⟩,
    .via ⟨5,(2,7,9),4,7,true⟩]
  | 9 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .via ⟨9,(0,1,8),0,3,true⟩,
    .via ⟨9,(2,3,4),0,4,false⟩,
    .via ⟨5,(0,2,8),0,9,false⟩,
    .via ⟨7,(0,2,5),0,9,false⟩,
    .via ⟨5,(0,2,9),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,2,5),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,2),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨5,(0,2,9),6,9,false⟩,
    .via ⟨5,(0,2,8),8,9,true⟩,
    .via ⟨7,(0,2,5),8,9,true⟩,
    .via ⟨5,(1,7,8),3,7,false⟩]
  | 10 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .via ⟨9,(0,1,8),0,3,true⟩,
    .via ⟨5,(0,2,8),0,9,false⟩,
    .via ⟨7,(0,2,5),0,9,false⟩,
    .via ⟨5,(0,2,9),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,2,5),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨5,(0,2,9),6,9,false⟩,
    .via ⟨5,(0,2,8),8,9,true⟩,
    .via ⟨7,(0,2,5),8,9,true⟩,
    .implication (0,4,9) true .cluster,
    .via ⟨6,(0,1,9),0,4,true⟩,
    .via ⟨5,(0,2,4),4,9,true⟩,
    .via ⟨7,(0,2,4),4,9,true⟩]
  | 11 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .via ⟨9,(0,1,8),0,3,true⟩,
    .via ⟨9,(2,3,4),0,4,false⟩,
    .via ⟨5,(0,2,8),0,9,false⟩,
    .via ⟨7,(0,2,5),0,9,false⟩,
    .via ⟨5,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,2),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨5,(0,2,9),6,9,false⟩,
    .via ⟨5,(0,2,8),8,9,true⟩,
    .via ⟨7,(0,2,5),8,9,true⟩]
  | 12 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .via ⟨9,(0,1,8),0,3,true⟩,
    .via ⟨5,(0,2,8),0,9,false⟩,
    .via ⟨7,(0,2,5),0,9,false⟩,
    .via ⟨5,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨5,(0,2,9),6,9,false⟩,
    .via ⟨9,(0,1,8),5,7,false⟩,
    .via ⟨5,(0,2,8),8,9,true⟩,
    .via ⟨7,(0,2,5),8,9,true⟩,
    .implication (0,4,9) true .cluster,
    .via ⟨6,(0,1,9),0,4,true⟩,
    .via ⟨5,(2,7,8),4,7,true⟩,
    .via ⟨5,(0,2,4),4,9,true⟩,
    .via ⟨7,(0,2,4),4,9,true⟩]
  | 13 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .via ⟨9,(0,1,8),0,3,true⟩,
    .via ⟨5,(0,2,8),0,9,false⟩,
    .via ⟨7,(0,2,5),0,9,false⟩,
    .via ⟨5,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨5,(0,2,9),6,9,false⟩,
    .via ⟨5,(0,2,8),8,9,true⟩,
    .via ⟨7,(0,2,5),8,9,true⟩,
    .implication (0,4,9) true .cluster,
    .via ⟨6,(0,1,9),0,4,true⟩,
    .via ⟨5,(1,7,8),3,7,false⟩,
    .via ⟨5,(0,2,4),4,9,true⟩,
    .via ⟨7,(0,2,4),4,9,true⟩]
  | 14 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .via ⟨9,(0,1,8),0,3,true⟩,
    .via ⟨5,(0,2,8),0,9,false⟩,
    .via ⟨7,(0,2,5),0,9,false⟩,
    .via ⟨5,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨5,(0,2,9),6,9,false⟩,
    .via ⟨5,(0,2,8),8,9,true⟩,
    .via ⟨7,(0,2,5),8,9,true⟩,
    .implication (0,4,9) true .cluster,
    .via ⟨6,(0,1,9),0,4,true⟩,
    .via ⟨5,(1,7,8),3,7,false⟩,
    .via ⟨5,(0,2,4),4,9,true⟩,
    .via ⟨7,(0,2,4),4,9,true⟩,
    .via ⟨5,(0,7,9),4,7,false⟩]
  | 15 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .via ⟨9,(0,1,8),0,3,true⟩,
    .via ⟨5,(0,2,8),0,9,false⟩,
    .via ⟨7,(0,2,5),0,9,false⟩,
    .via ⟨5,(0,2,9),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,2,9),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,2,5),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,5),5,9,true⟩,
    .via ⟨5,(0,2,8),8,9,true⟩,
    .via ⟨6,(0,2,9),8,9,true⟩,
    .via ⟨7,(0,2,5),8,9,true⟩,
    .mesh (0,2,9,5,7,6) false]
  | 16 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .via ⟨9,(0,1,8),0,3,true⟩,
    .via ⟨5,(0,2,8),0,9,false⟩,
    .via ⟨7,(0,2,5),0,9,false⟩,
    .via ⟨5,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,5),5,9,true⟩,
    .via ⟨5,(0,2,8),8,9,true⟩,
    .via ⟨6,(0,2,9),8,9,true⟩,
    .via ⟨7,(0,2,5),8,9,true⟩,
    .mesh (0,2,9,5,7,6) false]
  | 17 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .mesh (0,2,8,5,7,6) false,
    .via ⟨9,(0,1,8),0,3,true⟩,
    .via ⟨6,(0,2,8),0,4,false⟩,
    .via ⟨5,(0,2,8),0,9,false⟩,
    .via ⟨6,(0,2,8),0,9,false⟩,
    .via ⟨7,(0,2,5),0,9,false⟩,
    .via ⟨5,(0,2,9),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,2,9),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,2,5),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,5),5,9,true⟩,
    .via ⟨9,(0,1,8),5,7,false⟩,
    .via ⟨5,(0,2,8),8,9,true⟩,
    .via ⟨6,(0,2,8),8,9,true⟩,
    .via ⟨7,(0,2,5),8,9,true⟩,
    .mesh (0,2,9,5,7,6) false,
    .via ⟨5,(2,7,8),4,7,true⟩]
  | 18 => [
    .via ⟨9,(0,1,8),0,3,true⟩,
    .via ⟨4,(3,8,9),0,9,false⟩,
    .via ⟨5,(0,2,4),0,9,false⟩,
    .via ⟨7,(0,2,4),0,9,false⟩,
    .via ⟨4,(3,8,9),2,9,false⟩,
    .via ⟨5,(0,2,9),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,2,5),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,2,4),4,9,true⟩,
    .via ⟨4,(2,8,9),6,7,true⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,2,4),4,9,true⟩,
    .via ⟨6,(0,1,5),5,9,true⟩,
    .via ⟨5,(0,2,4),8,9,true⟩,
    .via ⟨7,(0,2,4),8,9,true⟩,
    .via ⟨8,(1,4,9),0,5,true⟩,
    .via ⟨7,(0,2,5),0,8,false⟩,
    .via ⟨6,(0,1,5),5,8,true⟩]
  | 19 => [
    .via ⟨9,(0,2,8),0,4,false⟩,
    .via ⟨3,(4,8,9),1,9,true⟩,
    .via ⟨3,(1,8,9),6,7,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,3),8,9,false⟩,
    .via ⟨3,(1,8,9),0,9,true⟩,
    .via ⟨6,(0,1,3),0,9,true⟩,
    .via ⟨3,(1,8,9),6,9,true⟩,
    .via ⟨6,(0,1,9),4,9,false⟩,
    .via ⟨8,(2,3,9),0,6,false⟩]
  | 20 => [
    .implication (0,6,8) false .ray,
    .implication (5,7,8) true .beyond,
    .mesh (0,1,8,5,6,7) true,
    .via ⟨5,(0,1,8),0,3,true⟩,
    .via ⟨7,(0,1,8),0,3,true⟩,
    .via ⟨9,(0,2,8),0,4,false⟩,
    .via ⟨5,(0,1,8),0,9,true⟩,
    .via ⟨6,(0,1,5),0,9,true⟩,
    .via ⟨7,(0,1,8),0,9,true⟩,
    .via ⟨7,(0,2,5),3,5,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,9),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,5),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,9),4,9,false⟩,
    .via ⟨9,(0,2,8),5,6,true⟩,
    .via ⟨5,(1,6,9),7,9,true⟩,
    .via ⟨5,(0,1,8),8,9,false⟩,
    .via ⟨6,(0,1,5),8,9,false⟩,
    .via ⟨7,(0,1,8),8,9,false⟩,
    .mesh (0,1,9,5,6,7) true,
    .via ⟨5,(1,6,8),3,6,false⟩]
  | 21 => [
    .implication (0,6,8) false .ray,
    .implication (5,7,8) true .beyond,
    .via ⟨5,(0,1,8),0,3,true⟩,
    .via ⟨9,(0,2,8),0,4,false⟩,
    .via ⟨5,(0,1,8),0,9,true⟩,
    .via ⟨6,(0,1,5),0,9,true⟩,
    .via ⟨7,(0,2,5),3,5,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,9),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,5),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,2,5),5,9,false⟩,
    .via ⟨5,(0,1,8),8,9,false⟩,
    .via ⟨6,(0,1,5),8,9,false⟩]
  | 22 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (0,4,9) false .cluster,
    .implication (0,3,9) false .cluster,
    .mesh (0,2,8,9,7,5) false,
    .via ⟨7,(0,2,9),0,3,false⟩,
    .via ⟨5,(0,1,9),3,9,false⟩,
    .via ⟨6,(0,1,3),3,7,false⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,3),3,9,false⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,2),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨6,(0,1,5),8,9,false⟩,
    .via ⟨5,(0,6,9),3,6,true⟩,
    .via ⟨5,(0,7,8),3,7,false⟩]
  | 23 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (0,4,9) false .cluster,
    .implication (0,3,9) false .cluster,
    .mesh (0,2,8,9,7,5) false,
    .via ⟨7,(0,2,9),0,3,false⟩,
    .via ⟨5,(0,1,9),3,9,false⟩,
    .via ⟨6,(0,1,3),3,7,false⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,3),3,9,false⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,2),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨6,(0,1,5),8,9,false⟩,
    .via ⟨5,(0,7,8),3,7,false⟩]
  | 24 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (0,4,9) false .cluster,
    .implication (0,3,9) false .cluster,
    .mesh (0,2,8,9,7,5) false,
    .via ⟨7,(0,2,9),0,3,false⟩,
    .via ⟨5,(0,1,9),3,9,false⟩,
    .via ⟨6,(0,1,3),3,7,false⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,3),3,9,false⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,9),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,5),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨9,(2,7,8),4,7,true⟩,
    .via ⟨6,(0,1,5),8,9,false⟩,
    .via ⟨5,(0,7,8),3,7,false⟩]
  | 25 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (0,4,9) false .cluster,
    .mesh (0,2,8,9,7,5) false,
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
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,5),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨9,(2,7,8),4,7,true⟩,
    .via ⟨6,(0,1,5),8,9,false⟩,
    .via ⟨5,(0,1,9),0,3,true⟩,
    .via ⟨5,(1,7,8),3,7,false⟩]
  | 26 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (0,4,9) false .cluster,
    .mesh (0,2,8,9,7,5) false]
  | 27 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,7,9) true .ray,
    .implication (5,6,9) false .beyond,
    .implication (0,3,9) true .cluster,
    .via ⟨9,(0,2,8),0,4,false⟩,
    .via ⟨5,(0,2,9),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,2,5),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩]
  | 28 => [
    .via ⟨9,(0,2,8),0,4,false⟩,
    .via ⟨4,(3,8,9),2,9,false⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨4,(2,8,9),6,7,true⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩]
  | 29 => [
    .implication (0,6,8) false .ray,
    .implication (5,7,8) true .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .via ⟨5,(0,1,8),0,3,true⟩,
    .via ⟨9,(2,3,8),0,4,false⟩,
    .via ⟨5,(0,1,8),0,9,true⟩,
    .via ⟨6,(0,1,5),0,9,true⟩,
    .via ⟨9,(2,3,8),2,4,false⟩,
    .via ⟨7,(0,2,5),3,5,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,2),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨5,(1,7,8),7,9,true⟩]
  | 30 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (0,4,9) false .cluster,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .mesh (0,1,9,5,6,7) true,
    .via ⟨9,(2,3,8),2,4,false⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,2),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩]
  | 31 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (0,4,9) false .cluster,
    .implication (0,3,9) false .cluster,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .via ⟨7,(0,2,9),0,3,false⟩,
    .via ⟨9,(2,3,8),2,4,false⟩,
    .via ⟨5,(0,1,9),3,9,false⟩,
    .via ⟨6,(0,1,3),3,7,false⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,3),3,9,false⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,2),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩]
  | 32 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (0,4,9) false .cluster,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .via ⟨9,(1,3,4),0,3,true⟩,
    .via ⟨9,(2,3,8),2,4,false⟩,
    .via ⟨5,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,2),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨5,(0,1,9),0,3,true⟩,
    .via ⟨5,(1,7,9),3,7,false⟩]
  | 33 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (0,4,9) false .cluster,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .mesh (0,2,8,5,7,6) false,
    .via ⟨6,(0,2,8),0,4,false⟩,
    .via ⟨9,(2,3,8),2,4,false⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,2),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨5,(2,7,8),4,7,true⟩]
  | 34 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,7,9) true .ray,
    .implication (5,6,9) false .beyond,
    .implication (0,3,9) true .cluster,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .via ⟨9,(0,3,8),0,4,false⟩,
    .via ⟨9,(2,3,8),2,4,false⟩,
    .via ⟨5,(0,2,9),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,2,5),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,2),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩]
  | 35 => [
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .via ⟨9,(2,3,8),0,4,false⟩,
    .via ⟨9,(2,3,8),2,4,false⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,2),4,9,false⟩,
    .via ⟨4,(3,8,9),6,7,true⟩,
    .via ⟨4,(3,8,9),6,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨4,(3,8,9),7,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨5,(2,4,6),6,8,false⟩,
    .via ⟨8,(1,4,6),0,5,true⟩,
    .via ⟨7,(0,2,5),0,8,false⟩]
  | 36 => [
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩]
  | 37 => [
    .via ⟨8,(2,3,9),0,4,false⟩,
    .via ⟨8,(2,3,9),2,4,false⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,2),4,8,false⟩,
    .via ⟨4,(3,8,9),6,7,true⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨8,(2,3,9),5,9,false⟩,
    .via ⟨8,(2,3,9),6,9,false⟩,
    .via ⟨7,(0,2,5),8,9,true⟩]
  | 38 => [
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩]
  | 39 => [
    .via ⟨8,(1,4,9),0,3,true⟩,
    .via ⟨8,(1,4,9),1,3,true⟩,
    .via ⟨5,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨5,(0,2,4),8,9,true⟩,
    .via ⟨8,(1,4,9),6,9,true⟩,
    .via ⟨7,(0,2,4),8,9,true⟩]
  | 40 => [
    .via ⟨8,(2,3,9),0,4,false⟩,
    .via ⟨8,(2,3,9),2,4,false⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,2),4,8,false⟩,
    .via ⟨4,(3,8,9),6,7,true⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨8,(2,3,9),5,9,false⟩,
    .via ⟨6,(0,1,3),8,9,false⟩,
    .via ⟨8,(2,3,9),7,9,false⟩]
  | 41 => [
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩]
  | 42 => [
    .via ⟨8,(1,4,9),0,3,true⟩,
    .via ⟨8,(1,4,9),1,3,true⟩,
    .via ⟨5,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨8,(1,4,9),5,9,true⟩,
    .via ⟨6,(0,1,5),8,9,false⟩,
    .via ⟨8,(1,4,9),7,9,true⟩]
  | 43 => [
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩]
  | 44 => [
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .via ⟨8,(1,4,9),0,3,true⟩,
    .via ⟨8,(1,4,9),1,3,true⟩,
    .via ⟨5,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩]
  | 45 => [
    .implication (0,6,8) false .ray,
    .implication (5,7,8) true .beyond,
    .implication (0,4,8) false .cluster,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .via ⟨8,(0,4,9),0,3,true⟩,
    .via ⟨5,(0,1,8),0,9,true⟩,
    .via ⟨6,(0,1,5),0,9,true⟩,
    .via ⟨8,(1,4,9),1,3,true⟩,
    .via ⟨5,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,8),4,8,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,5),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨5,(1,7,8),7,9,true⟩,
    .via ⟨5,(0,1,8),0,3,true⟩,
    .via ⟨5,(1,7,8),3,7,false⟩]
  | 46 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,3,8) true .cluster,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .mesh (0,1,9,5,6,7) true,
    .via ⟨5,(0,1,9),0,3,true⟩,
    .via ⟨7,(0,1,9),0,3,true⟩,
    .via ⟨8,(1,4,9),1,3,true⟩,
    .via ⟨7,(0,2,5),3,5,true⟩,
    .via ⟨5,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨5,(1,6,9),3,6,false⟩]
  | 47 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,3,8) true .cluster,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .via ⟨5,(0,1,9),0,3,true⟩,
    .via ⟨8,(2,3,4),0,4,false⟩,
    .via ⟨8,(1,4,9),1,3,true⟩,
    .via ⟨7,(0,2,5),3,5,true⟩,
    .via ⟨5,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩]
  | 48 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,3,8) true .cluster,
    .implication (0,4,8) true .cluster,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .via ⟨5,(0,1,9),0,3,true⟩,
    .via ⟨6,(0,1,8),0,4,true⟩,
    .via ⟨8,(1,4,9),1,3,true⟩,
    .via ⟨7,(0,2,5),3,5,true⟩,
    .via ⟨5,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨5,(0,2,4),4,6,true⟩,
    .via ⟨5,(0,2,4),4,8,true⟩,
    .via ⟨6,(0,1,4),4,7,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,2,4),4,8,true⟩,
    .via ⟨7,(0,1,2),4,9,false⟩]
  | 49 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,3,8) true .cluster,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .mesh (0,2,8,5,7,6) false,
    .via ⟨5,(0,1,9),0,3,true⟩,
    .via ⟨8,(1,4,9),1,3,true⟩,
    .via ⟨7,(0,2,5),3,5,true⟩,
    .via ⟨5,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩]
  | 50 => [
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,3,8) true .cluster,
    .implication (0,7,9) true .ray,
    .implication (5,6,9) false .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .via ⟨8,(1,4,9),1,3,true⟩,
    .via ⟨5,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩]
  | _ => []

def geometricClosure : ℕ → Option Closure
  | 1 => some (.geometric (.clustered (0,1,8) 9 (0,1,9) (5,6)))
  | 2 => some (.mesh (0,1,8,5,6,7) true)
  | 26 => some (.mesh (0,2,8,5,7,6) false)
  | 27 => some (.geometric (.clustered (0,2,8) 9 (0,2,9) (5,7)))
  | _ => none

def polynomialFactors : ℕ → Option (List SideFactor)
  | 0 => some factorsTUR0
  | 3 => some factorsTUR1mppm
  | 4 => some factorsTUR1mpppm
  | 5 => some factorsTUR1mppppm
  | 6 => some factorsTUR1mppppp
  | 7 => some factorsTUR1pmmmmm
  | 8 => some factorsTUR1pmmmmpm
  | 9 => some factorsTUR1pmmmmpp
  | 10 => some factorsTUR1pmmmp
  | 11 => some factorsTUR1pmmpm
  | 12 => some factorsTUR1pmmppm
  | 13 => some factorsTUR1pmmpppm
  | 14 => some factorsTUR1pmmpppp
  | 15 => some factorsTUR1pmpm
  | 16 => some factorsTUR1pmpp
  | 17 => some factorsTUR1pp
  | 18 => some factorsTUR2
  | 19 => some factorsTUR3
  | 20 => some factorsTUR4mm
  | 21 => some factorsTUR4mp
  | 22 => some factorsTUR4pmmmmm
  | 23 => some factorsTUR4pmmmmp
  | 24 => some factorsTUR4pmmmp
  | 25 => some factorsTUR4pmmp
  | 28 => some factorsTUR5
  | 29 => some factorsTUR6m
  | 30 => some factorsTUR6pmmm
  | 31 => some factorsTUR6pmmpm
  | 32 => some factorsTUR6pmmpp
  | 33 => some factorsTUR6pmp
  | 34 => some factorsTUR6pp
  | 35 => some factorsTUR7
  | 36 => some factorsTUR8
  | 37 => some factorsUTR0
  | 38 => some factorsUTR1
  | 39 => some factorsUTR2
  | 40 => some factorsUTR3
  | 41 => some factorsUTR4
  | 42 => some factorsUTR5
  | 43 => some factorsUTR6
  | 44 => some factorsUTR7
  | 45 => some factorsUTR8m
  | 46 => some factorsUTR8pmmm
  | 47 => some factorsUTR8pmmpm
  | 48 => some factorsUTR8pmmpp
  | 49 => some factorsUTR8pmp
  | 50 => some factorsUTR8pp
  | _ => none

def locations : ℕ → Location × Location
  | 0 => (.top,.central)
  | 1 => (.top,.central)
  | 2 => (.top,.central)
  | 3 => (.top,.central)
  | 4 => (.top,.central)
  | 5 => (.top,.central)
  | 6 => (.top,.central)
  | 7 => (.top,.central)
  | 8 => (.top,.central)
  | 9 => (.top,.central)
  | 10 => (.top,.central)
  | 11 => (.top,.central)
  | 12 => (.top,.central)
  | 13 => (.top,.central)
  | 14 => (.top,.central)
  | 15 => (.top,.central)
  | 16 => (.top,.central)
  | 17 => (.top,.central)
  | 18 => (.top,.central)
  | 19 => (.top,.central)
  | 20 => (.top,.central)
  | 21 => (.top,.central)
  | 22 => (.top,.central)
  | 23 => (.top,.central)
  | 24 => (.top,.central)
  | 25 => (.top,.central)
  | 26 => (.top,.central)
  | 27 => (.top,.central)
  | 28 => (.top,.central)
  | 29 => (.top,.central)
  | 30 => (.top,.central)
  | 31 => (.top,.central)
  | 32 => (.top,.central)
  | 33 => (.top,.central)
  | 34 => (.top,.central)
  | 35 => (.top,.central)
  | 36 => (.top,.central)
  | 37 => (.central,.top)
  | 38 => (.central,.top)
  | 39 => (.central,.top)
  | 40 => (.central,.top)
  | 41 => (.central,.top)
  | 42 => (.central,.top)
  | 43 => (.central,.top)
  | 44 => (.central,.top)
  | 45 => (.central,.top)
  | 46 => (.central,.top)
  | 47 => (.central,.top)
  | 48 => (.central,.top)
  | 49 => (.central,.top)
  | 50 => (.central,.top)
  | _ => (.central,.central)

theorem polynomial_false {z : ℕ → ℝ} (hz : Box z) {leaf : ℕ} {fs : List SideFactor}
    (hfs : polynomialFactors leaf = some fs)
    (hf : ∀ f ∈ fs, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  match leaf with
  | 0 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowTUR0_false hz hf
  | 3 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowTUR1mppm_false hz hf
  | 4 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowTUR1mpppm_false hz hf
  | 5 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowTUR1mppppm_false hz hf
  | 6 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowTUR1mppppp_false hz hf
  | 7 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowTUR1pmmmmm_false hz hf
  | 8 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowTUR1pmmmmpm_false hz hf
  | 9 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowTUR1pmmmmpp_false hz hf
  | 10 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowTUR1pmmmp_false hz hf
  | 11 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowTUR1pmmpm_false hz hf
  | 12 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowTUR1pmmppm_false hz hf
  | 13 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowTUR1pmmpppm_false hz hf
  | 14 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowTUR1pmmpppp_false hz hf
  | 15 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowTUR1pmpm_false hz hf
  | 16 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowTUR1pmpp_false hz hf
  | 17 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowTUR1pp_false hz hf
  | 18 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowTUR2_false hz hf
  | 19 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowTUR3_false hz hf
  | 20 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowTUR4mm_false hz hf
  | 21 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowTUR4mp_false hz hf
  | 22 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowTUR4pmmmmm_false hz hf
  | 23 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowTUR4pmmmmp_false hz hf
  | 24 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowTUR4pmmmp_false hz hf
  | 25 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowTUR4pmmp_false hz hf
  | 28 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowTUR5_false hz hf
  | 29 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowTUR6m_false hz hf
  | 30 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowTUR6pmmm_false hz hf
  | 31 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowTUR6pmmpm_false hz hf
  | 32 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowTUR6pmmpp_false hz hf
  | 33 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowTUR6pmp_false hz hf
  | 34 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowTUR6pp_false hz hf
  | 35 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowTUR7_false hz hf
  | 36 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowTUR8_false hz hf
  | 37 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowUTR0_false hz hf
  | 38 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowUTR1_false hz hf
  | 39 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowUTR2_false hz hf
  | 40 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowUTR3_false hz hf
  | 41 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowUTR4_false hz hf
  | 42 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowUTR5_false hz hf
  | 43 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowUTR6_false hz hf
  | 44 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowUTR7_false hz hf
  | 45 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowUTR8m_false hz hf
  | 46 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowUTR8pmmm_false hz hf
  | 47 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowUTR8pmmpm_false hz hf
  | 48 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowUTR8pmmpp_false hz hf
  | 49 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowUTR8pmp_false hz hf
  | 50 =>
    simp only [polynomialFactors,Option.some.injEq] at hfs
    subst fs
    exact rowUTR8pp_false hz hf
  | 1 | 2 | 26 | 27 | _ + 51 => simp [polynomialFactors] at hfs

end Heilbronn.Ten.OneCorner.ThreeLowerOneTop
