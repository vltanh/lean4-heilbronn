module

public import Heilbronn.Ten.OneCorner.TwoLowerBothSides.Factors

@[expose] public section

namespace Heilbronn.Ten.OneCorner.TwoLowerBothSides

open Cover SignTrace
open TwoLowerSideTop (Endpoints Box unitCoordinates unit_mem)

open Pentagon (Split MeshLabels)

def initial : Model → List SFact
  | .URL => [
    Bracket.fact (0,1,2) false,
    Bracket.fact (0,1,3) false,
    Bracket.fact (0,1,4) false,
    Bracket.fact (0,2,3) true,
    Bracket.fact (0,2,4) true,
    Bracket.fact (0,3,4) true,
    Bracket.fact (1,2,3) true,
    Bracket.fact (1,2,4) true,
    Bracket.fact (1,3,4) true,
    Bracket.fact (2,3,4) true,
    Bracket.fact (0,5,6) true,
    Bracket.fact (1,5,6) false,
    Bracket.fact (0,7,8) true,
    Bracket.fact (0,7,9) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (0,1,5) false,
    Bracket.fact (0,2,5) true,
    Bracket.fact (1,2,5) false,
    Bracket.fact (1,3,5) false,
    Bracket.fact (1,4,5) false,
    Bracket.fact (2,3,5) true,
    Bracket.fact (2,4,5) true,
    Bracket.fact (3,4,5) true,
    Bracket.fact (0,1,6) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (1,2,6) false,
    Bracket.fact (1,3,6) false,
    Bracket.fact (1,4,6) false,
    Bracket.fact (2,3,6) true,
    Bracket.fact (2,4,6) true,
    Bracket.fact (3,4,6) true,
    Bracket.fact (0,1,7) false,
    Bracket.fact (0,2,7) true,
    Bracket.fact (1,2,7) true,
    Bracket.fact (1,4,7) false,
    Bracket.fact (2,3,7) true,
    Bracket.fact (3,4,7) true,
    Bracket.fact (1,5,7) true,
    Bracket.fact (2,5,7) false,
    Bracket.fact (1,6,7) true,
    Bracket.fact (2,6,7) false,
    Bracket.fact (0,1,8) false,
    Bracket.fact (0,2,8) true,
    Bracket.fact (1,2,8) true,
    Bracket.fact (1,4,8) false,
    Bracket.fact (2,3,8) false,
    Bracket.fact (3,4,8) true,
    Bracket.fact (0,3,8) false,
    Bracket.fact (0,4,8) false,
    Bracket.fact (1,3,8) false,
    Bracket.fact (2,4,8) false,
    Bracket.fact (1,5,8) true,
    Bracket.fact (2,5,8) false,
    Bracket.fact (4,5,8) true,
    Bracket.fact (3,5,8) true,
    Bracket.fact (1,6,8) true,
    Bracket.fact (2,6,8) false,
    Bracket.fact (4,6,8) true,
    Bracket.fact (3,6,8) true,
    Bracket.fact (0,1,9) false,
    Bracket.fact (0,2,9) true,
    Bracket.fact (1,2,9) true,
    Bracket.fact (1,4,9) true,
    Bracket.fact (2,3,9) true,
    Bracket.fact (3,4,9) true,
    Bracket.fact (0,3,9) true,
    Bracket.fact (0,4,9) true,
    Bracket.fact (1,3,9) true,
    Bracket.fact (2,4,9) true,
    Bracket.fact (1,5,9) true,
    Bracket.fact (2,5,9) false,
    Bracket.fact (4,5,9) false,
    Bracket.fact (3,5,9) false,
    Bracket.fact (1,6,9) true,
    Bracket.fact (2,6,9) false,
    Bracket.fact (4,6,9) false,
    Bracket.fact (3,6,9) false,
    Bracket.fact (5,8,9) true,
    Bracket.fact (6,8,9) true,
    Bracket.fact (3,8,9) false,
    Bracket.fact (4,8,9) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,5,9) true]
  | .RUL => [
    Bracket.fact (0,1,2) false,
    Bracket.fact (0,1,3) false,
    Bracket.fact (0,1,4) false,
    Bracket.fact (0,2,3) true,
    Bracket.fact (0,2,4) true,
    Bracket.fact (0,3,4) true,
    Bracket.fact (1,2,3) true,
    Bracket.fact (1,2,4) true,
    Bracket.fact (1,3,4) true,
    Bracket.fact (2,3,4) true,
    Bracket.fact (0,5,6) true,
    Bracket.fact (1,5,6) false,
    Bracket.fact (0,7,8) true,
    Bracket.fact (0,7,9) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (0,1,5) false,
    Bracket.fact (0,2,5) true,
    Bracket.fact (1,2,5) false,
    Bracket.fact (1,3,5) false,
    Bracket.fact (1,4,5) false,
    Bracket.fact (2,3,5) true,
    Bracket.fact (2,4,5) true,
    Bracket.fact (3,4,5) true,
    Bracket.fact (0,1,6) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (1,2,6) false,
    Bracket.fact (1,3,6) false,
    Bracket.fact (1,4,6) false,
    Bracket.fact (2,3,6) true,
    Bracket.fact (2,4,6) true,
    Bracket.fact (3,4,6) true,
    Bracket.fact (0,1,7) false,
    Bracket.fact (0,2,7) true,
    Bracket.fact (1,2,7) true,
    Bracket.fact (1,4,7) false,
    Bracket.fact (2,3,7) false,
    Bracket.fact (3,4,7) true,
    Bracket.fact (0,3,7) false,
    Bracket.fact (0,4,7) false,
    Bracket.fact (1,3,7) false,
    Bracket.fact (2,4,7) false,
    Bracket.fact (1,5,7) true,
    Bracket.fact (2,5,7) false,
    Bracket.fact (4,5,7) true,
    Bracket.fact (3,5,7) true,
    Bracket.fact (1,6,7) true,
    Bracket.fact (2,6,7) false,
    Bracket.fact (4,6,7) true,
    Bracket.fact (3,6,7) true,
    Bracket.fact (0,1,8) false,
    Bracket.fact (0,2,8) true,
    Bracket.fact (1,2,8) true,
    Bracket.fact (1,4,8) false,
    Bracket.fact (2,3,8) true,
    Bracket.fact (3,4,8) true,
    Bracket.fact (1,5,8) true,
    Bracket.fact (2,5,8) false,
    Bracket.fact (1,6,8) true,
    Bracket.fact (2,6,8) false,
    Bracket.fact (0,1,9) false,
    Bracket.fact (0,2,9) true,
    Bracket.fact (1,2,9) true,
    Bracket.fact (1,4,9) true,
    Bracket.fact (2,3,9) true,
    Bracket.fact (3,4,9) true,
    Bracket.fact (0,3,9) true,
    Bracket.fact (0,4,9) true,
    Bracket.fact (1,3,9) true,
    Bracket.fact (2,4,9) true,
    Bracket.fact (1,5,9) true,
    Bracket.fact (2,5,9) false,
    Bracket.fact (4,5,9) false,
    Bracket.fact (3,5,9) false,
    Bracket.fact (1,6,9) true,
    Bracket.fact (2,6,9) false,
    Bracket.fact (4,6,9) false,
    Bracket.fact (3,6,9) false,
    Bracket.fact (5,7,9) true,
    Bracket.fact (6,7,9) true,
    Bracket.fact (3,7,9) false,
    Bracket.fact (4,7,9) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,5,9) true]
  | .RLU => [
    Bracket.fact (0,1,2) false,
    Bracket.fact (0,1,3) false,
    Bracket.fact (0,1,4) false,
    Bracket.fact (0,2,3) true,
    Bracket.fact (0,2,4) true,
    Bracket.fact (0,3,4) true,
    Bracket.fact (1,2,3) true,
    Bracket.fact (1,2,4) true,
    Bracket.fact (1,3,4) true,
    Bracket.fact (2,3,4) true,
    Bracket.fact (0,5,6) true,
    Bracket.fact (1,5,6) false,
    Bracket.fact (0,7,8) true,
    Bracket.fact (0,7,9) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (0,1,5) false,
    Bracket.fact (0,2,5) true,
    Bracket.fact (1,2,5) false,
    Bracket.fact (1,3,5) false,
    Bracket.fact (1,4,5) false,
    Bracket.fact (2,3,5) true,
    Bracket.fact (2,4,5) true,
    Bracket.fact (3,4,5) true,
    Bracket.fact (0,1,6) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (1,2,6) false,
    Bracket.fact (1,3,6) false,
    Bracket.fact (1,4,6) false,
    Bracket.fact (2,3,6) true,
    Bracket.fact (2,4,6) true,
    Bracket.fact (3,4,6) true,
    Bracket.fact (0,1,7) false,
    Bracket.fact (0,2,7) true,
    Bracket.fact (1,2,7) true,
    Bracket.fact (1,4,7) false,
    Bracket.fact (2,3,7) false,
    Bracket.fact (3,4,7) true,
    Bracket.fact (0,3,7) false,
    Bracket.fact (0,4,7) false,
    Bracket.fact (1,3,7) false,
    Bracket.fact (2,4,7) false,
    Bracket.fact (1,5,7) true,
    Bracket.fact (2,5,7) false,
    Bracket.fact (4,5,7) true,
    Bracket.fact (3,5,7) true,
    Bracket.fact (1,6,7) true,
    Bracket.fact (2,6,7) false,
    Bracket.fact (4,6,7) true,
    Bracket.fact (3,6,7) true,
    Bracket.fact (0,1,8) false,
    Bracket.fact (0,2,8) true,
    Bracket.fact (1,2,8) true,
    Bracket.fact (1,4,8) true,
    Bracket.fact (2,3,8) true,
    Bracket.fact (3,4,8) true,
    Bracket.fact (0,3,8) true,
    Bracket.fact (0,4,8) true,
    Bracket.fact (1,3,8) true,
    Bracket.fact (2,4,8) true,
    Bracket.fact (1,5,8) true,
    Bracket.fact (2,5,8) false,
    Bracket.fact (4,5,8) false,
    Bracket.fact (3,5,8) false,
    Bracket.fact (1,6,8) true,
    Bracket.fact (2,6,8) false,
    Bracket.fact (4,6,8) false,
    Bracket.fact (3,6,8) false,
    Bracket.fact (0,1,9) false,
    Bracket.fact (0,2,9) true,
    Bracket.fact (1,2,9) true,
    Bracket.fact (1,4,9) false,
    Bracket.fact (2,3,9) true,
    Bracket.fact (3,4,9) true,
    Bracket.fact (1,5,9) true,
    Bracket.fact (2,5,9) false,
    Bracket.fact (1,6,9) true,
    Bracket.fact (2,6,9) false,
    Bracket.fact (5,7,8) true,
    Bracket.fact (6,7,8) true,
    Bracket.fact (3,7,8) false,
    Bracket.fact (4,7,8) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,5,8) true]

def rootTree : Model → Cover.Tree Split
  | .URL => .closed 0
  | .RUL => .node ⟨(2,5,6),by decide⟩ [.node ⟨(0,5,7),by decide⟩ [.node ⟨(0,5,8),by decide⟩ [.closed 1, .node ⟨(0,6,8),by decide⟩ [.node ⟨(0,6,9),by decide⟩ [.closed 2, .closed 3], .closed 4]], .closed 5], .node ⟨(0,5,7),by decide⟩ [.node ⟨(0,5,8),by decide⟩ [.node ⟨(0,6,9),by decide⟩ [.closed 6, .closed 7], .node ⟨(0,6,8),by decide⟩ [.node ⟨(0,6,9),by decide⟩ [.closed 8, .node ⟨(1,7,8),by decide⟩ [.closed 9, .node ⟨(4,7,8),by decide⟩ [.node ⟨(2,8,9),by decide⟩ [.closed 10, .node ⟨(3,8,9),by decide⟩ [.node ⟨(1,3,8),by decide⟩ [.node ⟨(2,4,8),by decide⟩ [.closed 11, .node ⟨(5,6,7),by decide⟩ [.closed 12, .node ⟨(7,8,9),by decide⟩ [.closed 13, .node ⟨(0,3,5),by decide⟩ [.closed 14, .closed 15]]]], .closed 16], .closed 17]], .closed 18]]], .closed 19]], .closed 20]]
  | .RLU => .closed 21

def modelAt : ℕ → Model
  | 0 => .URL
  | 1 => .RUL
  | 2 => .RUL
  | 3 => .RUL
  | 4 => .RUL
  | 5 => .RUL
  | 6 => .RUL
  | 7 => .RUL
  | 8 => .RUL
  | 9 => .RUL
  | 10 => .RUL
  | 11 => .RUL
  | 12 => .RUL
  | 13 => .RUL
  | 14 => .RUL
  | 15 => .RUL
  | 16 => .RUL
  | 17 => .RUL
  | 18 => .RUL
  | 19 => .RUL
  | 20 => .RUL
  | 21 => .RLU
  | _ => .URL

def pathFacts : ℕ → Option (List SFact)
  | 0 => some [] -- URL
  | 1 => some [Bracket.fact (2,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,5,8) false] -- RULmmm
  | 2 => some [Bracket.fact (2,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,5,8) true, Bracket.fact (0,6,8) false, Bracket.fact (0,6,9) false] -- RULmmpmm
  | 3 => some [Bracket.fact (2,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,5,8) true, Bracket.fact (0,6,8) false, Bracket.fact (0,6,9) true] -- RULmmpmp
  | 4 => some [Bracket.fact (2,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,5,8) true, Bracket.fact (0,6,8) true] -- RULmmpp
  | 5 => some [Bracket.fact (2,5,6) false, Bracket.fact (0,5,7) true] -- RULmp
  | 6 => some [Bracket.fact (2,5,6) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,8) false, Bracket.fact (0,6,9) false] -- RULpmmm
  | 7 => some [Bracket.fact (2,5,6) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,8) false, Bracket.fact (0,6,9) true] -- RULpmmp
  | 8 => some [Bracket.fact (2,5,6) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,8) true, Bracket.fact (0,6,8) false, Bracket.fact (0,6,9) false] -- RULpmpmm
  | 9 => some [Bracket.fact (2,5,6) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,8) true, Bracket.fact (0,6,8) false, Bracket.fact (0,6,9) true, Bracket.fact (1,7,8) false] -- RULpmpmpm
  | 10 => some [Bracket.fact (2,5,6) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,8) true, Bracket.fact (0,6,8) false, Bracket.fact (0,6,9) true, Bracket.fact (1,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (2,8,9) false] -- RULpmpmppmm
  | 11 => some [Bracket.fact (2,5,6) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,8) true, Bracket.fact (0,6,8) false, Bracket.fact (0,6,9) true, Bracket.fact (1,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (2,8,9) true, Bracket.fact (3,8,9) false, Bracket.fact (1,3,8) false, Bracket.fact (2,4,8) false] -- RULpmpmppmpmmm
  | 12 => some [Bracket.fact (2,5,6) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,8) true, Bracket.fact (0,6,8) false, Bracket.fact (0,6,9) true, Bracket.fact (1,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (2,8,9) true, Bracket.fact (3,8,9) false, Bracket.fact (1,3,8) false, Bracket.fact (2,4,8) true, Bracket.fact (5,6,7) false] -- RULpmpmppmpmmpm
  | 13 => some [Bracket.fact (2,5,6) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,8) true, Bracket.fact (0,6,8) false, Bracket.fact (0,6,9) true, Bracket.fact (1,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (2,8,9) true, Bracket.fact (3,8,9) false, Bracket.fact (1,3,8) false, Bracket.fact (2,4,8) true, Bracket.fact (5,6,7) true, Bracket.fact (7,8,9) false] -- RULpmpmppmpmmppm
  | 14 => some [Bracket.fact (2,5,6) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,8) true, Bracket.fact (0,6,8) false, Bracket.fact (0,6,9) true, Bracket.fact (1,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (2,8,9) true, Bracket.fact (3,8,9) false, Bracket.fact (1,3,8) false, Bracket.fact (2,4,8) true, Bracket.fact (5,6,7) true, Bracket.fact (7,8,9) true, Bracket.fact (0,3,5) false] -- RULpmpmppmpmmpppm
  | 15 => some [Bracket.fact (2,5,6) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,8) true, Bracket.fact (0,6,8) false, Bracket.fact (0,6,9) true, Bracket.fact (1,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (2,8,9) true, Bracket.fact (3,8,9) false, Bracket.fact (1,3,8) false, Bracket.fact (2,4,8) true, Bracket.fact (5,6,7) true, Bracket.fact (7,8,9) true, Bracket.fact (0,3,5) true] -- RULpmpmppmpmmpppp
  | 16 => some [Bracket.fact (2,5,6) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,8) true, Bracket.fact (0,6,8) false, Bracket.fact (0,6,9) true, Bracket.fact (1,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (2,8,9) true, Bracket.fact (3,8,9) false, Bracket.fact (1,3,8) true] -- RULpmpmppmpmp
  | 17 => some [Bracket.fact (2,5,6) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,8) true, Bracket.fact (0,6,8) false, Bracket.fact (0,6,9) true, Bracket.fact (1,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (2,8,9) true, Bracket.fact (3,8,9) true] -- RULpmpmppmpp
  | 18 => some [Bracket.fact (2,5,6) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,8) true, Bracket.fact (0,6,8) false, Bracket.fact (0,6,9) true, Bracket.fact (1,7,8) true, Bracket.fact (4,7,8) true] -- RULpmpmppp
  | 19 => some [Bracket.fact (2,5,6) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,8) true, Bracket.fact (0,6,8) true] -- RULpmpp
  | 20 => some [Bracket.fact (2,5,6) true, Bracket.fact (0,5,7) true] -- RULpp
  | 21 => some [] -- RLU
  | _ => none

def trace : ℕ → List Step
  | 0 => [
    .plucker ⟨0,1,3,7,8⟩ (Bracket.fact (0,3,7) false),
    .plucker ⟨0,1,4,7,8⟩ (Bracket.fact (0,4,7) false),
    .plucker ⟨0,1,6,7,8⟩ (Bracket.fact (0,6,7) false),
    .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
    .plucker ⟨1,0,4,7,9⟩ (Bracket.fact (1,7,9) true),
    .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) false),
    .plucker ⟨2,0,3,8,9⟩ (Bracket.fact (2,8,9) true),
    .plucker ⟨3,0,1,2,7⟩ (Bracket.fact (3,1,7) true),
    .plucker ⟨3,0,2,7,8⟩ (Bracket.fact (3,7,8) true),
    .plucker ⟨3,0,2,7,9⟩ (Bracket.fact (3,7,9) false),
    .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) false),
    .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
    .plucker ⟨7,0,1,2,8⟩ (Bracket.fact (7,1,8) false),
    .plucker ⟨7,0,1,3,6⟩ (Bracket.fact (7,3,6) true),
    .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,4,6) true),
    .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
    .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,6,9) false),
    .plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,4,8) false),
    .plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,8,9) true),
    .capacity ⟨(0,2,8),[7],5,Bracket.fact (8,0,5) false⟩,
    .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,7) false),
    .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
    .plucker ⟨7,0,1,3,5⟩ (Bracket.fact (7,3,5) true),
    .plucker ⟨7,0,1,4,5⟩ (Bracket.fact (7,4,5) true),
    .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false)]
  | 1 => [
    .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,6,8) false),
    .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
    .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
    .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
    .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
    .plucker ⟨3,2,4,7,8⟩ (Bracket.fact (3,7,8) false),
    .plucker ⟨4,1,3,8,9⟩ (Bracket.fact (4,8,9) false),
    .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
    .plucker ⟨5,0,1,8,9⟩ (Bracket.fact (5,8,9) true),
    .plucker ⟨5,0,2,6,7⟩ (Bracket.fact (5,6,7) false),
    .plucker ⟨5,0,2,6,8⟩ (Bracket.fact (5,6,8) false),
    .plucker ⟨5,1,2,3,6⟩ (Bracket.fact (5,3,6) true),
    .plucker ⟨5,1,2,4,6⟩ (Bracket.fact (5,4,6) true),
    .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false),
    .capacity ⟨(0,6,7),[5],8,Bracket.fact (6,7,8) true⟩,
    .plucker ⟨7,0,5,6,8⟩ (Bracket.fact (7,5,8) false)]
  | 2 => [
    .plucker ⟨0,1,3,6,9⟩ (Bracket.fact (0,3,6) true),
    .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,4,6) true),
    .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
    .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
    .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
    .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
    .plucker ⟨3,2,4,7,8⟩ (Bracket.fact (3,7,8) false),
    .plucker ⟨4,1,3,8,9⟩ (Bracket.fact (4,8,9) false),
    .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
    .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
    .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
    .plucker ⟨5,0,2,6,7⟩ (Bracket.fact (5,6,7) false),
    .plucker ⟨5,1,2,3,6⟩ (Bracket.fact (5,3,6) true),
    .plucker ⟨5,1,2,4,6⟩ (Bracket.fact (5,4,6) true),
    .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false),
    .capacity ⟨(0,6,7),[5],8,Bracket.fact (6,7,8) true⟩]
  | 3 => [
    .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
    .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
    .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
    .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
    .plucker ⟨3,2,4,7,8⟩ (Bracket.fact (3,7,8) false),
    .plucker ⟨4,1,3,8,9⟩ (Bracket.fact (4,8,9) false),
    .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
    .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
    .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
    .plucker ⟨5,0,2,6,7⟩ (Bracket.fact (5,6,7) false),
    .plucker ⟨5,1,2,3,6⟩ (Bracket.fact (5,3,6) true),
    .plucker ⟨5,1,2,4,6⟩ (Bracket.fact (5,4,6) true),
    .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
    .capacity ⟨(0,5,9),[6],8,Bracket.fact (5,9,8) false⟩,
    .capacity ⟨(0,6,7),[5],8,Bracket.fact (6,7,8) true⟩]
  | 4 => [
    .capacity ⟨(0,2,8),[5,6],7,Bracket.fact (2,8,7) false⟩,
    .plucker ⟨0,1,6,8,9⟩ (Bracket.fact (0,6,9) true),
    .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
    .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
    .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
    .plucker ⟨3,2,4,7,8⟩ (Bracket.fact (3,7,8) false),
    .plucker ⟨4,1,3,8,9⟩ (Bracket.fact (4,8,9) false),
    .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
    .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
    .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
    .plucker ⟨5,0,2,6,7⟩ (Bracket.fact (5,6,7) false),
    .plucker ⟨5,1,2,3,6⟩ (Bracket.fact (5,3,6) true),
    .plucker ⟨5,1,2,4,6⟩ (Bracket.fact (5,4,6) true),
    .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
    .capacity ⟨(0,5,9),[6],8,Bracket.fact (5,9,8) false⟩,
    .plucker ⟨8,0,5,6,9⟩ (Bracket.fact (8,6,9) false)]
  | 5 => [
    .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,5) false),
    .plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,4,5) false),
    .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
    .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
    .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
    .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
    .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
    .plucker ⟨3,2,4,7,8⟩ (Bracket.fact (3,7,8) false),
    .plucker ⟨4,1,3,8,9⟩ (Bracket.fact (4,8,9) false),
    .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,3,6) true),
    .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
    .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
    .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
    .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
    .plucker ⟨7,0,2,5,8⟩ (Bracket.fact (7,5,8) false)]
  | 6 => [
    .plucker ⟨0,1,3,6,9⟩ (Bracket.fact (0,3,6) true),
    .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,4,6) true),
    .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,6,8) false),
    .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
    .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
    .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
    .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
    .plucker ⟨3,2,4,7,8⟩ (Bracket.fact (3,7,8) false),
    .plucker ⟨4,1,3,8,9⟩ (Bracket.fact (4,8,9) false),
    .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
    .plucker ⟨5,0,1,8,9⟩ (Bracket.fact (5,8,9) true),
    .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false)]
  | 7 => [
    .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,6,8) false),
    .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
    .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
    .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
    .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
    .plucker ⟨3,2,4,7,8⟩ (Bracket.fact (3,7,8) false),
    .plucker ⟨4,1,3,8,9⟩ (Bracket.fact (4,8,9) false),
    .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
    .plucker ⟨5,0,1,8,9⟩ (Bracket.fact (5,8,9) true),
    .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true)]
  | 8 => [
    .plucker ⟨0,1,3,6,9⟩ (Bracket.fact (0,3,6) true),
    .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,4,6) true),
    .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
    .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
    .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
    .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
    .plucker ⟨3,2,4,7,8⟩ (Bracket.fact (3,7,8) false),
    .plucker ⟨4,1,3,8,9⟩ (Bracket.fact (4,8,9) false),
    .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
    .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
    .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
    .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false)]
  | 9 => [
    .capacity ⟨(0,1,7),[5,6,8],9,Bracket.fact (1,7,9) true⟩,
    .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,3,8) false),
    .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
    .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
    .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
    .plucker ⟨3,1,2,7,8⟩ (Bracket.fact (3,7,8) false),
    .plucker ⟨3,1,2,8,9⟩ (Bracket.fact (3,8,9) false),
    .plucker ⟨4,1,3,8,9⟩ (Bracket.fact (4,8,9) false),
    .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
    .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
    .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
    .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
    .plucker ⟨7,0,1,4,8⟩ (Bracket.fact (7,4,8) true),
    .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
    .mesh (0,1,7,8,6,5) true,
    .mesh (0,7,1,8,5,6) false,
    .mesh (1,0,7,5,6,8) false,
    .mesh (1,7,0,5,8,6) true,
    .mesh (7,0,1,6,5,8) true,
    .mesh (7,1,0,6,8,5) false,
    .capacity ⟨(0,5,9),[6],8,Bracket.fact (5,9,8) false⟩,
    .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,3,6) true),
    .plucker ⟨5,1,4,6,7⟩ (Bracket.fact (5,4,6) true),
    .mesh (0,7,9,8,5,6) false,
    .mesh (0,9,7,8,6,5) true,
    .mesh (7,0,9,6,5,8) true,
    .mesh (7,9,0,6,8,5) false,
    .mesh (9,0,7,5,6,8) false,
    .mesh (9,7,0,5,8,6) true]
  | 10 => [
    .capacity ⟨(0,2,9),[5,6,8],7,Bracket.fact (2,9,7) false⟩,
    .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
    .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
    .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
    .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,4,8) true),
    .plucker ⟨3,2,4,7,8⟩ (Bracket.fact (3,7,8) false),
    .plucker ⟨4,1,2,8,9⟩ (Bracket.fact (4,8,9) false),
    .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
    .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
    .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
    .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
    .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
    .plucker ⟨8,0,2,7,9⟩ (Bracket.fact (8,7,9) true),
    .plucker ⟨8,2,3,4,9⟩ (Bracket.fact (8,3,9) true)]
  | 11 => [
    .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
    .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
    .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
    .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
    .plucker ⟨3,1,2,7,8⟩ (Bracket.fact (3,7,8) false),
    .plucker ⟨4,0,1,2,8⟩ (Bracket.fact (4,0,8) true),
    .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) false),
    .plucker ⟨4,1,2,5,8⟩ (Bracket.fact (4,5,8) true),
    .plucker ⟨4,1,2,6,8⟩ (Bracket.fact (4,6,8) true),
    .plucker ⟨5,0,1,4,8⟩ (Bracket.fact (5,0,4) false),
    .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
    .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
    .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
    .plucker ⟨5,0,2,4,6⟩ (Bracket.fact (5,4,6) true),
    .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
    .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
    .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false)]
  | 12 => [
    .capacity ⟨(0,6,7),[5],8,Bracket.fact (6,7,8) true⟩,
    .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
    .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
    .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
    .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
    .plucker ⟨3,1,2,7,8⟩ (Bracket.fact (3,7,8) false),
    .plucker ⟨4,1,2,8,9⟩ (Bracket.fact (4,8,9) false),
    .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
    .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
    .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
    .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,3,6) true),
    .plucker ⟨5,1,4,6,7⟩ (Bracket.fact (5,4,6) true),
    .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
    .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false)]
  | 13 => [
    .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
    .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
    .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
    .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
    .plucker ⟨3,1,2,7,8⟩ (Bracket.fact (3,7,8) false),
    .plucker ⟨4,1,2,8,9⟩ (Bracket.fact (4,8,9) false),
    .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
    .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
    .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
    .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
    .plucker ⟨6,0,5,7,8⟩ (Bracket.fact (6,7,8) true),
    .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false)]
  | 14 => [
    .plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,4,5) false),
    .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
    .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
    .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
    .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
    .plucker ⟨3,1,2,7,8⟩ (Bracket.fact (3,7,8) false),
    .plucker ⟨4,1,2,8,9⟩ (Bracket.fact (4,8,9) false),
    .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,3,6) true),
    .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
    .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
    .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
    .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
    .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
    .plucker ⟨6,0,5,7,8⟩ (Bracket.fact (6,7,8) true),
    .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
    .capacity ⟨(3,6,7),[5],8,Bracket.fact (3,6,8) false⟩,
    .plucker ⟨3,1,5,6,8⟩ (Bracket.fact (3,5,8) false),
    .plucker ⟨6,0,1,3,8⟩ (Bracket.fact (6,0,3) true),
    .plucker ⟨8,0,1,3,6⟩ (Bracket.fact (8,0,3) true)]
  | 15 => [
    .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,3,6) true),
    .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,3,8) true),
    .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
    .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
    .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
    .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
    .plucker ⟨3,0,1,7,8⟩ (Bracket.fact (3,7,8) false),
    .plucker ⟨4,1,2,8,9⟩ (Bracket.fact (4,8,9) false),
    .plucker ⟨5,0,1,3,8⟩ (Bracket.fact (5,3,8) true),
    .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
    .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
    .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
    .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
    .plucker ⟨6,0,5,7,8⟩ (Bracket.fact (6,7,8) true),
    .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
    .mesh (0,1,3,8,6,5) true,
    .mesh (0,3,1,8,5,6) false,
    .mesh (1,0,3,5,6,8) false,
    .mesh (1,3,0,5,8,6) true,
    .mesh (3,0,1,6,5,8) true,
    .mesh (3,1,0,6,8,5) false,
    .mesh (0,3,9,8,5,6) false,
    .mesh (0,9,3,8,6,5) true,
    .mesh (3,0,9,6,5,8) true,
    .mesh (3,9,0,6,8,5) false,
    .mesh (9,0,3,5,6,8) false,
    .mesh (9,3,0,5,8,6) true,
    .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) true)]
  | 16 => [
    .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
    .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
    .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
    .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
    .plucker ⟨3,0,1,2,8⟩ (Bracket.fact (3,0,8) false),
    .plucker ⟨3,0,4,7,8⟩ (Bracket.fact (3,7,8) false),
    .plucker ⟨3,1,2,5,8⟩ (Bracket.fact (3,5,8) false),
    .plucker ⟨3,1,2,6,8⟩ (Bracket.fact (3,6,8) false),
    .plucker ⟨4,1,3,8,9⟩ (Bracket.fact (4,8,9) false),
    .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
    .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
    .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
    .plucker ⟨6,0,1,3,8⟩ (Bracket.fact (6,0,3) true),
    .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
    .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true),
    .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false)]
  | 17 => [
    .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
    .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
    .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
    .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
    .plucker ⟨3,0,2,8,9⟩ (Bracket.fact (3,0,8) false),
    .plucker ⟨3,0,4,7,8⟩ (Bracket.fact (3,7,8) false),
    .plucker ⟨3,1,2,8,9⟩ (Bracket.fact (3,1,8) false),
    .plucker ⟨3,1,4,5,8⟩ (Bracket.fact (3,5,8) false),
    .plucker ⟨3,1,4,6,8⟩ (Bracket.fact (3,6,8) false),
    .plucker ⟨4,1,3,8,9⟩ (Bracket.fact (4,8,9) false),
    .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
    .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
    .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
    .plucker ⟨6,0,1,3,8⟩ (Bracket.fact (6,0,3) true),
    .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
    .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true),
    .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
    .plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,7,9) false)]
  | 18 => [
    .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
    .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
    .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
    .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
    .plucker ⟨3,2,4,7,8⟩ (Bracket.fact (3,7,8) false),
    .plucker ⟨4,0,1,7,8⟩ (Bracket.fact (4,0,8) true),
    .plucker ⟨4,0,2,7,8⟩ (Bracket.fact (4,2,8) true),
    .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) false),
    .plucker ⟨4,1,2,5,8⟩ (Bracket.fact (4,5,8) true),
    .plucker ⟨4,1,2,6,8⟩ (Bracket.fact (4,6,8) true),
    .plucker ⟨5,0,1,4,8⟩ (Bracket.fact (5,0,4) false),
    .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
    .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
    .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
    .plucker ⟨5,0,2,4,6⟩ (Bracket.fact (5,4,6) true),
    .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
    .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
    .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
    .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true),
    .plucker ⟨8,0,2,4,9⟩ (Bracket.fact (8,2,9) false)]
  | 19 => [
    .capacity ⟨(0,2,8),[5,6],7,Bracket.fact (2,8,7) false⟩,
    .plucker ⟨0,1,6,8,9⟩ (Bracket.fact (0,6,9) true),
    .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
    .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
    .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
    .plucker ⟨3,2,4,7,8⟩ (Bracket.fact (3,7,8) false),
    .plucker ⟨4,1,3,8,9⟩ (Bracket.fact (4,8,9) false),
    .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
    .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
    .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
    .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
    .capacity ⟨(0,5,9),[6],8,Bracket.fact (5,9,8) false⟩,
    .plucker ⟨8,0,5,6,9⟩ (Bracket.fact (8,6,9) false)]
  | 20 => [
    .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,5) false),
    .plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,4,5) false),
    .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
    .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
    .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
    .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
    .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
    .plucker ⟨3,2,4,7,8⟩ (Bracket.fact (3,7,8) false),
    .plucker ⟨4,1,3,8,9⟩ (Bracket.fact (4,8,9) false),
    .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,3,6) true),
    .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
    .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
    .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
    .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
    .plucker ⟨7,0,2,5,8⟩ (Bracket.fact (7,5,8) false),
    .capacity ⟨(2,6,7),[5],8,Bracket.fact (6,7,8) true⟩]
  | 21 => [
    .plucker ⟨0,1,3,8,9⟩ (Bracket.fact (0,3,9) true),
    .plucker ⟨0,1,4,8,9⟩ (Bracket.fact (0,4,9) true),
    .plucker ⟨0,1,5,8,9⟩ (Bracket.fact (0,5,9) true),
    .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
    .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) false),
    .plucker ⟨2,0,3,7,8⟩ (Bracket.fact (2,7,8) true),
    .plucker ⟨2,0,3,7,9⟩ (Bracket.fact (2,7,9) true),
    .plucker ⟨3,0,4,7,9⟩ (Bracket.fact (3,7,9) false),
    .plucker ⟨4,0,1,2,9⟩ (Bracket.fact (4,2,9) false),
    .plucker ⟨4,0,1,7,9⟩ (Bracket.fact (4,7,9) false),
    .plucker ⟨4,0,1,8,9⟩ (Bracket.fact (4,8,9) true),
    .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
    .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
    .plucker ⟨8,0,1,2,9⟩ (Bracket.fact (8,2,9) false),
    .plucker ⟨8,0,1,3,9⟩ (Bracket.fact (8,3,9) false),
    .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,5,9) false),
    .plucker ⟨8,0,1,7,9⟩ (Bracket.fact (8,7,9) false),
    .plucker ⟨9,0,1,4,5⟩ (Bracket.fact (9,4,5) false),
    .plucker ⟨9,0,2,3,5⟩ (Bracket.fact (9,3,5) false),
    .plucker ⟨9,0,2,5,7⟩ (Bracket.fact (9,5,7) true),
    .capacity ⟨(0,1,8),[9],6,Bracket.fact (8,0,6) true⟩,
    .plucker ⟨0,1,6,8,9⟩ (Bracket.fact (0,6,9) true),
    .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
    .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false),
    .plucker ⟨9,0,1,4,6⟩ (Bracket.fact (9,4,6) false),
    .plucker ⟨9,0,2,3,6⟩ (Bracket.fact (9,3,6) false)]
  | _ => []

def updates : ℕ → List BoxUpdate
  | 0 => [⟨(0,1,7),8,(347/440),[5,6]⟩, ⟨(0,2,8),11,(279/880),[7]⟩]
  | 1 => [⟨(0,2,6),7,(279/880),[5]⟩, ⟨(0,1,8),10,(347/440),[5,6]⟩]
  | 2 => [⟨(0,2,6),7,(279/880),[5]⟩, ⟨(0,1,8),10,(279/880),[6]⟩, ⟨(0,2,8),11,(279/880),[5]⟩, ⟨(0,1,9),12,(279/880),[6]⟩]
  | 3 => [⟨(0,2,6),7,(279/880),[5]⟩, ⟨(0,1,8),10,(279/880),[6]⟩, ⟨(0,2,8),11,(279/880),[5]⟩]
  | 4 => [⟨(0,2,6),7,(279/880),[5]⟩, ⟨(0,2,8),11,(347/440),[5,6]⟩]
  | 5 => [⟨(0,2,6),7,(279/880),[5]⟩, ⟨(0,2,7),9,(279/880),[5]⟩, ⟨(0,2,8),11,(279/880),[5]⟩]
  | 6 => [⟨(0,1,8),10,(347/440),[5,6]⟩, ⟨(0,1,9),12,(279/880),[6]⟩]
  | 7 => [⟨(0,1,8),10,(347/440),[5,6]⟩]
  | 8 => [⟨(0,1,8),10,(279/880),[6]⟩, ⟨(0,2,8),11,(279/880),[5]⟩, ⟨(0,1,9),12,(279/880),[6]⟩]
  | 9 => [⟨(0,1,7),0,(823/1000),[5,6,8]⟩, ⟨(0,1,7),8,(823/880),[5,6,8]⟩, ⟨(0,1,8),10,(279/880),[6]⟩, ⟨(0,2,8),11,(279/880),[5]⟩]
  | 11 => [⟨(0,1,8),10,(279/880),[6]⟩, ⟨(0,2,8),11,(279/880),[5]⟩]
  | 12 => [⟨(0,1,8),10,(279/880),[6]⟩, ⟨(0,2,8),11,(279/880),[5]⟩]
  | 14 => [⟨(0,1,8),10,(279/880),[6]⟩, ⟨(0,2,8),11,(279/880),[5]⟩]
  | 15 => [⟨(0,1,3),0,(823/1000),[5,6,8]⟩, ⟨(0,1,8),10,(279/880),[6]⟩, ⟨(0,2,8),11,(279/880),[5]⟩]
  | 16 => [⟨(0,1,8),10,(279/880),[6]⟩, ⟨(0,2,8),11,(279/880),[5]⟩]
  | 17 => [⟨(0,1,8),10,(279/880),[6]⟩, ⟨(0,2,8),11,(279/880),[5]⟩]
  | 18 => [⟨(0,1,8),10,(279/880),[6]⟩, ⟨(0,2,8),11,(279/880),[5]⟩]
  | 19 => [⟨(0,2,8),11,(347/440),[5,6]⟩]
  | 20 => [⟨(0,2,7),9,(279/880),[5]⟩, ⟨(0,2,8),11,(279/880),[5]⟩]
  | 21 => [⟨(0,1,8),10,(279/880),[9]⟩, ⟨(0,2,9),13,(347/440),[5,6]⟩]
  | _ => []

def meshClosure : ℕ → Option (MeshLabels × Bool)
  | 10 => some ((0,2,9,8,5,6),false)
  | 13 => some ((0,7,9,8,5,6),false)
  | _ => none

end Heilbronn.Ten.OneCorner.TwoLowerBothSides
