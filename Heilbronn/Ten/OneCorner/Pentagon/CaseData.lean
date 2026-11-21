module

public import Heilbronn.Ten.OneCorner.Pentagon.CaseTypes
public import Heilbronn.Ten.OneCorner.Pentagon.Tables

/-! The literal orientation tree, step lists and terminal cases of the pentagon proof. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.Pentagon

open Cover SignTrace


def rootTree : Fin 9 → Cover.Tree Split := ![
  .node ⟨(0,5,8), by decide⟩ [
    .node ⟨(0,5,9), by decide⟩ [
      .closed 0,
      .closed 1],
    .closed 2],
  .node ⟨(0,5,8), by decide⟩ [
    .closed 3,
    .node ⟨(0,6,8), by decide⟩ [
      .node ⟨(0,6,9), by decide⟩ [
        .node ⟨(5,7,8), by decide⟩ [
          .closed 4,
          .closed 5],
        .closed 6],
      .closed 7]],
  .closed 8,
  .closed 9,
  .node ⟨(0,5,8), by decide⟩ [
    .closed 10,
    .closed 11],
  .node ⟨(0,5,8), by decide⟩ [
    .closed 12,
    .node ⟨(0,5,9), by decide⟩ [
      .closed 13,
      .closed 14]],
  .node ⟨(0,5,8), by decide⟩ [
    .closed 15,
    .node ⟨(0,5,9), by decide⟩ [
      .node ⟨(3,5,9), by decide⟩ [
        .closed 16,
        .node ⟨(1,3,8), by decide⟩ [
          .node ⟨(0,6,8), by decide⟩ [
            .node ⟨(0,7,9), by decide⟩ [
              .closed 17,
              .node ⟨(5,7,8), by decide⟩ [
                .closed 18,
                .node ⟨(5,6,9), by decide⟩ [
                  .closed 19,
                  .closed 20]]],
            .closed 21],
          .closed 22]],
      .closed 23]],
  .node ⟨(0,5,8), by decide⟩ [
    .closed 24,
    .node ⟨(0,5,9), by decide⟩ [
      .node ⟨(4,5,8), by decide⟩ [
        .node ⟨(3,5,9), by decide⟩ [
          .closed 25,
          .node ⟨(1,3,8), by decide⟩ [
            .node ⟨(2,4,9), by decide⟩ [
              .node ⟨(0,6,8), by decide⟩ [
                .closed 26,
                .closed 27],
              .node ⟨(0,6,8), by decide⟩ [
                .node ⟨(0,7,9), by decide⟩ [
                  .closed 28,
                  .node ⟨(5,7,8), by decide⟩ [
                    .node ⟨(5,6,9), by decide⟩ [
                      .closed 29,
                      .closed 30],
                    .closed 31]],
                .closed 32]],
            .node ⟨(2,4,9), by decide⟩ [
              .closed 33,
              .node ⟨(0,6,8), by decide⟩ [
                .node ⟨(0,7,9), by decide⟩ [
                  .closed 34,
                  .closed 35],
                .closed 36]]]],
        .closed 37],
      .closed 38]],
  .node ⟨(0,5,8), by decide⟩ [
    .closed 39,
    .node ⟨(0,5,9), by decide⟩ [
      .closed 40,
      .closed 41]]]

def printedBaseSigns : List SFact := [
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
  Bracket.fact (0,1,5) false,
  Bracket.fact (0,1,6) false,
  Bracket.fact (0,1,7) false,
  Bracket.fact (0,2,5) true,
  Bracket.fact (0,2,6) true,
  Bracket.fact (0,2,7) true,
  Bracket.fact (0,5,6) true,
  Bracket.fact (0,5,7) false,
  Bracket.fact (0,6,7) false,
  Bracket.fact (1,2,5) false,
  Bracket.fact (1,2,6) false,
  Bracket.fact (1,2,7) false,
  Bracket.fact (1,5,6) false,
  Bracket.fact (1,5,7) false,
  Bracket.fact (1,6,7) true,
  Bracket.fact (2,5,6) true,
  Bracket.fact (2,5,7) true,
  Bracket.fact (2,6,7) true,
  Bracket.fact (5,6,7) true,
  Bracket.fact (1,3,5) false,
  Bracket.fact (1,4,5) false,
  Bracket.fact (2,3,5) true,
  Bracket.fact (2,4,5) true,
  Bracket.fact (3,4,5) true,
  Bracket.fact (1,3,6) false,
  Bracket.fact (1,4,6) false,
  Bracket.fact (2,3,6) true,
  Bracket.fact (2,4,6) true,
  Bracket.fact (3,4,6) true,
  Bracket.fact (1,3,7) false,
  Bracket.fact (1,4,7) false,
  Bracket.fact (2,3,7) true,
  Bracket.fact (2,4,7) true,
  Bracket.fact (3,4,7) true,
  Bracket.fact (0,1,8) false,
  Bracket.fact (0,2,8) true,
  Bracket.fact (1,2,8) true,
  Bracket.fact (1,4,8) false,
  Bracket.fact (2,3,8) true,
  Bracket.fact (3,4,8) true,
  Bracket.fact (0,1,9) false,
  Bracket.fact (0,2,9) true,
  Bracket.fact (1,2,9) true,
  Bracket.fact (1,4,9) false,
  Bracket.fact (2,3,9) true,
  Bracket.fact (3,4,9) true,
  Bracket.fact (0,3,6) true,
  Bracket.fact (0,4,7) false,
  Bracket.fact (0,4,5) false,
  Bracket.fact (1,8,9) false,
  Bracket.fact (6,7,8) true,
  Bracket.fact (6,7,9) true,
  Bracket.fact (1,5,8) true,
  Bracket.fact (2,5,8) false,
  Bracket.fact (1,5,9) true,
  Bracket.fact (2,5,9) false,
  Bracket.fact (1,6,8) true,
  Bracket.fact (2,6,8) false,
  Bracket.fact (1,6,9) true,
  Bracket.fact (2,6,9) false,
  Bracket.fact (1,7,8) true,
  Bracket.fact (2,7,8) false,
  Bracket.fact (1,7,9) true,
  Bracket.fact (2,7,9) false]

def meshPattern : List (Bracket × Bool) := [
  ((0,1,2),false),
  ((0,1,3),false),
  ((0,1,4),false),
  ((0,1,5),false),
  ((0,2,3),true),
  ((0,2,4),true),
  ((0,2,5),true),
  ((0,3,4),true),
  ((0,3,5),false),
  ((0,4,5),false),
  ((1,2,3),false),
  ((1,2,4),false),
  ((1,2,5),false),
  ((1,3,4),false),
  ((1,3,5),false),
  ((1,4,5),true),
  ((2,3,4),true),
  ((2,3,5),true),
  ((2,4,5),true),
  ((3,4,5),true)]

def pathFacts : ℕ → Option (List SFact)
  | 0 => some [Bracket.fact (0,8,9) true,Bracket.fact (2,8,9) true,Bracket.fact (3,8,9) false,Bracket.fact (4,8,9) false,Bracket.fact (1,8,9) false,Bracket.fact (0,5,8) false,Bracket.fact (0,5,9) false] -- R1mm
  | 1 => some [Bracket.fact (0,8,9) true,Bracket.fact (2,8,9) true,Bracket.fact (3,8,9) false,Bracket.fact (4,8,9) false,Bracket.fact (1,8,9) false,Bracket.fact (0,5,8) false,Bracket.fact (0,5,9) true] -- R1mp
  | 2 => some [Bracket.fact (0,8,9) true,Bracket.fact (2,8,9) true,Bracket.fact (3,8,9) false,Bracket.fact (4,8,9) false,Bracket.fact (1,8,9) false,Bracket.fact (0,5,8) true] -- R1p
  | 3 => some [Bracket.fact (0,8,9) true,Bracket.fact (2,8,9) true,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) false,Bracket.fact (1,8,9) false,Bracket.fact (0,5,8) false] -- R2m
  | 4 => some [Bracket.fact (0,8,9) true,Bracket.fact (2,8,9) true,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) false,Bracket.fact (1,8,9) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (5,7,8) false] -- R2pmmm
  | 5 => some [Bracket.fact (0,8,9) true,Bracket.fact (2,8,9) true,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) false,Bracket.fact (1,8,9) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false,Bracket.fact (5,7,8) true] -- R2pmmp
  | 6 => some [Bracket.fact (0,8,9) true,Bracket.fact (2,8,9) true,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) false,Bracket.fact (1,8,9) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true] -- R2pmp
  | 7 => some [Bracket.fact (0,8,9) true,Bracket.fact (2,8,9) true,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) false,Bracket.fact (1,8,9) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) true] -- R2pp
  | 8 => some [Bracket.fact (0,8,9) true,Bracket.fact (2,8,9) true,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) true,Bracket.fact (1,8,9) false] -- R3
  | 9 => some [Bracket.fact (0,8,9) false,Bracket.fact (2,8,9) true,Bracket.fact (3,8,9) false,Bracket.fact (4,8,9) false,Bracket.fact (1,8,9) false] -- R4
  | 10 => some [Bracket.fact (0,8,9) false,Bracket.fact (2,8,9) true,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) false,Bracket.fact (1,8,9) false,Bracket.fact (0,5,8) false] -- R5m
  | 11 => some [Bracket.fact (0,8,9) false,Bracket.fact (2,8,9) true,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) false,Bracket.fact (1,8,9) false,Bracket.fact (0,5,8) true] -- R5p
  | 12 => some [Bracket.fact (0,8,9) false,Bracket.fact (2,8,9) true,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) true,Bracket.fact (1,8,9) false,Bracket.fact (0,5,8) false] -- R6m
  | 13 => some [Bracket.fact (0,8,9) false,Bracket.fact (2,8,9) true,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) true,Bracket.fact (1,8,9) false,Bracket.fact (0,5,8) true,Bracket.fact (0,5,9) false] -- R6pm
  | 14 => some [Bracket.fact (0,8,9) false,Bracket.fact (2,8,9) true,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) true,Bracket.fact (1,8,9) false,Bracket.fact (0,5,8) true,Bracket.fact (0,5,9) true] -- R6pp
  | 15 => some [Bracket.fact (0,8,9) false,Bracket.fact (2,8,9) false,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) false,Bracket.fact (1,8,9) false,Bracket.fact (0,5,8) false] -- R7m
  | 16 => some [Bracket.fact (0,8,9) false,Bracket.fact (2,8,9) false,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) false,Bracket.fact (1,8,9) false,Bracket.fact (0,5,8) true,Bracket.fact (0,5,9) false,Bracket.fact (3,5,9) false] -- R7pmm
  | 17 => some [Bracket.fact (0,8,9) false,Bracket.fact (2,8,9) false,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) false,Bracket.fact (1,8,9) false,Bracket.fact (0,5,8) true,Bracket.fact (0,5,9) false,Bracket.fact (3,5,9) true,Bracket.fact (1,3,8) false,Bracket.fact (0,6,8) false,Bracket.fact (0,7,9) false] -- R7pmpmmm
  | 18 => some [Bracket.fact (0,8,9) false,Bracket.fact (2,8,9) false,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) false,Bracket.fact (1,8,9) false,Bracket.fact (0,5,8) true,Bracket.fact (0,5,9) false,Bracket.fact (3,5,9) true,Bracket.fact (1,3,8) false,Bracket.fact (0,6,8) false,Bracket.fact (0,7,9) true,Bracket.fact (5,7,8) false] -- R7pmpmmpm
  | 19 => some [Bracket.fact (0,8,9) false,Bracket.fact (2,8,9) false,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) false,Bracket.fact (1,8,9) false,Bracket.fact (0,5,8) true,Bracket.fact (0,5,9) false,Bracket.fact (3,5,9) true,Bracket.fact (1,3,8) false,Bracket.fact (0,6,8) false,Bracket.fact (0,7,9) true,Bracket.fact (5,7,8) true,Bracket.fact (5,6,9) false] -- R7pmpmmppm
  | 20 => some [Bracket.fact (0,8,9) false,Bracket.fact (2,8,9) false,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) false,Bracket.fact (1,8,9) false,Bracket.fact (0,5,8) true,Bracket.fact (0,5,9) false,Bracket.fact (3,5,9) true,Bracket.fact (1,3,8) false,Bracket.fact (0,6,8) false,Bracket.fact (0,7,9) true,Bracket.fact (5,7,8) true,Bracket.fact (5,6,9) true] -- R7pmpmmppp
  | 21 => some [Bracket.fact (0,8,9) false,Bracket.fact (2,8,9) false,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) false,Bracket.fact (1,8,9) false,Bracket.fact (0,5,8) true,Bracket.fact (0,5,9) false,Bracket.fact (3,5,9) true,Bracket.fact (1,3,8) false,Bracket.fact (0,6,8) true] -- R7pmpmp
  | 22 => some [Bracket.fact (0,8,9) false,Bracket.fact (2,8,9) false,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) false,Bracket.fact (1,8,9) false,Bracket.fact (0,5,8) true,Bracket.fact (0,5,9) false,Bracket.fact (3,5,9) true,Bracket.fact (1,3,8) true] -- R7pmpp
  | 23 => some [Bracket.fact (0,8,9) false,Bracket.fact (2,8,9) false,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) false,Bracket.fact (1,8,9) false,Bracket.fact (0,5,8) true,Bracket.fact (0,5,9) true] -- R7pp
  | 24 => some [Bracket.fact (0,8,9) false,Bracket.fact (2,8,9) false,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) true,Bracket.fact (1,8,9) false,Bracket.fact (0,5,8) false] -- R8m
  | 25 => some [Bracket.fact (0,8,9) false,Bracket.fact (2,8,9) false,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) true,Bracket.fact (1,8,9) false,Bracket.fact (0,5,8) true,Bracket.fact (0,5,9) false,Bracket.fact (4,5,8) false,Bracket.fact (3,5,9) false] -- R8pmmm
  | 26 => some [Bracket.fact (0,8,9) false,Bracket.fact (2,8,9) false,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) true,Bracket.fact (1,8,9) false,Bracket.fact (0,5,8) true,Bracket.fact (0,5,9) false,Bracket.fact (4,5,8) false,Bracket.fact (3,5,9) true,Bracket.fact (1,3,8) false,Bracket.fact (2,4,9) false,Bracket.fact (0,6,8) false] -- R8pmmpmmm
  | 27 => some [Bracket.fact (0,8,9) false,Bracket.fact (2,8,9) false,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) true,Bracket.fact (1,8,9) false,Bracket.fact (0,5,8) true,Bracket.fact (0,5,9) false,Bracket.fact (4,5,8) false,Bracket.fact (3,5,9) true,Bracket.fact (1,3,8) false,Bracket.fact (2,4,9) false,Bracket.fact (0,6,8) true] -- R8pmmpmmp
  | 28 => some [Bracket.fact (0,8,9) false,Bracket.fact (2,8,9) false,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) true,Bracket.fact (1,8,9) false,Bracket.fact (0,5,8) true,Bracket.fact (0,5,9) false,Bracket.fact (4,5,8) false,Bracket.fact (3,5,9) true,Bracket.fact (1,3,8) false,Bracket.fact (2,4,9) true,Bracket.fact (0,6,8) false,Bracket.fact (0,7,9) false] -- R8pmmpmpmm
  | 29 => some [Bracket.fact (0,8,9) false,Bracket.fact (2,8,9) false,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) true,Bracket.fact (1,8,9) false,Bracket.fact (0,5,8) true,Bracket.fact (0,5,9) false,Bracket.fact (4,5,8) false,Bracket.fact (3,5,9) true,Bracket.fact (1,3,8) false,Bracket.fact (2,4,9) true,Bracket.fact (0,6,8) false,Bracket.fact (0,7,9) true,Bracket.fact (5,7,8) false,Bracket.fact (5,6,9) false] -- R8pmmpmpmpmm
  | 30 => some [Bracket.fact (0,8,9) false,Bracket.fact (2,8,9) false,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) true,Bracket.fact (1,8,9) false,Bracket.fact (0,5,8) true,Bracket.fact (0,5,9) false,Bracket.fact (4,5,8) false,Bracket.fact (3,5,9) true,Bracket.fact (1,3,8) false,Bracket.fact (2,4,9) true,Bracket.fact (0,6,8) false,Bracket.fact (0,7,9) true,Bracket.fact (5,7,8) false,Bracket.fact (5,6,9) true] -- R8pmmpmpmpmp
  | 31 => some [Bracket.fact (0,8,9) false,Bracket.fact (2,8,9) false,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) true,Bracket.fact (1,8,9) false,Bracket.fact (0,5,8) true,Bracket.fact (0,5,9) false,Bracket.fact (4,5,8) false,Bracket.fact (3,5,9) true,Bracket.fact (1,3,8) false,Bracket.fact (2,4,9) true,Bracket.fact (0,6,8) false,Bracket.fact (0,7,9) true,Bracket.fact (5,7,8) true] -- R8pmmpmpmpp
  | 32 => some [Bracket.fact (0,8,9) false,Bracket.fact (2,8,9) false,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) true,Bracket.fact (1,8,9) false,Bracket.fact (0,5,8) true,Bracket.fact (0,5,9) false,Bracket.fact (4,5,8) false,Bracket.fact (3,5,9) true,Bracket.fact (1,3,8) false,Bracket.fact (2,4,9) true,Bracket.fact (0,6,8) true] -- R8pmmpmpp
  | 33 => some [Bracket.fact (0,8,9) false,Bracket.fact (2,8,9) false,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) true,Bracket.fact (1,8,9) false,Bracket.fact (0,5,8) true,Bracket.fact (0,5,9) false,Bracket.fact (4,5,8) false,Bracket.fact (3,5,9) true,Bracket.fact (1,3,8) true,Bracket.fact (2,4,9) false] -- R8pmmppm
  | 34 => some [Bracket.fact (0,8,9) false,Bracket.fact (2,8,9) false,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) true,Bracket.fact (1,8,9) false,Bracket.fact (0,5,8) true,Bracket.fact (0,5,9) false,Bracket.fact (4,5,8) false,Bracket.fact (3,5,9) true,Bracket.fact (1,3,8) true,Bracket.fact (2,4,9) true,Bracket.fact (0,6,8) false,Bracket.fact (0,7,9) false] -- R8pmmpppmm
  | 35 => some [Bracket.fact (0,8,9) false,Bracket.fact (2,8,9) false,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) true,Bracket.fact (1,8,9) false,Bracket.fact (0,5,8) true,Bracket.fact (0,5,9) false,Bracket.fact (4,5,8) false,Bracket.fact (3,5,9) true,Bracket.fact (1,3,8) true,Bracket.fact (2,4,9) true,Bracket.fact (0,6,8) false,Bracket.fact (0,7,9) true] -- R8pmmpppmp
  | 36 => some [Bracket.fact (0,8,9) false,Bracket.fact (2,8,9) false,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) true,Bracket.fact (1,8,9) false,Bracket.fact (0,5,8) true,Bracket.fact (0,5,9) false,Bracket.fact (4,5,8) false,Bracket.fact (3,5,9) true,Bracket.fact (1,3,8) true,Bracket.fact (2,4,9) true,Bracket.fact (0,6,8) true] -- R8pmmpppp
  | 37 => some [Bracket.fact (0,8,9) false,Bracket.fact (2,8,9) false,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) true,Bracket.fact (1,8,9) false,Bracket.fact (0,5,8) true,Bracket.fact (0,5,9) false,Bracket.fact (4,5,8) true] -- R8pmp
  | 38 => some [Bracket.fact (0,8,9) false,Bracket.fact (2,8,9) false,Bracket.fact (3,8,9) true,Bracket.fact (4,8,9) true,Bracket.fact (1,8,9) false,Bracket.fact (0,5,8) true,Bracket.fact (0,5,9) true] -- R8pp
  | 39 => some [Bracket.fact (0,8,9) false,Bracket.fact (2,8,9) false,Bracket.fact (3,8,9) false,Bracket.fact (4,8,9) true,Bracket.fact (1,8,9) false,Bracket.fact (0,5,8) false] -- R9m
  | 40 => some [Bracket.fact (0,8,9) false,Bracket.fact (2,8,9) false,Bracket.fact (3,8,9) false,Bracket.fact (4,8,9) true,Bracket.fact (1,8,9) false,Bracket.fact (0,5,8) true,Bracket.fact (0,5,9) false] -- R9pm
  | 41 => some [Bracket.fact (0,8,9) false,Bracket.fact (2,8,9) false,Bracket.fact (3,8,9) false,Bracket.fact (4,8,9) true,Bracket.fact (1,8,9) false,Bracket.fact (0,5,8) true,Bracket.fact (0,5,9) true] -- R9pp
  | _ => none

def trace : ℕ → List Derivation
  | 0 => [ -- R1mm
    .implication (0,6,8) false .ray,
    .implication (5,7,8) true .beyond,
    .implication (0,4,8) false .cluster,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (0,4,9) false .cluster,
    .implication (1,3,8) false .ear,
    .implication (1,3,9) false .ear,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,8),4,8,false⟩,
    .via ⟨5,(0,1,9),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,5),4,8,false⟩,
    .via ⟨6,(0,1,5),4,9,false⟩]
  | 1 => [ -- R1mp
    .implication (0,6,8) false .ray,
    .implication (5,7,8) true .beyond,
    .implication (0,7,9) true .ray,
    .implication (5,6,9) false .beyond,
    .implication (1,3,8) false .ear,
    .implication (1,3,9) false .ear,
    .implication (0,4,8) false .cluster,
    .implication (0,3,8) false .cluster,
    .implication (0,3,9) true .cluster,
    .mesh (0,1,8,9,6,5) true,
    .via ⟨5,(0,1,8),3,8,false⟩,
    .via ⟨5,(0,2,9),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,3),3,8,false⟩,
    .via ⟨7,(0,2,5),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,8),4,8,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,5),4,8,false⟩,
    .via ⟨7,(0,2,5),8,9,true⟩,
    .via ⟨5,(0,6,8),3,6,true⟩]
  | 2 => [ -- R1p
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (1,3,8) false .ear,
    .implication (1,3,9) false .ear,
    .implication (0,3,8) true .cluster,
    .via ⟨9,(0,1,8),0,3,true⟩,
    .via ⟨5,(0,2,8),0,9,false⟩,
    .via ⟨7,(0,2,5),0,9,false⟩,
    .via ⟨5,(0,2,8),3,8,true⟩,
    .via ⟨5,(0,2,8),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨7,(0,2,5),3,8,true⟩,
    .via ⟨7,(0,2,5),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,5),5,9,true⟩,
    .via ⟨5,(0,2,8),8,9,true⟩,
    .via ⟨7,(0,2,5),8,9,true⟩]
  | 3 => [ -- R2m
    .implication (0,6,8) false .ray,
    .implication (5,7,8) true .beyond,
    .implication (0,4,8) false .cluster,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,8),4,8,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,5),4,8,false⟩]
  | 4 => [ -- R2pmmm
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,3,8) true .cluster,
    .via ⟨9,(0,1,8),0,3,true⟩,
    .via ⟨5,(0,2,8),0,9,false⟩,
    .via ⟨7,(0,2,5),0,9,false⟩,
    .via ⟨5,(0,2,8),3,8,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨7,(0,2,5),3,8,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,5),5,9,true⟩,
    .via ⟨9,(0,1,8),5,7,false⟩,
    .via ⟨5,(0,2,8),8,9,true⟩,
    .via ⟨7,(0,2,5),8,9,true⟩,
    .via ⟨5,(0,2,9),3,9,true⟩,
    .via ⟨7,(0,2,5),3,9,true⟩]
  | 5 => [ -- R2pmmp
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,3,8) true .cluster,
    .via ⟨9,(0,1,8),0,3,true⟩,
    .via ⟨5,(0,2,8),0,9,false⟩,
    .via ⟨7,(0,2,5),0,9,false⟩,
    .via ⟨5,(0,2,8),3,8,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨7,(0,2,5),3,8,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,5),5,9,true⟩,
    .via ⟨5,(0,2,8),8,9,true⟩,
    .via ⟨7,(0,2,5),8,9,true⟩,
    .via ⟨5,(1,7,8),3,7,false⟩,
    .via ⟨5,(0,2,9),3,9,true⟩,
    .via ⟨7,(0,2,5),3,9,true⟩]
  | 6 => [ -- R2pmp
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,3,8) true .cluster,
    .via ⟨9,(0,1,8),0,3,true⟩,
    .via ⟨5,(0,2,8),0,9,false⟩,
    .via ⟨7,(0,2,5),0,9,false⟩,
    .via ⟨5,(0,2,8),3,8,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,2,9),3,8,true⟩,
    .via ⟨6,(0,2,9),3,9,true⟩,
    .via ⟨7,(0,2,5),3,8,true⟩,
    .via ⟨7,(0,2,6),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,5),5,9,true⟩,
    .via ⟨5,(0,2,8),8,9,true⟩,
    .via ⟨6,(0,2,9),8,9,true⟩,
    .via ⟨7,(0,2,5),8,9,true⟩,
    .via ⟨5,(0,2,9),3,9,true⟩,
    .mesh (0,2,9,5,7,6) false]
  | 7 => [ -- R2pp
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,3,8) true .cluster,
    .mesh (0,2,8,5,7,6) false,
    .via ⟨9,(0,1,8),0,3,true⟩,
    .via ⟨5,(0,2,8),0,9,false⟩,
    .via ⟨6,(0,2,8),0,9,false⟩,
    .via ⟨7,(0,2,5),0,9,false⟩,
    .via ⟨5,(0,2,8),3,8,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,2,8),3,8,true⟩,
    .via ⟨7,(0,2,5),3,8,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,5),5,9,true⟩,
    .via ⟨9,(0,1,8),5,7,false⟩,
    .via ⟨5,(0,2,8),8,9,true⟩,
    .via ⟨6,(0,2,8),8,9,true⟩,
    .via ⟨7,(0,2,5),8,9,true⟩,
    .via ⟨5,(0,2,9),3,9,true⟩,
    .via ⟨6,(0,2,9),3,9,true⟩,
    .via ⟨7,(0,2,5),3,9,true⟩,
    .mesh (0,2,9,5,7,6) false]
  | 8 => [ -- R3
    .implication (2,4,8) true .ear,
    .implication (2,4,9) true .ear,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨5,(0,2,4),8,9,true⟩,
    .via ⟨7,(0,2,4),8,9,true⟩]
  | 9 => [ -- R4
    .implication (1,3,8) false .ear,
    .implication (1,3,9) false .ear,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,3),8,9,false⟩]
  | 10 => [ -- R5m
    .implication (0,6,8) false .ray,
    .implication (5,7,8) true .beyond,
    .implication (0,4,8) false .cluster,
    .via ⟨9,(0,2,8),0,4,false⟩,
    .via ⟨5,(0,1,8),0,9,true⟩,
    .via ⟨6,(0,1,5),0,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,8),4,8,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,5),4,8,false⟩,
    .via ⟨7,(0,2,5),5,9,false⟩,
    .via ⟨5,(0,1,8),8,9,false⟩,
    .via ⟨6,(0,1,5),8,9,false⟩,
    .via ⟨5,(0,1,9),4,9,false⟩,
    .via ⟨6,(0,1,5),4,9,false⟩]
  | 11 => [ -- R5p
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,3,8) true .cluster,
    .via ⟨5,(0,2,8),3,8,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨7,(0,2,5),3,8,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩]
  | 12 => [ -- R6m
    .implication (0,6,8) false .ray,
    .implication (5,7,8) true .beyond,
    .implication (0,4,8) false .cluster,
    .implication (2,4,8) true .ear,
    .implication (2,4,9) true .ear,
    .via ⟨9,(0,2,8),0,4,false⟩,
    .via ⟨5,(0,1,8),0,9,true⟩,
    .via ⟨6,(0,1,5),0,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,8),4,8,false⟩,
    .via ⟨5,(0,1,8),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,5),4,8,false⟩,
    .via ⟨6,(0,1,5),4,9,false⟩,
    .via ⟨7,(0,2,5),5,9,false⟩,
    .via ⟨5,(0,1,8),8,9,false⟩,
    .via ⟨6,(0,1,5),8,9,false⟩]
  | 13 => [ -- R6pm
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (2,4,8) true .ear,
    .implication (2,4,9) true .ear,
    .implication (0,3,8) true .cluster,
    .implication (0,4,8) true .cluster,
    .implication (0,4,9) false .cluster,
    .mesh (0,2,8,9,7,5) false,
    .via ⟨5,(0,2,8),3,8,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨7,(0,2,5),3,8,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,2,4),4,8,true⟩,
    .via ⟨5,(0,1,9),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,5),4,9,false⟩,
    .via ⟨7,(0,2,4),4,8,true⟩,
    .via ⟨6,(0,1,5),8,9,false⟩,
    .via ⟨5,(1,7,8),3,7,false⟩,
    .via ⟨5,(0,7,8),4,7,false⟩]
  | 14 => [ -- R6pp
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,3,8) true .cluster,
    .implication (0,7,9) true .ray,
    .implication (5,6,9) false .beyond,
    .implication (0,3,9) true .cluster,
    .implication (2,4,8) true .ear,
    .implication (2,4,9) true .ear,
    .via ⟨5,(0,2,8),3,8,true⟩,
    .via ⟨5,(0,2,9),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨7,(0,2,5),3,8,true⟩,
    .via ⟨7,(0,2,5),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩]
  | 15 => [ -- R7m
    .implication (0,6,8) false .ray,
    .implication (5,7,8) true .beyond,
    .implication (2,4,8) false .ear,
    .implication (2,4,9) false .ear,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .implication (0,4,8) false .cluster,
    .via ⟨9,(2,3,4),0,4,false⟩,
    .via ⟨5,(0,1,8),0,9,true⟩,
    .via ⟨6,(0,1,5),0,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,2),4,8,false⟩,
    .via ⟨5,(0,1,2),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨5,(1,7,8),7,9,true⟩]
  | 16 => [ -- R7pmm
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,3,8) true .cluster,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (0,4,9) false .cluster,
    .implication (2,4,8) false .ear,
    .implication (2,4,9) false .ear,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .via ⟨8,(2,3,4),0,4,false⟩,
    .via ⟨5,(0,2,8),3,8,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨7,(0,2,5),3,8,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,2),4,8,false⟩,
    .via ⟨5,(0,1,2),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩]
  | 17 => [ -- R7pmpmmm
    .implication (1,3,9) false .containD,
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (2,4,8) false .ear,
    .implication (2,4,9) false .ear,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .implication (0,3,8) true .cluster,
    .implication (0,4,9) false .cluster,
    .implication (0,3,9) false .cluster,
    .mesh (0,1,9,5,6,7) true,
    .via ⟨8,(2,3,4),0,4,false⟩,
    .via ⟨5,(0,2,8),3,8,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,3),3,9,false⟩,
    .via ⟨7,(0,2,5),3,8,true⟩,
    .via ⟨7,(0,1,9),3,9,false⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,2),4,8,false⟩,
    .via ⟨5,(0,1,2),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩]
  | 18 => [ -- R7pmpmmpm
    .implication (1,3,9) false .containD,
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (2,4,8) false .ear,
    .implication (2,4,9) false .ear,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .implication (0,3,8) true .cluster,
    .implication (0,4,9) false .cluster,
    .implication (0,3,9) false .cluster,
    .via ⟨7,(0,2,9),0,3,false⟩,
    .via ⟨8,(2,3,4),0,4,false⟩,
    .via ⟨5,(0,2,8),3,8,true⟩,
    .via ⟨6,(0,1,3),3,7,false⟩,
    .via ⟨6,(0,1,3),3,9,false⟩,
    .via ⟨7,(0,2,5),3,8,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,2),4,8,false⟩,
    .via ⟨5,(0,1,2),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨5,(2,7,8),4,7,true⟩]
  | 19 => [ -- R7pmpmmppm
    .implication (1,3,9) false .containD,
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (2,4,8) false .ear,
    .implication (2,4,9) false .ear,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .implication (0,3,8) true .cluster,
    .implication (0,4,9) false .cluster,
    .implication (0,3,9) false .cluster,
    .via ⟨7,(0,2,9),0,3,false⟩,
    .via ⟨8,(2,3,4),0,4,false⟩,
    .via ⟨5,(0,2,8),3,8,true⟩,
    .via ⟨6,(0,1,3),3,7,false⟩,
    .via ⟨6,(0,1,3),3,9,false⟩,
    .via ⟨7,(0,2,5),3,8,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,2),4,8,false⟩,
    .via ⟨5,(0,1,2),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨5,(0,6,9),3,6,true⟩,
    .via ⟨5,(0,7,8),3,7,false⟩]
  | 20 => [ -- R7pmpmmppp
    .implication (1,3,9) false .containD,
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (2,4,8) false .ear,
    .implication (2,4,9) false .ear,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .implication (0,3,8) true .cluster,
    .implication (0,4,9) false .cluster,
    .implication (0,3,9) false .cluster,
    .via ⟨7,(0,2,9),0,3,false⟩,
    .via ⟨8,(2,3,4),0,4,false⟩,
    .via ⟨5,(0,2,8),3,8,true⟩,
    .via ⟨6,(0,1,3),3,7,false⟩,
    .via ⟨6,(0,1,3),3,9,false⟩,
    .via ⟨7,(0,2,5),3,8,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,2),4,8,false⟩,
    .via ⟨5,(0,1,2),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨5,(0,7,8),3,7,false⟩]
  | 21 => [ -- R7pmpmp
    .implication (1,3,9) false .containD,
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (2,4,8) false .ear,
    .implication (2,4,9) false .ear,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .implication (0,3,8) true .cluster,
    .implication (0,4,9) false .cluster,
    .implication (0,3,9) false .cluster,
    .mesh (0,2,8,5,7,6) false,
    .via ⟨8,(2,3,4),0,4,false⟩,
    .via ⟨5,(0,2,8),3,8,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,2,8),3,8,true⟩,
    .via ⟨6,(0,1,3),3,9,false⟩,
    .via ⟨7,(0,2,5),3,8,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,2),4,8,false⟩,
    .via ⟨5,(0,1,2),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩,
    .via ⟨6,(0,2,8),0,4,false⟩,
    .via ⟨5,(2,7,8),4,7,true⟩]
  | 22 => [ -- R7pmpp
    .implication (1,3,9) false .containD,
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (2,4,8) false .ear,
    .implication (2,4,9) false .ear,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .implication (0,3,8) true .cluster,
    .implication (0,4,9) false .cluster,
    .implication (0,3,9) false .cluster,
    .via ⟨8,(2,3,4),0,4,false⟩,
    .via ⟨5,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,3),3,9,false⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,2),4,8,false⟩,
    .via ⟨5,(0,1,2),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩]
  | 23 => [ -- R7pp
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,3,8) true .cluster,
    .implication (0,7,9) true .ray,
    .implication (5,6,9) false .beyond,
    .implication (0,3,9) true .cluster,
    .implication (2,4,8) false .ear,
    .implication (2,4,9) false .ear,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .via ⟨8,(2,3,4),0,4,false⟩,
    .via ⟨9,(0,3,8),0,4,false⟩,
    .via ⟨5,(0,2,8),3,8,true⟩,
    .via ⟨5,(0,2,9),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨7,(0,2,5),3,8,true⟩,
    .via ⟨7,(0,2,5),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,2),4,8,false⟩,
    .via ⟨5,(0,1,2),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,8,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,1,2),4,8,false⟩,
    .via ⟨7,(0,1,2),4,9,false⟩]
  | 24 => [ -- R8m
    .implication (0,6,8) false .ray,
    .implication (5,7,8) true .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .implication (0,4,8) false .cluster,
    .via ⟨9,(2,3,8),0,4,false⟩,
    .via ⟨5,(0,1,8),0,9,true⟩,
    .via ⟨6,(0,1,5),0,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,8),4,8,false⟩,
    .via ⟨5,(0,1,8),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,5),4,8,false⟩,
    .via ⟨6,(0,1,5),4,9,false⟩,
    .via ⟨5,(1,7,8),7,9,true⟩]
  | 25 => [ -- R8pmmm
    .implication (2,4,8) true .containF,
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .implication (0,3,8) true .cluster,
    .implication (0,4,8) true .cluster,
    .implication (0,4,9) false .cluster,
    .via ⟨5,(0,2,8),3,8,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨7,(0,2,5),3,8,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,9),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,5),4,9,false⟩,
    .via ⟨7,(0,2,4),4,8,true⟩]
  | 26 => [ -- R8pmmpmmm
    .implication (2,4,8) true .containF,
    .implication (1,3,9) false .containD,
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .implication (0,3,8) true .cluster,
    .implication (0,4,8) true .cluster,
    .implication (0,4,9) false .cluster,
    .implication (0,3,9) false .cluster,
    .via ⟨6,(0,1,8),0,4,true⟩,
    .via ⟨5,(0,2,8),3,8,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,3),3,9,false⟩,
    .via ⟨7,(0,2,5),3,8,true⟩,
    .via ⟨5,(0,2,4),4,6,true⟩,
    .via ⟨5,(0,1,2),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,2,4),4,8,true⟩,
    .via ⟨7,(0,1,2),4,9,false⟩]
  | 27 => [ -- R8pmmpmmp
    .implication (2,4,8) true .containF,
    .implication (1,3,9) false .containD,
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .implication (0,3,8) true .cluster,
    .implication (0,4,8) true .cluster,
    .implication (0,4,9) false .cluster,
    .implication (0,3,9) false .cluster,
    .mesh (0,2,8,5,7,6) false,
    .via ⟨5,(0,2,8),3,8,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,2,8),3,8,true⟩,
    .via ⟨6,(0,1,3),3,9,false⟩,
    .via ⟨7,(0,2,5),3,8,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,2),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,2,8),4,8,true⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,2,4),4,8,true⟩,
    .via ⟨7,(0,1,2),4,9,false⟩]
  | 28 => [ -- R8pmmpmpmm
    .implication (2,4,8) true .containF,
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,3,8) true .cluster,
    .implication (1,3,9) false .containD,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (0,4,9) false .cluster,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .mesh (0,1,9,5,6,7) true,
    .via ⟨5,(0,2,8),3,8,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨7,(0,2,5),3,8,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,9),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,5),4,9,false⟩,
    .via ⟨7,(0,1,9),4,9,false⟩]
  | 29 => [ -- R8pmmpmpmpmm
    .implication (2,4,8) true .containF,
    .implication (1,3,9) false .containD,
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .implication (0,3,8) true .cluster,
    .implication (0,4,8) true .cluster,
    .implication (0,4,9) false .cluster,
    .implication (0,3,9) false .cluster,
    .via ⟨7,(0,2,9),0,3,false⟩,
    .via ⟨6,(0,1,8),0,4,true⟩,
    .via ⟨5,(0,2,8),3,8,true⟩,
    .via ⟨6,(0,1,3),3,7,false⟩,
    .via ⟨6,(0,1,3),3,9,false⟩,
    .via ⟨7,(0,2,5),3,8,true⟩,
    .via ⟨5,(0,2,4),4,6,true⟩,
    .via ⟨5,(0,1,9),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,5),4,9,false⟩,
    .via ⟨7,(0,2,4),4,8,true⟩,
    .via ⟨5,(0,6,9),3,6,true⟩]
  | 30 => [ -- R8pmmpmpmpmp
    .implication (2,4,8) true .containF,
    .implication (1,3,9) false .containD,
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .implication (0,3,8) true .cluster,
    .implication (0,4,8) true .cluster,
    .implication (0,4,9) false .cluster,
    .implication (0,3,9) false .cluster,
    .via ⟨7,(0,2,9),0,3,false⟩,
    .via ⟨6,(0,1,8),0,4,true⟩,
    .via ⟨5,(0,2,8),3,8,true⟩,
    .via ⟨6,(0,1,3),3,7,false⟩,
    .via ⟨6,(0,1,3),3,9,false⟩,
    .via ⟨7,(0,2,5),3,8,true⟩,
    .via ⟨5,(0,2,4),4,6,true⟩,
    .via ⟨5,(0,1,9),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,5),4,9,false⟩,
    .via ⟨7,(0,2,4),4,8,true⟩]
  | 31 => [ -- R8pmmpmpmpp
    .implication (2,4,8) true .containF,
    .implication (1,3,9) false .containD,
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .implication (0,3,8) true .cluster,
    .implication (0,4,8) true .cluster,
    .implication (0,4,9) false .cluster,
    .implication (0,3,9) false .cluster,
    .via ⟨7,(0,2,9),0,3,false⟩,
    .via ⟨6,(0,1,8),0,4,true⟩,
    .via ⟨5,(0,2,8),3,8,true⟩,
    .via ⟨6,(0,1,3),3,7,false⟩,
    .via ⟨6,(0,1,3),3,9,false⟩,
    .via ⟨7,(0,2,5),3,8,true⟩,
    .via ⟨5,(0,2,4),4,6,true⟩,
    .via ⟨5,(0,1,9),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,5),4,9,false⟩,
    .via ⟨7,(0,2,4),4,8,true⟩,
    .via ⟨5,(0,7,8),3,7,false⟩,
    .via ⟨5,(0,7,8),4,7,false⟩]
  | 32 => [ -- R8pmmpmpp
    .implication (2,4,8) true .containF,
    .implication (1,3,9) false .containD,
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .implication (0,3,8) true .cluster,
    .implication (0,4,8) true .cluster,
    .implication (0,4,9) false .cluster,
    .implication (0,3,9) false .cluster,
    .mesh (0,2,8,5,7,6) false,
    .via ⟨5,(0,2,8),3,8,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,2,8),3,8,true⟩,
    .via ⟨6,(0,1,3),3,9,false⟩,
    .via ⟨7,(0,2,5),3,8,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,9),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,2,8),4,8,true⟩,
    .via ⟨6,(0,1,5),4,9,false⟩,
    .via ⟨7,(0,2,4),4,8,true⟩]
  | 33 => [ -- R8pmmppm
    .implication (2,4,8) true .containF,
    .implication (1,3,9) false .containD,
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .implication (0,3,8) true .cluster,
    .implication (0,4,8) true .cluster,
    .implication (0,4,9) false .cluster,
    .implication (0,3,9) false .cluster,
    .via ⟨5,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,3),3,9,false⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,2),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,2),4,9,false⟩,
    .via ⟨7,(0,2,4),4,8,true⟩,
    .via ⟨7,(0,1,2),4,9,false⟩]
  | 34 => [ -- R8pmmpppmm
    .implication (2,4,8) true .containF,
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,3,8) true .cluster,
    .implication (1,3,9) false .containD,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (0,4,9) false .cluster,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .mesh (0,1,9,5,6,7) true,
    .via ⟨5,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,9),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,5),4,9,false⟩,
    .via ⟨7,(0,1,9),4,9,false⟩]
  | 35 => [ -- R8pmmpppmp
    .implication (2,4,8) true .containF,
    .implication (1,3,9) false .containD,
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .implication (0,3,8) true .cluster,
    .implication (0,4,8) true .cluster,
    .implication (0,4,9) false .cluster,
    .implication (0,3,9) false .cluster,
    .via ⟨7,(0,2,9),0,3,false⟩,
    .via ⟨6,(0,1,8),0,4,true⟩,
    .via ⟨5,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,3),3,7,false⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,3),3,9,false⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨5,(0,2,4),4,6,true⟩,
    .via ⟨5,(0,1,9),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,5),4,9,false⟩,
    .via ⟨7,(0,2,4),4,8,true⟩]
  | 36 => [ -- R8pmmpppp
    .implication (2,4,8) true .containF,
    .implication (1,3,9) false .containD,
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .implication (0,3,8) true .cluster,
    .implication (0,4,8) true .cluster,
    .implication (0,4,9) false .cluster,
    .implication (0,3,9) false .cluster,
    .mesh (0,2,8,5,7,6) false,
    .via ⟨5,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,3),3,9,false⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,9),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,2,8),4,8,true⟩,
    .via ⟨6,(0,1,5),4,9,false⟩,
    .via ⟨7,(0,2,4),4,8,true⟩]
  | 37 => [ -- R8pmp
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .implication (0,3,8) true .cluster,
    .implication (0,4,9) false .cluster,
    .via ⟨5,(0,2,8),3,8,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨7,(0,2,5),3,8,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,9),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,5),4,9,false⟩,
    .via ⟨8,(3,4,5),0,4,false⟩,
    .via ⟨6,(0,1,5),4,8,false⟩]
  | 38 => [ -- R8pp
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,7,9) true .ray,
    .implication (5,6,9) false .beyond,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .implication (0,3,8) true .cluster,
    .implication (0,3,9) true .cluster,
    .via ⟨5,(0,2,8),3,8,true⟩,
    .via ⟨5,(0,2,9),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨7,(0,2,5),3,8,true⟩,
    .via ⟨7,(0,2,5),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩]
  | 39 => [ -- R9m
    .implication (0,6,8) false .ray,
    .implication (5,7,8) true .beyond,
    .implication (0,4,8) false .cluster,
    .implication (1,3,8) true .ear,
    .implication (1,3,9) true .ear,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .via ⟨8,(1,3,4),0,3,true⟩,
    .via ⟨9,(1,3,4),0,3,true⟩,
    .via ⟨9,(3,4,8),0,4,false⟩,
    .via ⟨5,(0,1,8),0,9,true⟩,
    .via ⟨6,(0,1,5),0,9,true⟩,
    .via ⟨5,(0,1,2),3,8,true⟩,
    .via ⟨5,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,8),4,8,false⟩,
    .via ⟨5,(0,1,8),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,5),4,8,false⟩,
    .via ⟨6,(0,1,5),4,9,false⟩,
    .via ⟨5,(1,7,8),7,9,true⟩]
  | 40 => [ -- R9pm
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,6,9) false .ray,
    .implication (5,7,9) true .beyond,
    .implication (1,3,8) true .ear,
    .implication (1,3,9) true .ear,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .implication (0,3,8) true .cluster,
    .implication (0,4,9) false .cluster,
    .via ⟨9,(1,3,4),0,3,true⟩,
    .via ⟨5,(0,1,2),3,8,true⟩,
    .via ⟨5,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨5,(0,1,9),4,9,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩,
    .via ⟨6,(0,1,5),4,9,false⟩,
    .via ⟨5,(0,1,9),0,3,true⟩,
    .via ⟨5,(1,7,9),3,7,false⟩]
  | 41 => [ -- R9pp
    .implication (0,7,8) true .ray,
    .implication (5,6,8) false .beyond,
    .implication (0,7,9) true .ray,
    .implication (5,6,9) false .beyond,
    .implication (1,3,8) true .ear,
    .implication (1,3,9) true .ear,
    .implication (5,8,9) false .lower,
    .implication (6,8,9) false .lower,
    .implication (7,8,9) false .lower,
    .implication (0,3,8) true .cluster,
    .implication (0,3,9) true .cluster,
    .via ⟨5,(0,1,2),3,8,true⟩,
    .via ⟨5,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,2,6),3,6,true⟩,
    .via ⟨6,(0,1,2),3,8,true⟩,
    .via ⟨6,(0,1,2),3,9,true⟩,
    .via ⟨7,(0,1,2),3,8,true⟩,
    .via ⟨7,(0,1,2),3,9,true⟩,
    .via ⟨6,(0,1,5),4,5,false⟩,
    .via ⟨6,(0,1,7),4,7,false⟩]
  | _ => []

def geometricClosure : ℕ → Option GeometricClosure
  | 0 => some (.clustered (0,1,8) 9 (0,1,9) (5,6)) -- R1mm
  | 12 => some (.four (0,2,4) (5,7,8,9)) -- R6m
  | 14 => some (.clustered (0,2,8) 9 (0,2,9) (5,7)) -- R6pp
  | 16 => some (.cap (3,4,5) (8,9)) -- R7pmm
  | 23 => some (.cap (3,4,5) (8,9)) -- R7pp
  | 28 => some (.clustered (0,2,4) 9 (0,4,9) (5,7)) -- R8pmmpmpmm
  | 34 => some (.clustered (0,2,4) 9 (0,4,9) (5,7)) -- R8pmmpppmm
  | 39 => some (.cap (3,4,5) (8,9)) -- R9m
  | _ => none

def polynomialFactors : ℕ → Option (List Factor)
  | 1 => some factorsR1mp
  | 2 => some factorsR1p
  | 3 => some factorsR2m
  | 4 => some factorsR2pmmm
  | 5 => some factorsR2pmmp
  | 6 => some factorsR2pmp
  | 7 => some factorsR2pp
  | 8 => some factorsR3
  | 9 => some factorsR4
  | 10 => some factorsR5m
  | 11 => some factorsR5p
  | 13 => some factorsR6pm
  | 15 => some factorsR7m
  | 17 => some factorsR7pmpmmm
  | 18 => some factorsR7pmpmmpm
  | 19 => some factorsR7pmpmmppm
  | 20 => some factorsR7pmpmmppp
  | 21 => some factorsR7pmpmp
  | 22 => some factorsR7pmpp
  | 24 => some factorsR8m
  | 25 => some factorsR8pmmm
  | 26 => some factorsR8pmmpmmm
  | 27 => some factorsR8pmmpmmp
  | 29 => some factorsR8pmmpmpmpmm
  | 30 => some factorsR8pmmpmpmpmp
  | 31 => some factorsR8pmmpmpmpp
  | 32 => some factorsR8pmmpmpp
  | 33 => some factorsR8pmmppm
  | 35 => some factorsR8pmmpppmp
  | 36 => some factorsR8pmmpppp
  | 37 => some factorsR8pmp
  | 38 => some factorsR8pp
  | 40 => some factorsR9pm
  | 41 => some factorsR9pp
  | _ => none

theorem polynomial_false {z : ℕ → ℝ} (hz : Box z) {leaf : ℕ} {fs : List Factor}
    (he : polynomialFactors leaf = some fs) (hn : ∀ f ∈ fs, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  rcases leaf with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | leaf
  all_goals simp only [polynomialFactors, Option.some.injEq, reduceCtorEq] at he
  all_goals subst fs
  · exact rowR1mp_false hz hn
  · exact rowR1p_false hz hn
  · exact rowR2m_false hz hn
  · exact rowR2pmmm_false hz hn
  · exact rowR2pmmp_false hz hn
  · exact rowR2pmp_false hz hn
  · exact rowR2pp_false hz hn
  · exact rowR3_false hz hn
  · exact rowR4_false hz hn
  · exact rowR5m_false hz hn
  · exact rowR5p_false hz hn
  · exact rowR6pm_false hz hn
  · exact rowR7m_false hz hn
  · exact rowR7pmpmmm_false hz hn
  · exact rowR7pmpmmpm_false hz hn
  · exact rowR7pmpmmppm_false hz hn
  · exact rowR7pmpmmppp_false hz hn
  · exact rowR7pmpmp_false hz hn
  · exact rowR7pmpp_false hz hn
  · exact rowR8m_false hz hn
  · exact rowR8pmmm_false hz hn
  · exact rowR8pmmpmmm_false hz hn
  · exact rowR8pmmpmmp_false hz hn
  · exact rowR8pmmpmpmpmm_false hz hn
  · exact rowR8pmmpmpmpmp_false hz hn
  · exact rowR8pmmpmpmpp_false hz hn
  · exact rowR8pmmpmpp_false hz hn
  · exact rowR8pmmppm_false hz hn
  · exact rowR8pmmpppmp_false hz hn
  · exact rowR8pmmpppp_false hz hn
  · exact rowR8pmp_false hz hn
  · exact rowR8pp_false hz hn
  · exact rowR9pm_false hz hn
  · exact rowR9pp_false hz hn

end Heilbronn.Ten.OneCorner.Pentagon
