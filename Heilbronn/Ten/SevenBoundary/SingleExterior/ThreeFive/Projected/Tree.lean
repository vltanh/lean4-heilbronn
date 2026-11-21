module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcTrace
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Factors

/-! The seven sign trees in the upper height order. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected

open Cover SignTrace
open ArcFactors (Factor)

set_option maxRecDepth 16384
set_option maxHeartbeats 0
abbrev Split := {t : Bracket //
  t.1 < 10 ∧ t.2.1 < 10 ∧ t.2.2 < 10 ∧ t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2}

def signTree (start : Fin 8) : Cover.Tree Split :=
  match start.val with
  | 0 => .node ⟨(0,6,9), by decide⟩ [
    .node ⟨(0,4,9), by decide⟩ [
      .closed 1,
      .node ⟨(0,3,8), by decide⟩ [
        .node ⟨(1,7,9), by decide⟩ [
          .node ⟨(1,6,9), by decide⟩ [
            .node ⟨(0,5,9), by decide⟩ [
              .node ⟨(2,5,8), by decide⟩ [
                .closed 6,
                .closed 5],
              .closed 4],
            .node ⟨(2,5,8), by decide⟩ [
              .closed 7,
              .node ⟨(2,6,8), by decide⟩ [
                .closed 9,
                .closed 8]]],
          .closed 3],
        .closed 2]],
    .closed 0]
  | 1 => .node ⟨(3,5,8), by decide⟩ [
    .closed 10,
    .node ⟨(3,7,8), by decide⟩ [
      .node ⟨(0,3,9), by decide⟩ [
        .node ⟨(2,4,8), by decide⟩ [
          .closed 14,
          .node ⟨(2,5,8), by decide⟩ [
            .node ⟨(1,6,9), by decide⟩ [
              .node ⟨(1,5,9), by decide⟩ [
                .closed 19,
                .closed 20],
              .closed 18],
            .node ⟨(3,6,8), by decide⟩ [
              .closed 15,
              .node ⟨(1,6,9), by decide⟩ [
                .closed 16,
                .closed 17]]]],
        .node ⟨(2,5,8), by decide⟩ [
          .closed 12,
          .closed 13]],
      .closed 11]]
  | 2 => .node ⟨(0,2,9), by decide⟩ [
    .closed 21,
    .node ⟨(2,6,9), by decide⟩ [
      .closed 22,
      .node ⟨(2,5,8), by decide⟩ [
        .node ⟨(1,3,9), by decide⟩ [
          .closed 25,
          .node ⟨(0,3,9), by decide⟩ [
            .node ⟨(4,7,8), by decide⟩ [
              .closed 29,
              .node ⟨(0,4,8), by decide⟩ [
                .closed 30,
                .closed 31]],
            .node ⟨(2,7,9), by decide⟩ [
              .node ⟨(4,7,8), by decide⟩ [
                .closed 28,
                .closed 27],
              .closed 26]]],
        .node ⟨(0,3,9), by decide⟩ [
          .closed 23,
          .closed 24]]]]
  | 3 => .node ⟨(5,7,8), by decide⟩ [
    .closed 71,
    .node ⟨(1,5,8), by decide⟩ [
      .closed 32,
      .node ⟨(2,5,9), by decide⟩ [
        .node ⟨(4,6,8), by decide⟩ [
          .closed 34,
          .node ⟨(4,7,8), by decide⟩ [
            .node ⟨(0,3,9), by decide⟩ [
              .closed 38,
              .node ⟨(3,7,9), by decide⟩ [
                .closed 39,
                .closed 40]],
            .node ⟨(0,5,8), by decide⟩ [
              .node ⟨(0,3,9), by decide⟩ [
                .closed 37,
                .closed 36],
              .closed 35]]],
        .closed 33]]]
  | 4 => .node ⟨(2,4,9), by decide⟩ [
    .closed 41,
    .node ⟨(0,4,9), by decide⟩ [
      .node ⟨(4,7,8), by decide⟩ [
        .node ⟨(3,5,9), by decide⟩ [
          .closed 44,
          .node ⟨(2,5,9), by decide⟩ [
            .node ⟨(1,6,8), by decide⟩ [
              .node ⟨(2,6,8), by decide⟩ [
                .closed 49,
                .closed 50],
              .closed 48],
            .node ⟨(1,4,9), by decide⟩ [
              .closed 45,
              .node ⟨(1,6,8), by decide⟩ [
                .closed 46,
                .closed 47]]]],
        .closed 43],
      .closed 42]]
  | 6 => .node ⟨(4,6,9), by decide⟩ [
    .closed 51,
    .node ⟨(2,6,9), by decide⟩ [
      .node ⟨(1,6,8), by decide⟩ [
        .node ⟨(4,7,9), by decide⟩ [
          .closed 53,
          .closed 54],
        .node ⟨(5,7,9), by decide⟩ [
          .closed 72,
          .node ⟨(4,7,9), by decide⟩ [
            .node ⟨(0,3,8), by decide⟩ [
              .closed 58,
              .node ⟨(0,4,8), by decide⟩ [
                .closed 60,
                .closed 59]],
            .node ⟨(3,6,9), by decide⟩ [
              .closed 55,
              .node ⟨(0,3,8), by decide⟩ [
                .closed 57,
                .closed 56]]]]],
      .closed 52]]
  | 7 => .node ⟨(1,3,8), by decide⟩ [
    .closed 61,
    .node ⟨(1,5,8), by decide⟩ [
      .node ⟨(1,6,9), by decide⟩ [
        .closed 63,
        .node ⟨(0,2,8), by decide⟩ [
          .closed 64,
          .node ⟨(0,3,8), by decide⟩ [
            .node ⟨(4,7,9), by decide⟩ [
              .closed 68,
              .node ⟨(3,7,9), by decide⟩ [
                .closed 70,
                .closed 69]],
            .node ⟨(1,4,8), by decide⟩ [
              .closed 65,
              .node ⟨(4,7,9), by decide⟩ [
                .closed 67,
                .closed 66]]]]],
      .closed 62]]
  | _ => .closed 0

def rowStart : Fin 73 → Fin 8 := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3, 6]

def pathFacts : Fin 73 → List SFact := ![
  [orient 0 6 9 true],
  [orient 0 6 9 false, orient 0 4 9 false],
  [orient 0 6 9 false, orient 0 4 9 true, orient 0 3 8 true],
  [orient 0 6 9 false, orient 0 4 9 true, orient 0 3 8 false, orient 1 7 9 true],
  [orient 0 6 9 false, orient 0 4 9 true, orient 0 3 8 false, orient 1 7 9 false, orient 1 6 9 false, orient 0 5 9 true],
  [orient 0 6 9 false, orient 0 4 9 true, orient 0 3 8 false, orient 1 7 9 false, orient 1 6 9 false, orient 0 5 9 false, orient 2 5 8 true],
  [orient 0 6 9 false, orient 0 4 9 true, orient 0 3 8 false, orient 1 7 9 false, orient 1 6 9 false, orient 0 5 9 false, orient 2 5 8 false],
  [orient 0 6 9 false, orient 0 4 9 true, orient 0 3 8 false, orient 1 7 9 false, orient 1 6 9 true, orient 2 5 8 false],
  [orient 0 6 9 false, orient 0 4 9 true, orient 0 3 8 false, orient 1 7 9 false, orient 1 6 9 true, orient 2 5 8 true, orient 2 6 8 true],
  [orient 0 6 9 false, orient 0 4 9 true, orient 0 3 8 false, orient 1 7 9 false, orient 1 6 9 true, orient 2 5 8 true, orient 2 6 8 false],
  [orient 3 5 8 false],
  [orient 3 5 8 true, orient 3 7 8 true],
  [orient 3 5 8 true, orient 3 7 8 false, orient 0 3 9 true, orient 2 5 8 false],
  [orient 3 5 8 true, orient 3 7 8 false, orient 0 3 9 true, orient 2 5 8 true],
  [orient 3 5 8 true, orient 3 7 8 false, orient 0 3 9 false, orient 2 4 8 false],
  [orient 3 5 8 true, orient 3 7 8 false, orient 0 3 9 false, orient 2 4 8 true, orient 2 5 8 true, orient 3 6 8 false],
  [orient 3 5 8 true, orient 3 7 8 false, orient 0 3 9 false, orient 2 4 8 true, orient 2 5 8 true, orient 3 6 8 true, orient 1 6 9 false],
  [orient 3 5 8 true, orient 3 7 8 false, orient 0 3 9 false, orient 2 4 8 true, orient 2 5 8 true, orient 3 6 8 true, orient 1 6 9 true],
  [orient 3 5 8 true, orient 3 7 8 false, orient 0 3 9 false, orient 2 4 8 true, orient 2 5 8 false, orient 1 6 9 true],
  [orient 3 5 8 true, orient 3 7 8 false, orient 0 3 9 false, orient 2 4 8 true, orient 2 5 8 false, orient 1 6 9 false, orient 1 5 9 false],
  [orient 3 5 8 true, orient 3 7 8 false, orient 0 3 9 false, orient 2 4 8 true, orient 2 5 8 false, orient 1 6 9 false, orient 1 5 9 true],
  [orient 0 2 9 false],
  [orient 0 2 9 true, orient 2 6 9 false],
  [orient 0 2 9 true, orient 2 6 9 true, orient 2 5 8 true, orient 0 3 9 false],
  [orient 0 2 9 true, orient 2 6 9 true, orient 2 5 8 true, orient 0 3 9 true],
  [orient 0 2 9 true, orient 2 6 9 true, orient 2 5 8 false, orient 1 3 9 false],
  [orient 0 2 9 true, orient 2 6 9 true, orient 2 5 8 false, orient 1 3 9 true, orient 0 3 9 true, orient 2 7 9 true],
  [orient 0 2 9 true, orient 2 6 9 true, orient 2 5 8 false, orient 1 3 9 true, orient 0 3 9 true, orient 2 7 9 false, orient 4 7 8 true],
  [orient 0 2 9 true, orient 2 6 9 true, orient 2 5 8 false, orient 1 3 9 true, orient 0 3 9 true, orient 2 7 9 false, orient 4 7 8 false],
  [orient 0 2 9 true, orient 2 6 9 true, orient 2 5 8 false, orient 1 3 9 true, orient 0 3 9 false, orient 4 7 8 false],
  [orient 0 2 9 true, orient 2 6 9 true, orient 2 5 8 false, orient 1 3 9 true, orient 0 3 9 false, orient 4 7 8 true, orient 0 4 8 false],
  [orient 0 2 9 true, orient 2 6 9 true, orient 2 5 8 false, orient 1 3 9 true, orient 0 3 9 false, orient 4 7 8 true, orient 0 4 8 true],
  [orient 5 7 8 true, orient 1 5 8 false],
  [orient 5 7 8 true, orient 1 5 8 true, orient 2 5 9 true],
  [orient 5 7 8 true, orient 1 5 8 true, orient 2 5 9 false, orient 4 6 8 false],
  [orient 5 7 8 true, orient 1 5 8 true, orient 2 5 9 false, orient 4 6 8 true, orient 4 7 8 true, orient 0 5 8 true],
  [orient 5 7 8 true, orient 1 5 8 true, orient 2 5 9 false, orient 4 6 8 true, orient 4 7 8 true, orient 0 5 8 false, orient 0 3 9 true],
  [orient 5 7 8 true, orient 1 5 8 true, orient 2 5 9 false, orient 4 6 8 true, orient 4 7 8 true, orient 0 5 8 false, orient 0 3 9 false],
  [orient 5 7 8 true, orient 1 5 8 true, orient 2 5 9 false, orient 4 6 8 true, orient 4 7 8 false, orient 0 3 9 false],
  [orient 5 7 8 true, orient 1 5 8 true, orient 2 5 9 false, orient 4 6 8 true, orient 4 7 8 false, orient 0 3 9 true, orient 3 7 9 false],
  [orient 5 7 8 true, orient 1 5 8 true, orient 2 5 9 false, orient 4 6 8 true, orient 4 7 8 false, orient 0 3 9 true, orient 3 7 9 true],
  [orient 2 4 9 false],
  [orient 2 4 9 true, orient 0 4 9 true],
  [orient 2 4 9 true, orient 0 4 9 false, orient 4 7 8 true],
  [orient 2 4 9 true, orient 0 4 9 false, orient 4 7 8 false, orient 3 5 9 false],
  [orient 2 4 9 true, orient 0 4 9 false, orient 4 7 8 false, orient 3 5 9 true, orient 2 5 9 true, orient 1 4 9 false],
  [orient 2 4 9 true, orient 0 4 9 false, orient 4 7 8 false, orient 3 5 9 true, orient 2 5 9 true, orient 1 4 9 true, orient 1 6 8 false],
  [orient 2 4 9 true, orient 0 4 9 false, orient 4 7 8 false, orient 3 5 9 true, orient 2 5 9 true, orient 1 4 9 true, orient 1 6 8 true],
  [orient 2 4 9 true, orient 0 4 9 false, orient 4 7 8 false, orient 3 5 9 true, orient 2 5 9 false, orient 1 6 8 true],
  [orient 2 4 9 true, orient 0 4 9 false, orient 4 7 8 false, orient 3 5 9 true, orient 2 5 9 false, orient 1 6 8 false, orient 2 6 8 false],
  [orient 2 4 9 true, orient 0 4 9 false, orient 4 7 8 false, orient 3 5 9 true, orient 2 5 9 false, orient 1 6 8 false, orient 2 6 8 true],
  [orient 4 6 9 false],
  [orient 4 6 9 true, orient 2 6 9 true],
  [orient 4 6 9 true, orient 2 6 9 false, orient 1 6 8 false, orient 4 7 9 false],
  [orient 4 6 9 true, orient 2 6 9 false, orient 1 6 8 false, orient 4 7 9 true],
  [orient 4 6 9 true, orient 2 6 9 false, orient 1 6 8 true, orient 5 7 9 true, orient 4 7 9 true, orient 3 6 9 false],
  [orient 4 6 9 true, orient 2 6 9 false, orient 1 6 8 true, orient 5 7 9 true, orient 4 7 9 true, orient 3 6 9 true, orient 0 3 8 true],
  [orient 4 6 9 true, orient 2 6 9 false, orient 1 6 8 true, orient 5 7 9 true, orient 4 7 9 true, orient 3 6 9 true, orient 0 3 8 false],
  [orient 4 6 9 true, orient 2 6 9 false, orient 1 6 8 true, orient 5 7 9 true, orient 4 7 9 false, orient 0 3 8 false],
  [orient 4 6 9 true, orient 2 6 9 false, orient 1 6 8 true, orient 5 7 9 true, orient 4 7 9 false, orient 0 3 8 true, orient 0 4 8 true],
  [orient 4 6 9 true, orient 2 6 9 false, orient 1 6 8 true, orient 5 7 9 true, orient 4 7 9 false, orient 0 3 8 true, orient 0 4 8 false],
  [orient 1 3 8 false],
  [orient 1 3 8 true, orient 1 5 8 true],
  [orient 1 3 8 true, orient 1 5 8 false, orient 1 6 9 false],
  [orient 1 3 8 true, orient 1 5 8 false, orient 1 6 9 true, orient 0 2 8 false],
  [orient 1 3 8 true, orient 1 5 8 false, orient 1 6 9 true, orient 0 2 8 true, orient 0 3 8 true, orient 1 4 8 false],
  [orient 1 3 8 true, orient 1 5 8 false, orient 1 6 9 true, orient 0 2 8 true, orient 0 3 8 true, orient 1 4 8 true, orient 4 7 9 true],
  [orient 1 3 8 true, orient 1 5 8 false, orient 1 6 9 true, orient 0 2 8 true, orient 0 3 8 true, orient 1 4 8 true, orient 4 7 9 false],
  [orient 1 3 8 true, orient 1 5 8 false, orient 1 6 9 true, orient 0 2 8 true, orient 0 3 8 false, orient 4 7 9 false],
  [orient 1 3 8 true, orient 1 5 8 false, orient 1 6 9 true, orient 0 2 8 true, orient 0 3 8 false, orient 4 7 9 true, orient 3 7 9 true],
  [orient 1 3 8 true, orient 1 5 8 false, orient 1 6 9 true, orient 0 2 8 true, orient 0 3 8 false, orient 4 7 9 true, orient 3 7 9 false],
  [orient 5 7 8 false],
  [orient 4 6 9 true, orient 2 6 9 false, orient 1 6 8 true, orient 5 7 9 false]]

end Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected
