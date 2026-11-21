module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcTrace
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Factors

/-! The seven sign trees in the lower height order. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower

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
      .node ⟨(1,3,8), by decide⟩ [
        .closed 2,
        .closed 1],
      .node ⟨(0,3,8), by decide⟩ [
        .node ⟨(1,7,9), by decide⟩ [
          .node ⟨(1,6,9), by decide⟩ [
            .node ⟨(0,5,9), by decide⟩ [
              .node ⟨(2,5,8), by decide⟩ [
                .closed 8,
                .closed 7],
              .closed 6],
            .node ⟨(2,5,8), by decide⟩ [
              .closed 9,
              .node ⟨(2,6,8), by decide⟩ [
                .node ⟨(0,5,9), by decide⟩ [
                  .closed 12,
                  .closed 11],
                .closed 10]]],
          .closed 5],
        .node ⟨(1,4,8), by decide⟩ [
          .closed 4,
          .closed 3]]],
    .closed 0]
  | 1 => .node ⟨(3,5,8), by decide⟩ [
    .node ⟨(2,4,8), by decide⟩ [
      .closed 14,
      .closed 13],
    .node ⟨(3,7,8), by decide⟩ [
      .node ⟨(0,3,9), by decide⟩ [
        .node ⟨(2,4,8), by decide⟩ [
          .closed 18,
          .node ⟨(2,5,8), by decide⟩ [
            .node ⟨(1,6,9), by decide⟩ [
              .node ⟨(1,5,9), by decide⟩ [
                .closed 25,
                .closed 26],
              .closed 24],
            .node ⟨(3,6,8), by decide⟩ [
              .node ⟨(0,2,9), by decide⟩ [
                .closed 20,
                .closed 19],
              .node ⟨(1,6,9), by decide⟩ [
                .closed 21,
                .node ⟨(0,2,9), by decide⟩ [
                  .closed 23,
                  .closed 22]]]]],
        .node ⟨(2,5,8), by decide⟩ [
          .closed 17,
          .closed 16]],
      .closed 15]]
  | 2 => .node ⟨(0,2,9), by decide⟩ [
    .closed 27,
    .node ⟨(2,6,9), by decide⟩ [
      .node ⟨(3,7,9), by decide⟩ [
        .closed 28,
        .node ⟨(0,3,9), by decide⟩ [
          .node ⟨(0,4,8), by decide⟩ [
            .closed 32,
            .closed 31],
          .node ⟨(3,5,8), by decide⟩ [
            .closed 30,
            .closed 29]]],
      .node ⟨(2,5,8), by decide⟩ [
        .node ⟨(1,3,9), by decide⟩ [
          .node ⟨(2,7,9), by decide⟩ [
            .closed 36,
            .closed 35],
          .node ⟨(0,3,9), by decide⟩ [
            .node ⟨(4,7,8), by decide⟩ [
              .closed 41,
              .node ⟨(0,4,8), by decide⟩ [
                .closed 42,
                .closed 43]],
            .node ⟨(2,7,9), by decide⟩ [
              .node ⟨(4,7,8), by decide⟩ [
                .closed 40,
                .node ⟨(3,5,8), by decide⟩ [
                  .closed 39,
                  .closed 38]],
              .closed 37]]],
        .node ⟨(0,4,8), by decide⟩ [
          .closed 34,
          .closed 33]]]]
  | 3 => .node ⟨(5,7,8), by decide⟩ [
    .closed 93,
    .node ⟨(1,5,8), by decide⟩ [
      .closed 44,
      .node ⟨(2,5,9), by decide⟩ [
        .node ⟨(4,6,8), by decide⟩ [
          .closed 46,
          .node ⟨(4,7,8), by decide⟩ [
            .node ⟨(0,3,9), by decide⟩ [
              .closed 50,
              .node ⟨(3,7,9), by decide⟩ [
                .closed 51,
                .closed 52]],
            .node ⟨(0,5,8), by decide⟩ [
              .node ⟨(0,3,9), by decide⟩ [
                .closed 49,
                .closed 48],
              .closed 47]]],
        .closed 45]]]
  | 4 => .node ⟨(2,4,9), by decide⟩ [
    .closed 53,
    .node ⟨(0,4,9), by decide⟩ [
      .node ⟨(4,7,8), by decide⟩ [
        .node ⟨(3,5,9), by decide⟩ [
          .node ⟨(1,4,9), by decide⟩ [
            .closed 60,
            .closed 59],
          .node ⟨(2,5,9), by decide⟩ [
            .node ⟨(1,6,8), by decide⟩ [
              .node ⟨(2,6,8), by decide⟩ [
                .closed 65,
                .closed 66],
              .closed 64],
            .node ⟨(1,4,9), by decide⟩ [
              .closed 61,
              .node ⟨(1,6,8), by decide⟩ [
                .closed 62,
                .closed 63]]]],
        .node ⟨(2,6,8), by decide⟩ [
          .closed 55,
          .node ⟨(2,5,9), by decide⟩ [
            .node ⟨(3,5,9), by decide⟩ [
              .closed 58,
              .closed 57],
            .closed 56]]],
      .closed 54]]
  | 6 => .node ⟨(4,6,9), by decide⟩ [
    .closed 67,
    .node ⟨(2,6,9), by decide⟩ [
      .node ⟨(1,6,8), by decide⟩ [
        .node ⟨(0,4,8), by decide⟩ [
          .node ⟨(2,7,8), by decide⟩ [
            .closed 72,
            .closed 71],
          .closed 70],
        .node ⟨(5,7,9), by decide⟩ [
          .closed 94,
          .node ⟨(4,7,9), by decide⟩ [
            .node ⟨(0,3,8), by decide⟩ [
              .closed 77,
              .node ⟨(0,4,8), by decide⟩ [
                .closed 79,
                .closed 78]],
            .node ⟨(3,6,9), by decide⟩ [
              .closed 73,
              .node ⟨(0,3,8), by decide⟩ [
                .closed 76,
                .node ⟨(1,7,8), by decide⟩ [
                  .closed 75,
                  .closed 74]]]]]],
      .node ⟨(1,7,8), by decide⟩ [
        .closed 69,
        .closed 68]]]
  | 7 => .node ⟨(1,3,8), by decide⟩ [
    .node ⟨(1,6,9), by decide⟩ [
      .closed 81,
      .closed 80],
    .node ⟨(1,5,8), by decide⟩ [
      .node ⟨(1,6,9), by decide⟩ [
        .node ⟨(0,5,9), by decide⟩ [
          .closed 84,
          .closed 83],
        .node ⟨(0,2,8), by decide⟩ [
          .closed 85,
          .node ⟨(0,3,8), by decide⟩ [
            .node ⟨(4,7,9), by decide⟩ [
              .closed 89,
              .node ⟨(3,7,9), by decide⟩ [
                .node ⟨(1,4,8), by decide⟩ [
                  .closed 92,
                  .closed 91],
                .closed 90]],
            .node ⟨(1,4,8), by decide⟩ [
              .closed 86,
              .node ⟨(4,7,9), by decide⟩ [
                .closed 88,
                .closed 87]]]]],
      .closed 82]]
  | _ => .closed 0

def rowStart : Fin 95 → Fin 8 := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3, 6]

def pathFacts : Fin 95 → List SFact := ![
  [orient 0 6 9 true],
  [orient 0 6 9 false, orient 0 4 9 false, orient 1 3 8 true],
  [orient 0 6 9 false, orient 0 4 9 false, orient 1 3 8 false],
  [orient 0 6 9 false, orient 0 4 9 true, orient 0 3 8 true, orient 1 4 8 true],
  [orient 0 6 9 false, orient 0 4 9 true, orient 0 3 8 true, orient 1 4 8 false],
  [orient 0 6 9 false, orient 0 4 9 true, orient 0 3 8 false, orient 1 7 9 true],
  [orient 0 6 9 false, orient 0 4 9 true, orient 0 3 8 false, orient 1 7 9 false, orient 1 6 9 false, orient 0 5 9 true],
  [orient 0 6 9 false, orient 0 4 9 true, orient 0 3 8 false, orient 1 7 9 false, orient 1 6 9 false, orient 0 5 9 false, orient 2 5 8 true],
  [orient 0 6 9 false, orient 0 4 9 true, orient 0 3 8 false, orient 1 7 9 false, orient 1 6 9 false, orient 0 5 9 false, orient 2 5 8 false],
  [orient 0 6 9 false, orient 0 4 9 true, orient 0 3 8 false, orient 1 7 9 false, orient 1 6 9 true, orient 2 5 8 false],
  [orient 0 6 9 false, orient 0 4 9 true, orient 0 3 8 false, orient 1 7 9 false, orient 1 6 9 true, orient 2 5 8 true, orient 2 6 8 true],
  [orient 0 6 9 false, orient 0 4 9 true, orient 0 3 8 false, orient 1 7 9 false, orient 1 6 9 true, orient 2 5 8 true, orient 2 6 8 false, orient 0 5 9 true],
  [orient 0 6 9 false, orient 0 4 9 true, orient 0 3 8 false, orient 1 7 9 false, orient 1 6 9 true, orient 2 5 8 true, orient 2 6 8 false, orient 0 5 9 false],
  [orient 3 5 8 false, orient 2 4 8 true],
  [orient 3 5 8 false, orient 2 4 8 false],
  [orient 3 5 8 true, orient 3 7 8 true],
  [orient 3 5 8 true, orient 3 7 8 false, orient 0 3 9 true, orient 2 5 8 true],
  [orient 3 5 8 true, orient 3 7 8 false, orient 0 3 9 true, orient 2 5 8 false],
  [orient 3 5 8 true, orient 3 7 8 false, orient 0 3 9 false, orient 2 4 8 false],
  [orient 3 5 8 true, orient 3 7 8 false, orient 0 3 9 false, orient 2 4 8 true, orient 2 5 8 true, orient 3 6 8 false, orient 0 2 9 true],
  [orient 3 5 8 true, orient 3 7 8 false, orient 0 3 9 false, orient 2 4 8 true, orient 2 5 8 true, orient 3 6 8 false, orient 0 2 9 false],
  [orient 3 5 8 true, orient 3 7 8 false, orient 0 3 9 false, orient 2 4 8 true, orient 2 5 8 true, orient 3 6 8 true, orient 1 6 9 false],
  [orient 3 5 8 true, orient 3 7 8 false, orient 0 3 9 false, orient 2 4 8 true, orient 2 5 8 true, orient 3 6 8 true, orient 1 6 9 true, orient 0 2 9 true],
  [orient 3 5 8 true, orient 3 7 8 false, orient 0 3 9 false, orient 2 4 8 true, orient 2 5 8 true, orient 3 6 8 true, orient 1 6 9 true, orient 0 2 9 false],
  [orient 3 5 8 true, orient 3 7 8 false, orient 0 3 9 false, orient 2 4 8 true, orient 2 5 8 false, orient 1 6 9 true],
  [orient 3 5 8 true, orient 3 7 8 false, orient 0 3 9 false, orient 2 4 8 true, orient 2 5 8 false, orient 1 6 9 false, orient 1 5 9 false],
  [orient 3 5 8 true, orient 3 7 8 false, orient 0 3 9 false, orient 2 4 8 true, orient 2 5 8 false, orient 1 6 9 false, orient 1 5 9 true],
  [orient 0 2 9 false],
  [orient 0 2 9 true, orient 2 6 9 false, orient 3 7 9 false],
  [orient 0 2 9 true, orient 2 6 9 false, orient 3 7 9 true, orient 0 3 9 true, orient 3 5 8 true],
  [orient 0 2 9 true, orient 2 6 9 false, orient 3 7 9 true, orient 0 3 9 true, orient 3 5 8 false],
  [orient 0 2 9 true, orient 2 6 9 false, orient 3 7 9 true, orient 0 3 9 false, orient 0 4 8 true],
  [orient 0 2 9 true, orient 2 6 9 false, orient 3 7 9 true, orient 0 3 9 false, orient 0 4 8 false],
  [orient 0 2 9 true, orient 2 6 9 true, orient 2 5 8 true, orient 0 4 8 true],
  [orient 0 2 9 true, orient 2 6 9 true, orient 2 5 8 true, orient 0 4 8 false],
  [orient 0 2 9 true, orient 2 6 9 true, orient 2 5 8 false, orient 1 3 9 false, orient 2 7 9 true],
  [orient 0 2 9 true, orient 2 6 9 true, orient 2 5 8 false, orient 1 3 9 false, orient 2 7 9 false],
  [orient 0 2 9 true, orient 2 6 9 true, orient 2 5 8 false, orient 1 3 9 true, orient 0 3 9 true, orient 2 7 9 true],
  [orient 0 2 9 true, orient 2 6 9 true, orient 2 5 8 false, orient 1 3 9 true, orient 0 3 9 true, orient 2 7 9 false, orient 4 7 8 true, orient 3 5 8 true],
  [orient 0 2 9 true, orient 2 6 9 true, orient 2 5 8 false, orient 1 3 9 true, orient 0 3 9 true, orient 2 7 9 false, orient 4 7 8 true, orient 3 5 8 false],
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
  [orient 2 4 9 true, orient 0 4 9 false, orient 4 7 8 true, orient 2 6 8 false],
  [orient 2 4 9 true, orient 0 4 9 false, orient 4 7 8 true, orient 2 6 8 true, orient 2 5 9 true],
  [orient 2 4 9 true, orient 0 4 9 false, orient 4 7 8 true, orient 2 6 8 true, orient 2 5 9 false, orient 3 5 9 true],
  [orient 2 4 9 true, orient 0 4 9 false, orient 4 7 8 true, orient 2 6 8 true, orient 2 5 9 false, orient 3 5 9 false],
  [orient 2 4 9 true, orient 0 4 9 false, orient 4 7 8 false, orient 3 5 9 false, orient 1 4 9 true],
  [orient 2 4 9 true, orient 0 4 9 false, orient 4 7 8 false, orient 3 5 9 false, orient 1 4 9 false],
  [orient 2 4 9 true, orient 0 4 9 false, orient 4 7 8 false, orient 3 5 9 true, orient 2 5 9 true, orient 1 4 9 false],
  [orient 2 4 9 true, orient 0 4 9 false, orient 4 7 8 false, orient 3 5 9 true, orient 2 5 9 true, orient 1 4 9 true, orient 1 6 8 false],
  [orient 2 4 9 true, orient 0 4 9 false, orient 4 7 8 false, orient 3 5 9 true, orient 2 5 9 true, orient 1 4 9 true, orient 1 6 8 true],
  [orient 2 4 9 true, orient 0 4 9 false, orient 4 7 8 false, orient 3 5 9 true, orient 2 5 9 false, orient 1 6 8 true],
  [orient 2 4 9 true, orient 0 4 9 false, orient 4 7 8 false, orient 3 5 9 true, orient 2 5 9 false, orient 1 6 8 false, orient 2 6 8 false],
  [orient 2 4 9 true, orient 0 4 9 false, orient 4 7 8 false, orient 3 5 9 true, orient 2 5 9 false, orient 1 6 8 false, orient 2 6 8 true],
  [orient 4 6 9 false],
  [orient 4 6 9 true, orient 2 6 9 true, orient 1 7 8 true],
  [orient 4 6 9 true, orient 2 6 9 true, orient 1 7 8 false],
  [orient 4 6 9 true, orient 2 6 9 false, orient 1 6 8 false, orient 0 4 8 true],
  [orient 4 6 9 true, orient 2 6 9 false, orient 1 6 8 false, orient 0 4 8 false, orient 2 7 8 true],
  [orient 4 6 9 true, orient 2 6 9 false, orient 1 6 8 false, orient 0 4 8 false, orient 2 7 8 false],
  [orient 4 6 9 true, orient 2 6 9 false, orient 1 6 8 true, orient 5 7 9 true, orient 4 7 9 true, orient 3 6 9 false],
  [orient 4 6 9 true, orient 2 6 9 false, orient 1 6 8 true, orient 5 7 9 true, orient 4 7 9 true, orient 3 6 9 true, orient 0 3 8 true, orient 1 7 8 true],
  [orient 4 6 9 true, orient 2 6 9 false, orient 1 6 8 true, orient 5 7 9 true, orient 4 7 9 true, orient 3 6 9 true, orient 0 3 8 true, orient 1 7 8 false],
  [orient 4 6 9 true, orient 2 6 9 false, orient 1 6 8 true, orient 5 7 9 true, orient 4 7 9 true, orient 3 6 9 true, orient 0 3 8 false],
  [orient 4 6 9 true, orient 2 6 9 false, orient 1 6 8 true, orient 5 7 9 true, orient 4 7 9 false, orient 0 3 8 false],
  [orient 4 6 9 true, orient 2 6 9 false, orient 1 6 8 true, orient 5 7 9 true, orient 4 7 9 false, orient 0 3 8 true, orient 0 4 8 true],
  [orient 4 6 9 true, orient 2 6 9 false, orient 1 6 8 true, orient 5 7 9 true, orient 4 7 9 false, orient 0 3 8 true, orient 0 4 8 false],
  [orient 1 3 8 false, orient 1 6 9 true],
  [orient 1 3 8 false, orient 1 6 9 false],
  [orient 1 3 8 true, orient 1 5 8 true],
  [orient 1 3 8 true, orient 1 5 8 false, orient 1 6 9 false, orient 0 5 9 true],
  [orient 1 3 8 true, orient 1 5 8 false, orient 1 6 9 false, orient 0 5 9 false],
  [orient 1 3 8 true, orient 1 5 8 false, orient 1 6 9 true, orient 0 2 8 false],
  [orient 1 3 8 true, orient 1 5 8 false, orient 1 6 9 true, orient 0 2 8 true, orient 0 3 8 true, orient 1 4 8 false],
  [orient 1 3 8 true, orient 1 5 8 false, orient 1 6 9 true, orient 0 2 8 true, orient 0 3 8 true, orient 1 4 8 true, orient 4 7 9 true],
  [orient 1 3 8 true, orient 1 5 8 false, orient 1 6 9 true, orient 0 2 8 true, orient 0 3 8 true, orient 1 4 8 true, orient 4 7 9 false],
  [orient 1 3 8 true, orient 1 5 8 false, orient 1 6 9 true, orient 0 2 8 true, orient 0 3 8 false, orient 4 7 9 false],
  [orient 1 3 8 true, orient 1 5 8 false, orient 1 6 9 true, orient 0 2 8 true, orient 0 3 8 false, orient 4 7 9 true, orient 3 7 9 true],
  [orient 1 3 8 true, orient 1 5 8 false, orient 1 6 9 true, orient 0 2 8 true, orient 0 3 8 false, orient 4 7 9 true, orient 3 7 9 false, orient 1 4 8 true],
  [orient 1 3 8 true, orient 1 5 8 false, orient 1 6 9 true, orient 0 2 8 true, orient 0 3 8 false, orient 4 7 9 true, orient 3 7 9 false, orient 1 4 8 false],
  [orient 5 7 8 false],
  [orient 4 6 9 true, orient 2 6 9 false, orient 1 6 8 true, orient 5 7 9 false]]

end Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower
