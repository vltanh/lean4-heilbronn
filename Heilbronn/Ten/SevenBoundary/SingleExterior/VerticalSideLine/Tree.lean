module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcTrace

/-! Exhaustive sign branches for the AH/DE line class. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.VerticalSideLine

open Cover SignTrace

set_option maxRecDepth 16384
set_option maxHeartbeats 0

abbrev Split := {t : Bracket //
  t.1 < 10 ∧ t.2.1 < 10 ∧ t.2.2 < 10 ∧ t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2}

def signTree : Cover.Tree Split :=
  .node ⟨(0,5,8), by decide⟩ [
  .node ⟨(1,4,9), by decide⟩ [
    .node ⟨(2,7,8), by decide⟩ [
      .node ⟨(3,6,9), by decide⟩ [
        .node ⟨(3,7,8), by decide⟩ [
          .node ⟨(1,5,8), by decide⟩ [
            .node ⟨(0,4,8), by decide⟩ [
              .closed 0,
              .node ⟨(2,6,8), by decide⟩ [
                .closed 1,
                .closed 2]],
            .node ⟨(2,6,8), by decide⟩ [
              .closed 3,
              .node ⟨(3,5,9), by decide⟩ [
                .closed 4,
                .closed 5]]],
          .node ⟨(1,5,8), by decide⟩ [
            .node ⟨(3,5,9), by decide⟩ [
              .closed 6,
              .closed 7],
            .node ⟨(2,4,9), by decide⟩ [
              .closed 8,
              .node ⟨(0,4,8), by decide⟩ [
                .closed 9,
                .node ⟨(3,5,9), by decide⟩ [
                  .closed 10,
                  .closed 11]]]]],
        .closed 12],
      .node ⟨(3,7,9), by decide⟩ [
        .node ⟨(3,6,9), by decide⟩ [
          .node ⟨(0,4,8), by decide⟩ [
            .closed 13,
            .node ⟨(3,5,9), by decide⟩ [
              .node ⟨(1,5,8), by decide⟩ [
                .closed 14,
                .closed 15],
              .closed 16]],
          .node ⟨(1,6,8), by decide⟩ [
            .closed 17,
            .node ⟨(2,5,9), by decide⟩ [
              .closed 18,
              .closed 19]]],
        .closed 20]],
    .node ⟨(1,6,8), by decide⟩ [
      .node ⟨(3,6,9), by decide⟩ [
        .node ⟨(3,7,8), by decide⟩ [
          .closed 21,
          .closed 22],
        .closed 23],
      .node ⟨(2,5,9), by decide⟩ [
        .node ⟨(2,7,8), by decide⟩ [
          .closed 24,
          .closed 25],
        .node ⟨(3,7,9), by decide⟩ [
          .node ⟨(2,7,8), by decide⟩ [
            .closed 26,
            .closed 27],
          .closed 28]]]],
  .node ⟨(2,7,8), by decide⟩ [
    .node ⟨(3,6,9), by decide⟩ [
      .node ⟨(3,7,8), by decide⟩ [
        .node ⟨(1,4,9), by decide⟩ [
          .closed 29,
          .closed 30],
        .node ⟨(1,4,9), by decide⟩ [
          .closed 31,
          .node ⟨(2,5,9), by decide⟩ [
            .closed 32,
            .closed 33]]],
      .closed 34],
    .node ⟨(0,4,9), by decide⟩ [
      .node ⟨(1,4,9), by decide⟩ [
        .node ⟨(1,6,8), by decide⟩ [
          .node ⟨(3,6,9), by decide⟩ [
            .node ⟨(2,5,9), by decide⟩ [
              .closed 35,
              .closed 36],
            .closed 37],
          .node ⟨(2,5,9), by decide⟩ [
            .node ⟨(3,6,9), by decide⟩ [
              .node ⟨(3,5,9), by decide⟩ [
                .closed 38,
                .closed 39],
              .closed 40],
            .node ⟨(3,7,9), by decide⟩ [
              .node ⟨(0,6,8), by decide⟩ [
                .node ⟨(3,6,9), by decide⟩ [
                  .closed 41,
                  .closed 42],
                .closed 43],
              .closed 44]]],
        .node ⟨(3,7,9), by decide⟩ [
          .node ⟨(3,6,9), by decide⟩ [
            .node ⟨(1,7,8), by decide⟩ [
              .closed 45,
              .node ⟨(1,5,9), by decide⟩ [
                .closed 46,
                .closed 47]],
            .node ⟨(0,6,8), by decide⟩ [
              .node ⟨(1,5,9), by decide⟩ [
                .closed 48,
                .closed 49],
              .closed 50]],
          .node ⟨(1,7,8), by decide⟩ [
            .closed 51,
            .closed 52]]],
      .node ⟨(3,7,9), by decide⟩ [
        .node ⟨(0,6,8), by decide⟩ [
          .closed 53,
          .closed 54],
        .closed 55]]]]

def pathFacts : Fin 56 → List SFact := ![
  [orient 0 5 8 false, orient 1 4 9 false, orient 2 7 8 false, orient 3 6 9 false, orient 3 7 8 false, orient 1 5 8 false, orient 0 4 8 false],
  [orient 0 5 8 false, orient 1 4 9 false, orient 2 7 8 false, orient 3 6 9 false, orient 3 7 8 false, orient 1 5 8 false, orient 0 4 8 true, orient 2 6 8 false],
  [orient 0 5 8 false, orient 1 4 9 false, orient 2 7 8 false, orient 3 6 9 false, orient 3 7 8 false, orient 1 5 8 false, orient 0 4 8 true, orient 2 6 8 true],
  [orient 0 5 8 false, orient 1 4 9 false, orient 2 7 8 false, orient 3 6 9 false, orient 3 7 8 false, orient 1 5 8 true, orient 2 6 8 false],
  [orient 0 5 8 false, orient 1 4 9 false, orient 2 7 8 false, orient 3 6 9 false, orient 3 7 8 false, orient 1 5 8 true, orient 2 6 8 true, orient 3 5 9 false],
  [orient 0 5 8 false, orient 1 4 9 false, orient 2 7 8 false, orient 3 6 9 false, orient 3 7 8 false, orient 1 5 8 true, orient 2 6 8 true, orient 3 5 9 true],
  [orient 0 5 8 false, orient 1 4 9 false, orient 2 7 8 false, orient 3 6 9 false, orient 3 7 8 true, orient 1 5 8 false, orient 3 5 9 false],
  [orient 0 5 8 false, orient 1 4 9 false, orient 2 7 8 false, orient 3 6 9 false, orient 3 7 8 true, orient 1 5 8 false, orient 3 5 9 true],
  [orient 0 5 8 false, orient 1 4 9 false, orient 2 7 8 false, orient 3 6 9 false, orient 3 7 8 true, orient 1 5 8 true, orient 2 4 9 false],
  [orient 0 5 8 false, orient 1 4 9 false, orient 2 7 8 false, orient 3 6 9 false, orient 3 7 8 true, orient 1 5 8 true, orient 2 4 9 true, orient 0 4 8 false],
  [orient 0 5 8 false, orient 1 4 9 false, orient 2 7 8 false, orient 3 6 9 false, orient 3 7 8 true, orient 1 5 8 true, orient 2 4 9 true, orient 0 4 8 true, orient 3 5 9 false],
  [orient 0 5 8 false, orient 1 4 9 false, orient 2 7 8 false, orient 3 6 9 false, orient 3 7 8 true, orient 1 5 8 true, orient 2 4 9 true, orient 0 4 8 true, orient 3 5 9 true],
  [orient 0 5 8 false, orient 1 4 9 false, orient 2 7 8 false, orient 3 6 9 true],
  [orient 0 5 8 false, orient 1 4 9 false, orient 2 7 8 true, orient 3 7 9 false, orient 3 6 9 false, orient 0 4 8 false],
  [orient 0 5 8 false, orient 1 4 9 false, orient 2 7 8 true, orient 3 7 9 false, orient 3 6 9 false, orient 0 4 8 true, orient 3 5 9 false, orient 1 5 8 false],
  [orient 0 5 8 false, orient 1 4 9 false, orient 2 7 8 true, orient 3 7 9 false, orient 3 6 9 false, orient 0 4 8 true, orient 3 5 9 false, orient 1 5 8 true],
  [orient 0 5 8 false, orient 1 4 9 false, orient 2 7 8 true, orient 3 7 9 false, orient 3 6 9 false, orient 0 4 8 true, orient 3 5 9 true],
  [orient 0 5 8 false, orient 1 4 9 false, orient 2 7 8 true, orient 3 7 9 false, orient 3 6 9 true, orient 1 6 8 false],
  [orient 0 5 8 false, orient 1 4 9 false, orient 2 7 8 true, orient 3 7 9 false, orient 3 6 9 true, orient 1 6 8 true, orient 2 5 9 false],
  [orient 0 5 8 false, orient 1 4 9 false, orient 2 7 8 true, orient 3 7 9 false, orient 3 6 9 true, orient 1 6 8 true, orient 2 5 9 true],
  [orient 0 5 8 false, orient 1 4 9 false, orient 2 7 8 true, orient 3 7 9 true],
  [orient 0 5 8 false, orient 1 4 9 true, orient 1 6 8 false, orient 3 6 9 false, orient 3 7 8 false],
  [orient 0 5 8 false, orient 1 4 9 true, orient 1 6 8 false, orient 3 6 9 false, orient 3 7 8 true],
  [orient 0 5 8 false, orient 1 4 9 true, orient 1 6 8 false, orient 3 6 9 true],
  [orient 0 5 8 false, orient 1 4 9 true, orient 1 6 8 true, orient 2 5 9 false, orient 2 7 8 false],
  [orient 0 5 8 false, orient 1 4 9 true, orient 1 6 8 true, orient 2 5 9 false, orient 2 7 8 true],
  [orient 0 5 8 false, orient 1 4 9 true, orient 1 6 8 true, orient 2 5 9 true, orient 3 7 9 false, orient 2 7 8 false],
  [orient 0 5 8 false, orient 1 4 9 true, orient 1 6 8 true, orient 2 5 9 true, orient 3 7 9 false, orient 2 7 8 true],
  [orient 0 5 8 false, orient 1 4 9 true, orient 1 6 8 true, orient 2 5 9 true, orient 3 7 9 true],
  [orient 0 5 8 true, orient 2 7 8 false, orient 3 6 9 false, orient 3 7 8 false, orient 1 4 9 false],
  [orient 0 5 8 true, orient 2 7 8 false, orient 3 6 9 false, orient 3 7 8 false, orient 1 4 9 true],
  [orient 0 5 8 true, orient 2 7 8 false, orient 3 6 9 false, orient 3 7 8 true, orient 1 4 9 false],
  [orient 0 5 8 true, orient 2 7 8 false, orient 3 6 9 false, orient 3 7 8 true, orient 1 4 9 true, orient 2 5 9 false],
  [orient 0 5 8 true, orient 2 7 8 false, orient 3 6 9 false, orient 3 7 8 true, orient 1 4 9 true, orient 2 5 9 true],
  [orient 0 5 8 true, orient 2 7 8 false, orient 3 6 9 true],
  [orient 0 5 8 true, orient 2 7 8 true, orient 0 4 9 false, orient 1 4 9 false, orient 1 6 8 false, orient 3 6 9 false, orient 2 5 9 false],
  [orient 0 5 8 true, orient 2 7 8 true, orient 0 4 9 false, orient 1 4 9 false, orient 1 6 8 false, orient 3 6 9 false, orient 2 5 9 true],
  [orient 0 5 8 true, orient 2 7 8 true, orient 0 4 9 false, orient 1 4 9 false, orient 1 6 8 false, orient 3 6 9 true],
  [orient 0 5 8 true, orient 2 7 8 true, orient 0 4 9 false, orient 1 4 9 false, orient 1 6 8 true, orient 2 5 9 false, orient 3 6 9 false, orient 3 5 9 false],
  [orient 0 5 8 true, orient 2 7 8 true, orient 0 4 9 false, orient 1 4 9 false, orient 1 6 8 true, orient 2 5 9 false, orient 3 6 9 false, orient 3 5 9 true],
  [orient 0 5 8 true, orient 2 7 8 true, orient 0 4 9 false, orient 1 4 9 false, orient 1 6 8 true, orient 2 5 9 false, orient 3 6 9 true],
  [orient 0 5 8 true, orient 2 7 8 true, orient 0 4 9 false, orient 1 4 9 false, orient 1 6 8 true, orient 2 5 9 true, orient 3 7 9 false, orient 0 6 8 false, orient 3 6 9 false],
  [orient 0 5 8 true, orient 2 7 8 true, orient 0 4 9 false, orient 1 4 9 false, orient 1 6 8 true, orient 2 5 9 true, orient 3 7 9 false, orient 0 6 8 false, orient 3 6 9 true],
  [orient 0 5 8 true, orient 2 7 8 true, orient 0 4 9 false, orient 1 4 9 false, orient 1 6 8 true, orient 2 5 9 true, orient 3 7 9 false, orient 0 6 8 true],
  [orient 0 5 8 true, orient 2 7 8 true, orient 0 4 9 false, orient 1 4 9 false, orient 1 6 8 true, orient 2 5 9 true, orient 3 7 9 true],
  [orient 0 5 8 true, orient 2 7 8 true, orient 0 4 9 false, orient 1 4 9 true, orient 3 7 9 false, orient 3 6 9 false, orient 1 7 8 false],
  [orient 0 5 8 true, orient 2 7 8 true, orient 0 4 9 false, orient 1 4 9 true, orient 3 7 9 false, orient 3 6 9 false, orient 1 7 8 true, orient 1 5 9 false],
  [orient 0 5 8 true, orient 2 7 8 true, orient 0 4 9 false, orient 1 4 9 true, orient 3 7 9 false, orient 3 6 9 false, orient 1 7 8 true, orient 1 5 9 true],
  [orient 0 5 8 true, orient 2 7 8 true, orient 0 4 9 false, orient 1 4 9 true, orient 3 7 9 false, orient 3 6 9 true, orient 0 6 8 false, orient 1 5 9 false],
  [orient 0 5 8 true, orient 2 7 8 true, orient 0 4 9 false, orient 1 4 9 true, orient 3 7 9 false, orient 3 6 9 true, orient 0 6 8 false, orient 1 5 9 true],
  [orient 0 5 8 true, orient 2 7 8 true, orient 0 4 9 false, orient 1 4 9 true, orient 3 7 9 false, orient 3 6 9 true, orient 0 6 8 true],
  [orient 0 5 8 true, orient 2 7 8 true, orient 0 4 9 false, orient 1 4 9 true, orient 3 7 9 true, orient 1 7 8 false],
  [orient 0 5 8 true, orient 2 7 8 true, orient 0 4 9 false, orient 1 4 9 true, orient 3 7 9 true, orient 1 7 8 true],
  [orient 0 5 8 true, orient 2 7 8 true, orient 0 4 9 true, orient 3 7 9 false, orient 0 6 8 false],
  [orient 0 5 8 true, orient 2 7 8 true, orient 0 4 9 true, orient 3 7 9 false, orient 0 6 8 true],
  [orient 0 5 8 true, orient 2 7 8 true, orient 0 4 9 true, orient 3 7 9 true]]

def tight : Fin 56 → Bool := ![false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, false, false, false, true, false]

end Heilbronn.Ten.SevenBoundary.SingleExterior.VerticalSideLine
