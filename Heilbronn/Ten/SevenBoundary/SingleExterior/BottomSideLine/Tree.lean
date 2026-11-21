module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcTrace

/-! Exhaustive sign branches for the BC/FG line class. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.BottomSideLine

open Cover SignTrace

set_option maxRecDepth 16384
set_option maxHeartbeats 0

abbrev Split := {t : Bracket //
  t.1 < 10 ∧ t.2.1 < 10 ∧ t.2.2 < 10 ∧ t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2}

def signTree : Cover.Tree Split :=
  .node ⟨(0,5,8), by decide⟩ [
  .node ⟨(1,4,9), by decide⟩ [
    .node ⟨(3,6,8), by decide⟩ [
      .node ⟨(1,5,8), by decide⟩ [
        .node ⟨(0,3,9), by decide⟩ [
          .node ⟨(1,3,9), by decide⟩ [
            .closed 0,
            .closed 1],
          .closed 2],
        .node ⟨(4,7,8), by decide⟩ [
          .node ⟨(2,7,9), by decide⟩ [
            .node ⟨(0,3,9), by decide⟩ [
              .closed 3,
              .closed 4],
            .closed 5],
          .node ⟨(2,7,9), by decide⟩ [
            .node ⟨(2,6,9), by decide⟩ [
              .closed 6,
              .closed 7],
            .node ⟨(0,2,9), by decide⟩ [
              .closed 8,
              .node ⟨(0,3,9), by decide⟩ [
                .closed 9,
                .closed 10]]]]],
      .node ⟨(2,7,9), by decide⟩ [
        .node ⟨(1,5,8), by decide⟩ [
          .closed 11,
          .node ⟨(1,3,9), by decide⟩ [
            .closed 12,
            .closed 13]],
        .node ⟨(1,5,8), by decide⟩ [
          .node ⟨(2,6,8), by decide⟩ [
            .node ⟨(0,4,8), by decide⟩ [
              .closed 14,
              .closed 15],
            .closed 16],
          .node ⟨(2,6,8), by decide⟩ [
            .node ⟨(0,2,9), by decide⟩ [
              .closed 17,
              .node ⟨(3,7,8), by decide⟩ [
                .node ⟨(1,3,9), by decide⟩ [
                  .closed 18,
                  .closed 19],
                .closed 20]],
            .node ⟨(0,2,9), by decide⟩ [
              .closed 21,
              .closed 22]]]]],
    .node ⟨(2,7,9), by decide⟩ [
      .node ⟨(0,3,9), by decide⟩ [
        .node ⟨(4,7,8), by decide⟩ [
          .closed 23,
          .closed 24],
        .node ⟨(2,6,9), by decide⟩ [
          .closed 25,
          .node ⟨(3,6,8), by decide⟩ [
            .closed 26,
            .closed 27]]],
      .node ⟨(2,6,8), by decide⟩ [
        .node ⟨(4,7,8), by decide⟩ [
          .closed 28,
          .closed 29],
        .closed 30]]],
  .node ⟨(3,6,8), by decide⟩ [
    .node ⟨(4,6,8), by decide⟩ [
      .closed 31,
      .node ⟨(4,7,8), by decide⟩ [
        .closed 32,
        .node ⟨(1,4,9), by decide⟩ [
          .node ⟨(0,3,9), by decide⟩ [
            .closed 33,
            .node ⟨(2,7,9), by decide⟩ [
              .closed 34,
              .closed 35]],
          .node ⟨(2,7,9), by decide⟩ [
            .node ⟨(1,5,9), by decide⟩ [
              .closed 36,
              .closed 37],
            .closed 38]]]],
    .node ⟨(2,7,9), by decide⟩ [
      .node ⟨(4,7,8), by decide⟩ [
        .closed 39,
        .closed 40],
      .node ⟨(2,6,8), by decide⟩ [
        .node ⟨(4,7,8), by decide⟩ [
          .closed 41,
          .node ⟨(1,4,9), by decide⟩ [
            .node ⟨(1,3,9), by decide⟩ [
              .node ⟨(3,7,8), by decide⟩ [
                .closed 42,
                .closed 43],
              .closed 44],
            .node ⟨(0,3,9), by decide⟩ [
              .closed 45,
              .closed 46]]],
        .node ⟨(0,2,9), by decide⟩ [
          .closed 47,
          .closed 48]]]]]

def pathFacts : Fin 49 → List SFact := ![
  [orient 0 5 8 false, orient 1 4 9 false, orient 3 6 8 false, orient 1 5 8 false, orient 0 3 9 false, orient 1 3 9 false],
  [orient 0 5 8 false, orient 1 4 9 false, orient 3 6 8 false, orient 1 5 8 false, orient 0 3 9 false, orient 1 3 9 true],
  [orient 0 5 8 false, orient 1 4 9 false, orient 3 6 8 false, orient 1 5 8 false, orient 0 3 9 true],
  [orient 0 5 8 false, orient 1 4 9 false, orient 3 6 8 false, orient 1 5 8 true, orient 4 7 8 false, orient 2 7 9 false, orient 0 3 9 false],
  [orient 0 5 8 false, orient 1 4 9 false, orient 3 6 8 false, orient 1 5 8 true, orient 4 7 8 false, orient 2 7 9 false, orient 0 3 9 true],
  [orient 0 5 8 false, orient 1 4 9 false, orient 3 6 8 false, orient 1 5 8 true, orient 4 7 8 false, orient 2 7 9 true],
  [orient 0 5 8 false, orient 1 4 9 false, orient 3 6 8 false, orient 1 5 8 true, orient 4 7 8 true, orient 2 7 9 false, orient 2 6 9 false],
  [orient 0 5 8 false, orient 1 4 9 false, orient 3 6 8 false, orient 1 5 8 true, orient 4 7 8 true, orient 2 7 9 false, orient 2 6 9 true],
  [orient 0 5 8 false, orient 1 4 9 false, orient 3 6 8 false, orient 1 5 8 true, orient 4 7 8 true, orient 2 7 9 true, orient 0 2 9 false],
  [orient 0 5 8 false, orient 1 4 9 false, orient 3 6 8 false, orient 1 5 8 true, orient 4 7 8 true, orient 2 7 9 true, orient 0 2 9 true, orient 0 3 9 false],
  [orient 0 5 8 false, orient 1 4 9 false, orient 3 6 8 false, orient 1 5 8 true, orient 4 7 8 true, orient 2 7 9 true, orient 0 2 9 true, orient 0 3 9 true],
  [orient 0 5 8 false, orient 1 4 9 false, orient 3 6 8 true, orient 2 7 9 false, orient 1 5 8 false],
  [orient 0 5 8 false, orient 1 4 9 false, orient 3 6 8 true, orient 2 7 9 false, orient 1 5 8 true, orient 1 3 9 false],
  [orient 0 5 8 false, orient 1 4 9 false, orient 3 6 8 true, orient 2 7 9 false, orient 1 5 8 true, orient 1 3 9 true],
  [orient 0 5 8 false, orient 1 4 9 false, orient 3 6 8 true, orient 2 7 9 true, orient 1 5 8 false, orient 2 6 8 false, orient 0 4 8 false],
  [orient 0 5 8 false, orient 1 4 9 false, orient 3 6 8 true, orient 2 7 9 true, orient 1 5 8 false, orient 2 6 8 false, orient 0 4 8 true],
  [orient 0 5 8 false, orient 1 4 9 false, orient 3 6 8 true, orient 2 7 9 true, orient 1 5 8 false, orient 2 6 8 true],
  [orient 0 5 8 false, orient 1 4 9 false, orient 3 6 8 true, orient 2 7 9 true, orient 1 5 8 true, orient 2 6 8 false, orient 0 2 9 false],
  [orient 0 5 8 false, orient 1 4 9 false, orient 3 6 8 true, orient 2 7 9 true, orient 1 5 8 true, orient 2 6 8 false, orient 0 2 9 true, orient 3 7 8 false, orient 1 3 9 false],
  [orient 0 5 8 false, orient 1 4 9 false, orient 3 6 8 true, orient 2 7 9 true, orient 1 5 8 true, orient 2 6 8 false, orient 0 2 9 true, orient 3 7 8 false, orient 1 3 9 true],
  [orient 0 5 8 false, orient 1 4 9 false, orient 3 6 8 true, orient 2 7 9 true, orient 1 5 8 true, orient 2 6 8 false, orient 0 2 9 true, orient 3 7 8 true],
  [orient 0 5 8 false, orient 1 4 9 false, orient 3 6 8 true, orient 2 7 9 true, orient 1 5 8 true, orient 2 6 8 true, orient 0 2 9 false],
  [orient 0 5 8 false, orient 1 4 9 false, orient 3 6 8 true, orient 2 7 9 true, orient 1 5 8 true, orient 2 6 8 true, orient 0 2 9 true],
  [orient 0 5 8 false, orient 1 4 9 true, orient 2 7 9 false, orient 0 3 9 false, orient 4 7 8 false],
  [orient 0 5 8 false, orient 1 4 9 true, orient 2 7 9 false, orient 0 3 9 false, orient 4 7 8 true],
  [orient 0 5 8 false, orient 1 4 9 true, orient 2 7 9 false, orient 0 3 9 true, orient 2 6 9 false],
  [orient 0 5 8 false, orient 1 4 9 true, orient 2 7 9 false, orient 0 3 9 true, orient 2 6 9 true, orient 3 6 8 false],
  [orient 0 5 8 false, orient 1 4 9 true, orient 2 7 9 false, orient 0 3 9 true, orient 2 6 9 true, orient 3 6 8 true],
  [orient 0 5 8 false, orient 1 4 9 true, orient 2 7 9 true, orient 2 6 8 false, orient 4 7 8 false],
  [orient 0 5 8 false, orient 1 4 9 true, orient 2 7 9 true, orient 2 6 8 false, orient 4 7 8 true],
  [orient 0 5 8 false, orient 1 4 9 true, orient 2 7 9 true, orient 2 6 8 true],
  [orient 0 5 8 true, orient 3 6 8 false, orient 4 6 8 false],
  [orient 0 5 8 true, orient 3 6 8 false, orient 4 6 8 true, orient 4 7 8 false],
  [orient 0 5 8 true, orient 3 6 8 false, orient 4 6 8 true, orient 4 7 8 true, orient 1 4 9 false, orient 0 3 9 false],
  [orient 0 5 8 true, orient 3 6 8 false, orient 4 6 8 true, orient 4 7 8 true, orient 1 4 9 false, orient 0 3 9 true, orient 2 7 9 false],
  [orient 0 5 8 true, orient 3 6 8 false, orient 4 6 8 true, orient 4 7 8 true, orient 1 4 9 false, orient 0 3 9 true, orient 2 7 9 true],
  [orient 0 5 8 true, orient 3 6 8 false, orient 4 6 8 true, orient 4 7 8 true, orient 1 4 9 true, orient 2 7 9 false, orient 1 5 9 false],
  [orient 0 5 8 true, orient 3 6 8 false, orient 4 6 8 true, orient 4 7 8 true, orient 1 4 9 true, orient 2 7 9 false, orient 1 5 9 true],
  [orient 0 5 8 true, orient 3 6 8 false, orient 4 6 8 true, orient 4 7 8 true, orient 1 4 9 true, orient 2 7 9 true],
  [orient 0 5 8 true, orient 3 6 8 true, orient 2 7 9 false, orient 4 7 8 false],
  [orient 0 5 8 true, orient 3 6 8 true, orient 2 7 9 false, orient 4 7 8 true],
  [orient 0 5 8 true, orient 3 6 8 true, orient 2 7 9 true, orient 2 6 8 false, orient 4 7 8 false],
  [orient 0 5 8 true, orient 3 6 8 true, orient 2 7 9 true, orient 2 6 8 false, orient 4 7 8 true, orient 1 4 9 false, orient 1 3 9 false, orient 3 7 8 false],
  [orient 0 5 8 true, orient 3 6 8 true, orient 2 7 9 true, orient 2 6 8 false, orient 4 7 8 true, orient 1 4 9 false, orient 1 3 9 false, orient 3 7 8 true],
  [orient 0 5 8 true, orient 3 6 8 true, orient 2 7 9 true, orient 2 6 8 false, orient 4 7 8 true, orient 1 4 9 false, orient 1 3 9 true],
  [orient 0 5 8 true, orient 3 6 8 true, orient 2 7 9 true, orient 2 6 8 false, orient 4 7 8 true, orient 1 4 9 true, orient 0 3 9 false],
  [orient 0 5 8 true, orient 3 6 8 true, orient 2 7 9 true, orient 2 6 8 false, orient 4 7 8 true, orient 1 4 9 true, orient 0 3 9 true],
  [orient 0 5 8 true, orient 3 6 8 true, orient 2 7 9 true, orient 2 6 8 true, orient 0 2 9 false],
  [orient 0 5 8 true, orient 3 6 8 true, orient 2 7 9 true, orient 2 6 8 true, orient 0 2 9 true]]

end Heilbronn.Ten.SevenBoundary.SingleExterior.BottomSideLine
