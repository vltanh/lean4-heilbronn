module

public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.SignData.Rows1
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.SignData.Rows2
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.SignData.Rows3
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.SignData.Rows4
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.SignData.Rows5
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.SignData.Rows6
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.SignData.Rows7
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.SignData.Rows8
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.SignData.Rows9
public import Heilbronn.Ten.OneCorner.Pentagon.CaseTypes

/-! Literal orientation certificates from the one-lower, two-central, right-pair proof. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.LowerCentralSidePair

open Cover SignTrace

def pathFacts : ℕ → List SFact
  | 0 => pathrmpp
  | 1 => pathrmmpp
  | 2 => pathrmpmm
  | 3 => pathrpmpm
  | 4 => pathrpppp
  | 5 => pathrmmmpp
  | 6 => pathrmmpmm
  | 7 => pathrmpmpm
  | 8 => pathrmpmpp
  | 9 => pathrpmppp
  | 10 => pathrpppmp
  | 11 => pathrmmmmmm
  | 12 => pathrmmmmpp
  | 13 => pathrmmmpmm
  | 14 => pathrmmpmpm
  | 15 => pathrmmpmpp
  | 16 => pathrpmmmpm
  | 17 => pathrpmmmpp
  | 18 => pathrpmmpmm
  | 19 => pathrpmppmm
  | 20 => pathrpmppmp
  | 21 => pathrppmpmm
  | 22 => pathrpppmmm
  | 23 => pathrmmmmmpp
  | 24 => pathrmmmmpmm
  | 25 => pathrmmmpmpm
  | 26 => pathrmmmpmpp
  | 27 => pathrpmmmmmm
  | 28 => pathrpmmmmmp
  | 29 => pathrpmmmmpm
  | 30 => pathrpmmmmpp
  | 31 => pathrpmmpppp
  | 32 => pathrppmmmmm
  | 33 => pathrppmmmmp
  | 34 => pathrppmmmpp
  | 35 => pathrppmmpmm
  | 36 => pathrppmpmpm
  | 37 => pathrppmpppm
  | 38 => pathrppmpppp
  | 39 => pathrmmmmmpmp
  | 40 => pathrmmmmpmpm
  | 41 => pathrmmmmpmpp
  | 42 => pathrpmmpmpmm
  | 43 => pathrpmmpmppm
  | 44 => pathrpmmpmppp
  | 45 => pathrpmmppmpm
  | 46 => pathrpmmppmpp
  | 47 => pathrppmmmpmp
  | 48 => pathrppmmppmm
  | 49 => pathrppmmpppm
  | 50 => pathrppmpmppp
  | 51 => pathrppmppmmm
  | 52 => pathrppmppmpm
  | 53 => pathrppmppmpp
  | 54 => pathrpppmmpmm
  | 55 => pathrpppmmpmp
  | 56 => pathrpppmmppm
  | 57 => pathrpppmmppp
  | 58 => pathrmmmmmpmmm
  | 59 => pathrmmmmmpmmp
  | 60 => pathrpmmppmmmm
  | 61 => pathrpmmpppmmm
  | 62 => pathrpmmpppmmp
  | 63 => pathrpmmpppmpp
  | 64 => pathrppmmmpmmm
  | 65 => pathrppmmmpmmp
  | 66 => pathrppmmpmpmm
  | 67 => pathrppmmpmppm
  | 68 => pathrppmmppmpp
  | 69 => pathrppmmppppp
  | 70 => pathrppmpmppmm
  | 71 => pathrppmpmppmp
  | 72 => pathrppmppmmpm
  | 73 => pathrppmppmmpp
  | 74 => pathrpmmpmpmpmm
  | 75 => pathrpmmpmpmpmp
  | 76 => pathrpmmpmpmppp
  | 77 => pathrpmmppmmmpm
  | 78 => pathrpmmppmmmpp
  | 79 => pathrpmmppmmpmm
  | 80 => pathrpmmppmmppm
  | 81 => pathrpmmpppmpmp
  | 82 => pathrppmmpmpmpm
  | 83 => pathrppmmpmpmpp
  | 84 => pathrppmmpmpppp
  | 85 => pathrppmmppmpmm
  | 86 => pathrppmmppppmp
  | 87 => pathrpmmpmpmppmp
  | 88 => pathrpmmppmmpmpm
  | 89 => pathrpmmppmmpmpp
  | 90 => pathrpmmppmmpppm
  | 91 => pathrpmmpppmpmmm
  | 92 => pathrpmmpppmpmmp
  | 93 => pathrppmmpmpppmp
  | 94 => pathrppmmppmpmpp
  | 95 => pathrppmmppppmmm
  | 96 => pathrppmmppppmmp
  | 97 => pathrpmmpmpmppmmp
  | 98 => pathrpmmppmmppppm
  | 99 => pathrpmmppmmppppp
  | 100 => pathrppmmpmpppmmm
  | 101 => pathrppmmpmpppmmp
  | 102 => pathrppmmppmpmpmm
  | 103 => pathrpmmpmpmppmmmm
  | 104 => pathrppmmppmpmpmpm
  | 105 => pathrppmmppmpmpmpp
  | 106 => pathrpmmpmpmppmmmpm
  | 107 => pathrpmmpmpmppmmmpp
  | _ => []

def signSteps : ℕ → List SignStep
  | 0 => signsrmpp
  | 1 => signsrmmpp
  | 2 => signsrmpmm
  | 3 => signsrpmpm
  | 4 => signsrpppp
  | 5 => signsrmmmpp
  | 6 => signsrmmpmm
  | 7 => signsrmpmpm
  | 8 => signsrmpmpp
  | 9 => signsrpmppp
  | 10 => signsrpppmp
  | 11 => signsrmmmmmm
  | 12 => signsrmmmmpp
  | 13 => signsrmmmpmm
  | 14 => signsrmmpmpm
  | 15 => signsrmmpmpp
  | 16 => signsrpmmmpm
  | 17 => signsrpmmmpp
  | 18 => signsrpmmpmm
  | 19 => signsrpmppmm
  | 20 => signsrpmppmp
  | 21 => signsrppmpmm
  | 22 => signsrpppmmm
  | 23 => signsrmmmmmpp
  | 24 => signsrmmmmpmm
  | 25 => signsrmmmpmpm
  | 26 => signsrmmmpmpp
  | 27 => signsrpmmmmmm
  | 28 => signsrpmmmmmp
  | 29 => signsrpmmmmpm
  | 30 => signsrpmmmmpp
  | 31 => signsrpmmpppp
  | 32 => signsrppmmmmm
  | 33 => signsrppmmmmp
  | 34 => signsrppmmmpp
  | 35 => signsrppmmpmm
  | 36 => signsrppmpmpm
  | 37 => signsrppmpppm
  | 38 => signsrppmpppp
  | 39 => signsrmmmmmpmp
  | 40 => signsrmmmmpmpm
  | 41 => signsrmmmmpmpp
  | 42 => signsrpmmpmpmm
  | 43 => signsrpmmpmppm
  | 44 => signsrpmmpmppp
  | 45 => signsrpmmppmpm
  | 46 => signsrpmmppmpp
  | 47 => signsrppmmmpmp
  | 48 => signsrppmmppmm
  | 49 => signsrppmmpppm
  | 50 => signsrppmpmppp
  | 51 => signsrppmppmmm
  | 52 => signsrppmppmpm
  | 53 => signsrppmppmpp
  | 54 => signsrpppmmpmm
  | 55 => signsrpppmmpmp
  | 56 => signsrpppmmppm
  | 57 => signsrpppmmppp
  | 58 => signsrmmmmmpmmm
  | 59 => signsrmmmmmpmmp
  | 60 => signsrpmmppmmmm
  | 61 => signsrpmmpppmmm
  | 62 => signsrpmmpppmmp
  | 63 => signsrpmmpppmpp
  | 64 => signsrppmmmpmmm
  | 65 => signsrppmmmpmmp
  | 66 => signsrppmmpmpmm
  | 67 => signsrppmmpmppm
  | 68 => signsrppmmppmpp
  | 69 => signsrppmmppppp
  | 70 => signsrppmpmppmm
  | 71 => signsrppmpmppmp
  | 72 => signsrppmppmmpm
  | 73 => signsrppmppmmpp
  | 74 => signsrpmmpmpmpmm
  | 75 => signsrpmmpmpmpmp
  | 76 => signsrpmmpmpmppp
  | 77 => signsrpmmppmmmpm
  | 78 => signsrpmmppmmmpp
  | 79 => signsrpmmppmmpmm
  | 80 => signsrpmmppmmppm
  | 81 => signsrpmmpppmpmp
  | 82 => signsrppmmpmpmpm
  | 83 => signsrppmmpmpmpp
  | 84 => signsrppmmpmpppp
  | 85 => signsrppmmppmpmm
  | 86 => signsrppmmppppmp
  | 87 => signsrpmmpmpmppmp
  | 88 => signsrpmmppmmpmpm
  | 89 => signsrpmmppmmpmpp
  | 90 => signsrpmmppmmpppm
  | 91 => signsrpmmpppmpmmm
  | 92 => signsrpmmpppmpmmp
  | 93 => signsrppmmpmpppmp
  | 94 => signsrppmmppmpmpp
  | 95 => signsrppmmppppmmm
  | 96 => signsrppmmppppmmp
  | 97 => signsrpmmpmpmppmmp
  | 98 => signsrpmmppmmppppm
  | 99 => signsrpmmppmmppppp
  | 100 => signsrppmmpmpppmmm
  | 101 => signsrppmmpmpppmmp
  | 102 => signsrppmmppmpmpmm
  | 103 => signsrpmmpmpmppmmmm
  | 104 => signsrppmmppmpmpmpm
  | 105 => signsrppmmppmpmpmpp
  | 106 => signsrpmmpmpmppmmmpm
  | 107 => signsrpmmpmpmppmmmpp
  | _ => []

def endAt : ℕ → Option GeometricEnd
  | 0 => endrmpp
  | 1 => endrmmpp
  | 2 => endrmpmm
  | 3 => endrpmpm
  | 4 => endrpppp
  | 5 => endrmmmpp
  | 6 => endrmmpmm
  | 7 => endrmpmpm
  | 8 => endrmpmpp
  | 9 => endrpmppp
  | 10 => endrpppmp
  | 11 => endrmmmmmm
  | 12 => endrmmmmpp
  | 13 => endrmmmpmm
  | 14 => endrmmpmpm
  | 15 => endrmmpmpp
  | 16 => endrpmmmpm
  | 17 => endrpmmmpp
  | 18 => endrpmmpmm
  | 19 => endrpmppmm
  | 20 => endrpmppmp
  | 21 => endrppmpmm
  | 22 => endrpppmmm
  | 23 => endrmmmmmpp
  | 24 => endrmmmmpmm
  | 25 => endrmmmpmpm
  | 26 => endrmmmpmpp
  | 27 => endrpmmmmmm
  | 28 => endrpmmmmmp
  | 29 => endrpmmmmpm
  | 30 => endrpmmmmpp
  | 31 => endrpmmpppp
  | 32 => endrppmmmmm
  | 33 => endrppmmmmp
  | 34 => endrppmmmpp
  | 35 => endrppmmpmm
  | 36 => endrppmpmpm
  | 37 => endrppmpppm
  | 38 => endrppmpppp
  | 39 => endrmmmmmpmp
  | 40 => endrmmmmpmpm
  | 41 => endrmmmmpmpp
  | 42 => endrpmmpmpmm
  | 43 => endrpmmpmppm
  | 44 => endrpmmpmppp
  | 45 => endrpmmppmpm
  | 46 => endrpmmppmpp
  | 47 => endrppmmmpmp
  | 48 => endrppmmppmm
  | 49 => endrppmmpppm
  | 50 => endrppmpmppp
  | 51 => endrppmppmmm
  | 52 => endrppmppmpm
  | 53 => endrppmppmpp
  | 54 => endrpppmmpmm
  | 55 => endrpppmmpmp
  | 56 => endrpppmmppm
  | 57 => endrpppmmppp
  | 58 => endrmmmmmpmmm
  | 59 => endrmmmmmpmmp
  | 60 => endrpmmppmmmm
  | 61 => endrpmmpppmmm
  | 62 => endrpmmpppmmp
  | 63 => endrpmmpppmpp
  | 64 => endrppmmmpmmm
  | 65 => endrppmmmpmmp
  | 66 => endrppmmpmpmm
  | 67 => endrppmmpmppm
  | 68 => endrppmmppmpp
  | 69 => endrppmmppppp
  | 70 => endrppmpmppmm
  | 71 => endrppmpmppmp
  | 72 => endrppmppmmpm
  | 73 => endrppmppmmpp
  | 74 => endrpmmpmpmpmm
  | 75 => endrpmmpmpmpmp
  | 76 => endrpmmpmpmppp
  | 77 => endrpmmppmmmpm
  | 78 => endrpmmppmmmpp
  | 79 => endrpmmppmmpmm
  | 80 => endrpmmppmmppm
  | 81 => endrpmmpppmpmp
  | 82 => endrppmmpmpmpm
  | 83 => endrppmmpmpmpp
  | 84 => endrppmmpmpppp
  | 85 => endrppmmppmpmm
  | 86 => endrppmmppppmp
  | 87 => endrpmmpmpmppmp
  | 88 => endrpmmppmmpmpm
  | 89 => endrpmmppmmpmpp
  | 90 => endrpmmppmmpppm
  | 91 => endrpmmpppmpmmm
  | 92 => endrpmmpppmpmmp
  | 93 => endrppmmpmpppmp
  | 94 => endrppmmppmpmpp
  | 95 => endrppmmppppmmm
  | 96 => endrppmmppppmmp
  | 97 => endrpmmpmpmppmmp
  | 98 => endrpmmppmmppppm
  | 99 => endrpmmppmmppppp
  | 100 => endrppmmpmpppmmm
  | 101 => endrppmmpmpppmmp
  | 102 => endrppmmppmpmpmm
  | 103 => endrpmmpmpmppmmmm
  | 104 => endrppmmppmpmpmpm
  | 105 => endrppmmppmpmpmpp
  | 106 => endrpmmpmpmppmmmpm
  | 107 => endrpmmpmpmppmmmpp
  | _ => none

def tree : Cover.Tree Pentagon.Split :=
  .node ⟨(0,3,5),by decide⟩ [
    .node ⟨(1,3,6),by decide⟩ [
      .node ⟨(1,3,7),by decide⟩ [
        .node ⟨(1,6,7),by decide⟩ [
          .node ⟨(3,6,7),by decide⟩ [
            .node ⟨(4,5,6),by decide⟩ [
              .closed 11,
              .node ⟨(4,5,7),by decide⟩ [
                .node ⟨(0,5,9),by decide⟩ [
                  .node ⟨(1,6,8),by decide⟩ [
                    .closed 58,
                    .closed 59],
                  .closed 39],
                .closed 23]],
            .node ⟨(4,6,7),by decide⟩ [
              .node ⟨(4,5,6),by decide⟩ [
                .closed 24,
                .node ⟨(4,5,7),by decide⟩ [
                  .closed 40,
                  .closed 41]],
              .closed 12]],
          .node ⟨(4,6,7),by decide⟩ [
            .node ⟨(4,5,6),by decide⟩ [
              .closed 13,
              .node ⟨(4,5,7),by decide⟩ [
                .closed 25,
                .closed 26]],
            .closed 5]],
        .node ⟨(4,6,7),by decide⟩ [
          .node ⟨(4,5,6),by decide⟩ [
            .closed 6,
            .node ⟨(4,5,7),by decide⟩ [
              .closed 14,
              .closed 15]],
          .closed 1]],
      .node ⟨(4,6,7),by decide⟩ [
        .node ⟨(4,5,6),by decide⟩ [
          .closed 2,
          .node ⟨(4,5,7),by decide⟩ [
            .closed 7,
            .closed 8]],
        .closed 0]],
    .node ⟨(0,3,6),by decide⟩ [
      .node ⟨(1,3,7),by decide⟩ [
        .node ⟨(1,6,7),by decide⟩ [
          .node ⟨(3,5,7),by decide⟩ [
            .node ⟨(4,5,7),by decide⟩ [
              .node ⟨(8,5,6),by decide⟩ [
                .closed 27,
                .closed 28],
              .node ⟨(8,5,6),by decide⟩ [
                .closed 29,
                .closed 30]],
            .node ⟨(8,5,6),by decide⟩ [
              .closed 16,
              .closed 17]],
          .node ⟨(2,6,7),by decide⟩ [
            .node ⟨(4,6,7),by decide⟩ [
              .closed 18,
              .node ⟨(3,5,7),by decide⟩ [
                .node ⟨(8,5,6),by decide⟩ [
                  .closed 42,
                  .node ⟨(0,4,5),by decide⟩ [
                    .node ⟨(0,6,9),by decide⟩ [
                      .closed 74,
                      .closed 75],
                    .node ⟨(0,6,9),by decide⟩ [
                      .node ⟨(1,7,8),by decide⟩ [
                        .node ⟨(1,7,9),by decide⟩ [
                          .node ⟨(1,8,9),by decide⟩ [
                            .closed 103,
                            .node ⟨(2,4,6),by decide⟩ [
                              .closed 106,
                              .closed 107]],
                          .closed 97],
                        .closed 87],
                      .closed 76]]],
                .node ⟨(8,5,6),by decide⟩ [
                  .closed 43,
                  .closed 44]]],
            .node ⟨(4,6,7),by decide⟩ [
              .node ⟨(3,5,7),by decide⟩ [
                .node ⟨(4,5,7),by decide⟩ [
                  .node ⟨(8,5,6),by decide⟩ [
                    .closed 60,
                    .node ⟨(0,4,5),by decide⟩ [
                      .closed 77,
                      .closed 78]],
                  .node ⟨(8,5,6),by decide⟩ [
                    .node ⟨(0,4,5),by decide⟩ [
                      .closed 79,
                      .node ⟨(1,6,8),by decide⟩ [
                        .closed 88,
                        .closed 89]],
                    .node ⟨(0,4,5),by decide⟩ [
                      .closed 80,
                      .node ⟨(0,6,9),by decide⟩ [
                        .closed 90,
                        .node ⟨(1,7,8),by decide⟩ [
                          .closed 98,
                          .closed 99]]]]],
                .node ⟨(8,5,6),by decide⟩ [
                  .closed 45,
                  .closed 46]],
              .node ⟨(3,5,7),by decide⟩ [
                .node ⟨(8,5,6),by decide⟩ [
                  .node ⟨(0,4,5),by decide⟩ [
                    .closed 61,
                    .closed 62],
                  .node ⟨(0,4,5),by decide⟩ [
                    .node ⟨(0,5,7),by decide⟩ [
                      .node ⟨(0,6,9),by decide⟩ [
                        .closed 91,
                        .closed 92],
                      .closed 81],
                    .closed 63]],
                .closed 31]]]],
        .node ⟨(2,6,7),by decide⟩ [
          .closed 3,
          .node ⟨(4,6,7),by decide⟩ [
            .node ⟨(4,5,7),by decide⟩ [
              .closed 19,
              .closed 20],
            .closed 9]]],
      .node ⟨(1,3,6),by decide⟩ [
        .node ⟨(1,3,7),by decide⟩ [
          .node ⟨(1,6,7),by decide⟩ [
            .node ⟨(3,6,7),by decide⟩ [
              .node ⟨(3,5,6),by decide⟩ [
                .closed 32,
                .closed 33],
              .node ⟨(4,6,7),by decide⟩ [
                .node ⟨(3,5,6),by decide⟩ [
                  .node ⟨(3,5,7),by decide⟩ [
                    .closed 64,
                    .closed 65],
                  .closed 47],
                .closed 34]],
            .node ⟨(2,6,7),by decide⟩ [
              .node ⟨(4,6,7),by decide⟩ [
                .closed 35,
                .node ⟨(8,5,6),by decide⟩ [
                  .node ⟨(0,4,5),by decide⟩ [
                    .closed 66,
                    .node ⟨(1,6,8),by decide⟩ [
                      .closed 82,
                      .closed 83]],
                  .node ⟨(0,4,5),by decide⟩ [
                    .closed 67,
                    .node ⟨(1,7,8),by decide⟩ [
                      .node ⟨(1,7,9),by decide⟩ [
                        .node ⟨(1,8,9),by decide⟩ [
                          .closed 100,
                          .closed 101],
                        .closed 93],
                      .closed 84]]]],
              .node ⟨(4,6,7),by decide⟩ [
                .node ⟨(3,5,6),by decide⟩ [
                  .closed 48,
                  .node ⟨(3,5,7),by decide⟩ [
                    .node ⟨(4,5,7),by decide⟩ [
                      .closed 85,
                      .node ⟨(8,5,6),by decide⟩ [
                        .node ⟨(0,4,5),by decide⟩ [
                          .closed 102,
                          .node ⟨(1,6,8),by decide⟩ [
                            .closed 104,
                            .closed 105]],
                        .closed 94]],
                    .closed 68]],
                .node ⟨(3,5,6),by decide⟩ [
                  .closed 49,
                  .node ⟨(3,5,7),by decide⟩ [
                    .node ⟨(8,5,6),by decide⟩ [
                      .node ⟨(0,4,5),by decide⟩ [
                        .closed 95,
                        .closed 96],
                      .closed 86],
                    .closed 69]]]]],
          .node ⟨(2,6,7),by decide⟩ [
            .node ⟨(4,6,7),by decide⟩ [
              .closed 21,
              .node ⟨(3,5,6),by decide⟩ [
                .closed 36,
                .node ⟨(8,5,6),by decide⟩ [
                  .node ⟨(0,4,5),by decide⟩ [
                    .closed 70,
                    .closed 71],
                  .closed 50]]],
            .node ⟨(4,6,7),by decide⟩ [
              .node ⟨(3,5,6),by decide⟩ [
                .node ⟨(4,5,6),by decide⟩ [
                  .closed 51,
                  .node ⟨(4,5,7),by decide⟩ [
                    .closed 72,
                    .closed 73]],
                .node ⟨(4,5,7),by decide⟩ [
                  .closed 52,
                  .closed 53]],
              .node ⟨(3,5,6),by decide⟩ [
                .closed 37,
                .closed 38]]]],
        .node ⟨(4,6,7),by decide⟩ [
          .node ⟨(3,5,7),by decide⟩ [
            .node ⟨(4,5,6),by decide⟩ [
              .closed 22,
              .node ⟨(4,5,7),by decide⟩ [
                .node ⟨(0,4,5),by decide⟩ [
                  .closed 54,
                  .closed 55],
                .node ⟨(0,4,5),by decide⟩ [
                  .closed 56,
                  .closed 57]]],
            .closed 10],
          .closed 4]]]]

end Heilbronn.Ten.OneCorner.LowerCentralSidePair
