module

public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.SignData.Rows1
public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.SignData.Rows2
public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.SignData.Rows3
public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.SignData.Rows4
public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.SignData.Rows5
public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.SignData.Rows6
public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.SignData.Rows7
public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.SignData.Rows8
public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.SignData.Rows9
public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.SignData.Rows10
public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.SignData.Rows11
public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.SignData.Rows12
public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.SignData.Rows13
public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.SignData.Rows14
public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.SignData.Rows15
public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.SignData.Rows16
public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.SignData.Rows17
public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.SignData.Rows18
public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.SignData.Rows19
public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.SignData.Rows20
public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.SignData.Rows21
public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.SignData.Rows22
public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.SignData.Rows23
public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.SignData.Rows24
public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.SignData.Rows25
public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.SignData.Rows26
public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.SignData.Rows27
public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.SignData.Rows28
public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.SignData.Rows29
public import Heilbronn.Ten.OneCorner.Pentagon.CaseTypes

/-! The complete tree of 202 sign splits. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.TwoLowerThreeTop

open Cover SignTrace
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def path : ℕ → List SFact
  | 0 => pathTTTmmmm
  | 1 => pathTTTmmmp
  | 2 => pathTTTmmpmmm
  | 3 => pathTTTmmpmmpmmmmmmm
  | 4 => pathTTTmmpmmpmmmmmmpmm
  | 5 => pathTTTmmpmmpmmmmmmpmp
  | 6 => pathTTTmmpmmpmmmmmmpp
  | 7 => pathTTTmmpmmpmmmmmp
  | 8 => pathTTTmmpmmpmmmmp
  | 9 => pathTTTmmpmmpmmmp
  | 10 => pathTTTmmpmmpmmp
  | 11 => pathTTTmmpmmpmp
  | 12 => pathTTTmmpmmpp
  | 13 => pathTTTmmpmpmm
  | 14 => pathTTTmmpmpmp
  | 15 => pathTTTmmpmppmmmmm
  | 16 => pathTTTmmpmppmmmmp
  | 17 => pathTTTmmpmppmmmp
  | 18 => pathTTTmmpmppmmp
  | 19 => pathTTTmmpmppmp
  | 20 => pathTTTmmpmppp
  | 21 => pathTTTmmppmm
  | 22 => pathTTTmmppmpmmmmmm
  | 23 => pathTTTmmppmpmmmmmpmm
  | 24 => pathTTTmmppmpmmmmmpmp
  | 25 => pathTTTmmppmpmmmmmpp
  | 26 => pathTTTmmppmpmmmmp
  | 27 => pathTTTmmppmpmmmp
  | 28 => pathTTTmmppmpmmp
  | 29 => pathTTTmmppmpmp
  | 30 => pathTTTmmppmpp
  | 31 => pathTTTmmpppmmm
  | 32 => pathTTTmmpppmmpmmm
  | 33 => pathTTTmmpppmmpmmp
  | 34 => pathTTTmmpppmmpmp
  | 35 => pathTTTmmpppmmpp
  | 36 => pathTTTmmpppmp
  | 37 => pathTTTmmppppmmmmmm
  | 38 => pathTTTmmppppmmmmmpmm
  | 39 => pathTTTmmppppmmmmmpmp
  | 40 => pathTTTmmppppmmmmmpp
  | 41 => pathTTTmmppppmmmmp
  | 42 => pathTTTmmppppmmmp
  | 43 => pathTTTmmppppmmp
  | 44 => pathTTTmmppppmp
  | 45 => pathTTTmmppppp
  | 46 => pathTTTmpmmm
  | 47 => pathTTTmpmmpmmmmmm
  | 48 => pathTTTmpmmpmmmmmpmm
  | 49 => pathTTTmpmmpmmmmmpmp
  | 50 => pathTTTmpmmpmmmmmpp
  | 51 => pathTTTmpmmpmmmmp
  | 52 => pathTTTmpmmpmmmp
  | 53 => pathTTTmpmmpmmp
  | 54 => pathTTTmpmmpmp
  | 55 => pathTTTmpmmpp
  | 56 => pathTTTmpmpm
  | 57 => pathTTTmpmppmmmmmm
  | 58 => pathTTTmpmppmmmmmpmm
  | 59 => pathTTTmpmppmmmmmpmp
  | 60 => pathTTTmpmppmmmmmpp
  | 61 => pathTTTmpmppmmmmp
  | 62 => pathTTTmpmppmmmp
  | 63 => pathTTTmpmppmmp
  | 64 => pathTTTmpmppmp
  | 65 => pathTTTmpmppp
  | 66 => pathTTTmppmmm
  | 67 => pathTTTmppmmpmmmmmm
  | 68 => pathTTTmppmmpmmmmmpmm
  | 69 => pathTTTmppmmpmmmmmpmpm
  | 70 => pathTTTmppmmpmmmmmpmpp
  | 71 => pathTTTmppmmpmmmmmpp
  | 72 => pathTTTmppmmpmmmmp
  | 73 => pathTTTmppmmpmmmp
  | 74 => pathTTTmppmmpmmp
  | 75 => pathTTTmppmmpmp
  | 76 => pathTTTmppmmpp
  | 77 => pathTTTmppmpmm
  | 78 => pathTTTmppmpmpmmm
  | 79 => pathTTTmppmpmpmmp
  | 80 => pathTTTmppmpmpmp
  | 81 => pathTTTmppmpmpp
  | 82 => pathTTTmppmppmmmmmm
  | 83 => pathTTTmppmppmmmmmpmm
  | 84 => pathTTTmppmppmmmmmpmp
  | 85 => pathTTTmppmppmmmmmpp
  | 86 => pathTTTmppmppmmmmp
  | 87 => pathTTTmppmppmmmp
  | 88 => pathTTTmppmppmmp
  | 89 => pathTTTmppmppmp
  | 90 => pathTTTmppmppp
  | 91 => pathTTTmpppmm
  | 92 => pathTTTmpppmpmmmm
  | 93 => pathTTTmpppmpmmmp
  | 94 => pathTTTmpppmpmmp
  | 95 => pathTTTmpppmpmp
  | 96 => pathTTTmpppmpp
  | 97 => pathTTTmppppmmm
  | 98 => pathTTTmppppmmpmm
  | 99 => pathTTTmppppmmpmp
  | 100 => pathTTTmppppmmpp
  | 101 => pathTTTmppppmp
  | 102 => pathTTTmpppppmmm
  | 103 => pathTTTmpppppmmp
  | 104 => pathTTTmpppppmp
  | 105 => pathTTTmpppppp
  | 106 => pathTTTpmmmm
  | 107 => pathTTTpmmmp
  | 108 => pathTTTpmmpm
  | 109 => pathTTTpmmpp
  | 110 => pathTTTpmpmmmm
  | 111 => pathTTTpmpmmmpm
  | 112 => pathTTTpmpmmmpp
  | 113 => pathTTTpmpmmpm
  | 114 => pathTTTpmpmmppm
  | 115 => pathTTTpmpmmppp
  | 116 => pathTTTpmpmpmm
  | 117 => pathTTTpmpmpmp
  | 118 => pathTTTpmpmpp
  | 119 => pathTTTpmppmmm
  | 120 => pathTTTpmppmmpmmmmmm
  | 121 => pathTTTpmppmmpmmmmmpmm
  | 122 => pathTTTpmppmmpmmmmmpmpm
  | 123 => pathTTTpmppmmpmmmmmpmpp
  | 124 => pathTTTpmppmmpmmmmmpp
  | 125 => pathTTTpmppmmpmmmmp
  | 126 => pathTTTpmppmmpmmmp
  | 127 => pathTTTpmppmmpmmp
  | 128 => pathTTTpmppmmpmp
  | 129 => pathTTTpmppmmpp
  | 130 => pathTTTpmppmpmmmm
  | 131 => pathTTTpmppmpmmmp
  | 132 => pathTTTpmppmpmmp
  | 133 => pathTTTpmppmpmp
  | 134 => pathTTTpmppmppmmmmmm
  | 135 => pathTTTpmppmppmmmmmpmm
  | 136 => pathTTTpmppmppmmmmmpmp
  | 137 => pathTTTpmppmppmmmmmpp
  | 138 => pathTTTpmppmppmmmmp
  | 139 => pathTTTpmppmppmmmp
  | 140 => pathTTTpmppmppmmp
  | 141 => pathTTTpmppmppmp
  | 142 => pathTTTpmppmppp
  | 143 => pathTTTpmpppmm
  | 144 => pathTTTpmpppmpmmmm
  | 145 => pathTTTpmpppmpmmmp
  | 146 => pathTTTpmpppmpmmp
  | 147 => pathTTTpmpppmpmp
  | 148 => pathTTTpmpppmpp
  | 149 => pathTTTpmppppm
  | 150 => pathTTTpmpppppmmm
  | 151 => pathTTTpmpppppmmp
  | 152 => pathTTTpmpppppmp
  | 153 => pathTTTpmpppppp
  | 154 => pathTTTppm
  | 155 => pathTTTpppmmm
  | 156 => pathTTTpppmmpmmmmm
  | 157 => pathTTTpppmmpmmmmpmm
  | 158 => pathTTTpppmmpmmmmpmpm
  | 159 => pathTTTpppmmpmmmmpmpp
  | 160 => pathTTTpppmmpmmmmpp
  | 161 => pathTTTpppmmpmmmp
  | 162 => pathTTTpppmmpmmp
  | 163 => pathTTTpppmmpmp
  | 164 => pathTTTpppmmpp
  | 165 => pathTTTpppmpmm
  | 166 => pathTTTpppmpmpmmm
  | 167 => pathTTTpppmpmpmmp
  | 168 => pathTTTpppmpmpmp
  | 169 => pathTTTpppmpmpp
  | 170 => pathTTTpppmppmmmmm
  | 171 => pathTTTpppmppmmmmpmm
  | 172 => pathTTTpppmppmmmmpmp
  | 173 => pathTTTpppmppmmmmpp
  | 174 => pathTTTpppmppmmmp
  | 175 => pathTTTpppmppmmp
  | 176 => pathTTTpppmppmp
  | 177 => pathTTTpppmppp
  | 178 => pathTTTppppmmm
  | 179 => pathTTTppppmmpmmmm
  | 180 => pathTTTppppmmpmmmp
  | 181 => pathTTTppppmmpmmp
  | 182 => pathTTTppppmmpmp
  | 183 => pathTTTppppmmpp
  | 184 => pathTTTppppmpmm
  | 185 => pathTTTppppmpmp
  | 186 => pathTTTppppmpp
  | 187 => pathTTTpppppmmm
  | 188 => pathTTTpppppmmpmmmm
  | 189 => pathTTTpppppmmpmmmp
  | 190 => pathTTTpppppmmpmmp
  | 191 => pathTTTpppppmmpmp
  | 192 => pathTTTpppppmmpp
  | 193 => pathTTTpppppmpmm
  | 194 => pathTTTpppppmpmpmmm
  | 195 => pathTTTpppppmpmpmmp
  | 196 => pathTTTpppppmpmpmp
  | 197 => pathTTTpppppmpmpp
  | 198 => pathTTTpppppmppmm
  | 199 => pathTTTpppppmppmp
  | 200 => pathTTTpppppmppp
  | 201 => pathTTTppppppm
  | 202 => pathTTTppppppp
  | _ => []

def tree : Cover.Tree Pentagon.Split :=
  .node ⟨(3,7,8),by decide⟩ [
    .node ⟨(3,7,9),by decide⟩ [
      .node ⟨(3,8,9),by decide⟩ [
        .node ⟨(7,8,9),by decide⟩ [
          .closed 0,
          .closed 1],
        .node ⟨(4,8,9),by decide⟩ [
          .node ⟨(2,5,6),by decide⟩ [
            .node ⟨(0,5,7),by decide⟩ [
              .closed 2,
              .node ⟨(0,6,7),by decide⟩ [
                .node ⟨(0,6,8),by decide⟩ [
                  .node ⟨(0,6,9),by decide⟩ [
                    .node ⟨(2,7,8),by decide⟩ [
                      .node ⟨(2,7,9),by decide⟩ [
                        .node ⟨(1,8,9),by decide⟩ [
                          .node ⟨(0,3,5),by decide⟩ [
                            .closed 3,
                            .node ⟨(0,4,6),by decide⟩ [
                              .node ⟨(5,7,8),by decide⟩ [
                                .closed 4,
                                .closed 5],
                              .closed 6]],
                          .closed 7],
                        .closed 8],
                      .closed 9],
                    .closed 10],
                  .closed 11],
                .closed 12]],
            .node ⟨(0,5,7),by decide⟩ [
              .node ⟨(0,5,8),by decide⟩ [
                .closed 13,
                .closed 14],
              .node ⟨(0,6,7),by decide⟩ [
                .node ⟨(0,6,8),by decide⟩ [
                  .node ⟨(0,6,9),by decide⟩ [
                    .node ⟨(2,7,8),by decide⟩ [
                      .node ⟨(2,7,9),by decide⟩ [
                        .closed 15,
                        .closed 16],
                      .closed 17],
                    .closed 18],
                  .closed 19],
                .closed 20]]],
          .node ⟨(2,5,6),by decide⟩ [
            .node ⟨(0,5,7),by decide⟩ [
              .closed 21,
              .node ⟨(0,6,7),by decide⟩ [
                .node ⟨(0,6,8),by decide⟩ [
                  .node ⟨(0,6,9),by decide⟩ [
                    .node ⟨(2,7,8),by decide⟩ [
                      .node ⟨(2,7,9),by decide⟩ [
                        .node ⟨(0,3,5),by decide⟩ [
                          .closed 22,
                          .node ⟨(0,4,6),by decide⟩ [
                            .node ⟨(5,7,8),by decide⟩ [
                              .closed 23,
                              .closed 24],
                            .closed 25]],
                        .closed 26],
                      .closed 27],
                    .closed 28],
                  .closed 29],
                .closed 30]],
            .node ⟨(0,5,7),by decide⟩ [
              .node ⟨(0,5,8),by decide⟩ [
                .node ⟨(0,5,9),by decide⟩ [
                  .closed 31,
                  .node ⟨(0,6,9),by decide⟩ [
                    .node ⟨(2,7,8),by decide⟩ [
                      .node ⟨(2,7,9),by decide⟩ [
                        .closed 32,
                        .closed 33],
                      .closed 34],
                    .closed 35]],
                .closed 36],
              .node ⟨(0,6,7),by decide⟩ [
                .node ⟨(0,6,8),by decide⟩ [
                  .node ⟨(0,6,9),by decide⟩ [
                    .node ⟨(2,7,8),by decide⟩ [
                      .node ⟨(2,7,9),by decide⟩ [
                        .node ⟨(0,3,5),by decide⟩ [
                          .closed 37,
                          .node ⟨(0,4,6),by decide⟩ [
                            .node ⟨(3,5,6),by decide⟩ [
                              .closed 38,
                              .closed 39],
                            .closed 40]],
                        .closed 41],
                      .closed 42],
                    .closed 43],
                  .closed 44],
                .closed 45]]]]],
      .node ⟨(4,7,9),by decide⟩ [
        .node ⟨(2,5,6),by decide⟩ [
          .node ⟨(0,5,7),by decide⟩ [
            .closed 46,
            .node ⟨(0,6,7),by decide⟩ [
              .node ⟨(0,6,8),by decide⟩ [
                .node ⟨(0,6,9),by decide⟩ [
                  .node ⟨(2,7,8),by decide⟩ [
                    .node ⟨(1,7,9),by decide⟩ [
                      .node ⟨(0,3,5),by decide⟩ [
                        .closed 47,
                        .node ⟨(0,4,6),by decide⟩ [
                          .node ⟨(5,7,8),by decide⟩ [
                            .closed 48,
                            .closed 49],
                          .closed 50]],
                      .closed 51],
                    .closed 52],
                  .closed 53],
                .closed 54],
              .closed 55]],
          .node ⟨(0,5,7),by decide⟩ [
            .closed 56,
            .node ⟨(0,6,7),by decide⟩ [
              .node ⟨(0,6,8),by decide⟩ [
                .node ⟨(0,6,9),by decide⟩ [
                  .node ⟨(2,7,8),by decide⟩ [
                    .node ⟨(1,7,9),by decide⟩ [
                      .node ⟨(0,3,5),by decide⟩ [
                        .closed 57,
                        .node ⟨(0,4,6),by decide⟩ [
                          .node ⟨(3,5,6),by decide⟩ [
                            .closed 58,
                            .closed 59],
                          .closed 60]],
                      .closed 61],
                    .closed 62],
                  .closed 63],
                .closed 64],
              .closed 65]]],
        .node ⟨(4,8,9),by decide⟩ [
          .node ⟨(2,5,6),by decide⟩ [
            .node ⟨(0,5,7),by decide⟩ [
              .closed 66,
              .node ⟨(0,6,7),by decide⟩ [
                .node ⟨(0,6,8),by decide⟩ [
                  .node ⟨(0,6,9),by decide⟩ [
                    .node ⟨(2,7,8),by decide⟩ [
                      .node ⟨(1,8,9),by decide⟩ [
                        .node ⟨(0,3,5),by decide⟩ [
                          .closed 67,
                          .node ⟨(0,4,6),by decide⟩ [
                            .node ⟨(5,7,8),by decide⟩ [
                              .closed 68,
                              .node ⟨(6,8,9),by decide⟩ [
                                .closed 69,
                                .closed 70]],
                            .closed 71]],
                        .closed 72],
                      .closed 73],
                    .closed 74],
                  .closed 75],
                .closed 76]],
            .node ⟨(0,5,7),by decide⟩ [
              .node ⟨(0,5,8),by decide⟩ [
                .closed 77,
                .node ⟨(0,6,8),by decide⟩ [
                  .node ⟨(0,6,9),by decide⟩ [
                    .node ⟨(2,7,8),by decide⟩ [
                      .closed 78,
                      .closed 79],
                    .closed 80],
                  .closed 81]],
              .node ⟨(0,6,7),by decide⟩ [
                .node ⟨(0,6,8),by decide⟩ [
                  .node ⟨(0,6,9),by decide⟩ [
                    .node ⟨(2,7,8),by decide⟩ [
                      .node ⟨(1,8,9),by decide⟩ [
                        .node ⟨(0,3,5),by decide⟩ [
                          .closed 82,
                          .node ⟨(0,4,6),by decide⟩ [
                            .node ⟨(3,5,6),by decide⟩ [
                              .closed 83,
                              .closed 84],
                            .closed 85]],
                        .closed 86],
                      .closed 87],
                    .closed 88],
                  .closed 89],
                .closed 90]]],
          .node ⟨(2,5,6),by decide⟩ [
            .node ⟨(0,5,7),by decide⟩ [
              .closed 91,
              .node ⟨(0,6,7),by decide⟩ [
                .node ⟨(0,6,8),by decide⟩ [
                  .node ⟨(0,6,9),by decide⟩ [
                    .node ⟨(2,7,8),by decide⟩ [
                      .closed 92,
                      .closed 93],
                    .closed 94],
                  .closed 95],
                .closed 96]],
            .node ⟨(0,5,7),by decide⟩ [
              .node ⟨(0,5,8),by decide⟩ [
                .node ⟨(0,5,9),by decide⟩ [
                  .closed 97,
                  .node ⟨(0,6,9),by decide⟩ [
                    .node ⟨(2,7,8),by decide⟩ [
                      .closed 98,
                      .closed 99],
                    .closed 100]],
                .closed 101],
              .node ⟨(0,6,7),by decide⟩ [
                .node ⟨(0,6,8),by decide⟩ [
                  .node ⟨(0,6,9),by decide⟩ [
                    .closed 102,
                    .closed 103],
                  .closed 104],
                .closed 105]]]]]],
    .node ⟨(4,7,8),by decide⟩ [
      .node ⟨(3,7,9),by decide⟩ [
        .node ⟨(2,5,6),by decide⟩ [
          .node ⟨(0,5,7),by decide⟩ [
            .closed 106,
            .closed 107],
          .node ⟨(0,5,7),by decide⟩ [
            .closed 108,
            .closed 109]],
        .node ⟨(4,7,9),by decide⟩ [
          .node ⟨(3,8,9),by decide⟩ [
            .node ⟨(2,5,6),by decide⟩ [
              .node ⟨(0,5,7),by decide⟩ [
                .closed 110,
                .node ⟨(0,6,7),by decide⟩ [
                  .closed 111,
                  .closed 112]],
              .node ⟨(0,5,7),by decide⟩ [
                .closed 113,
                .node ⟨(0,6,7),by decide⟩ [
                  .closed 114,
                  .closed 115]]],
            .node ⟨(4,8,9),by decide⟩ [
              .node ⟨(7,8,9),by decide⟩ [
                .closed 116,
                .closed 117],
              .closed 118]],
          .node ⟨(3,8,9),by decide⟩ [
            .node ⟨(2,5,6),by decide⟩ [
              .node ⟨(0,5,7),by decide⟩ [
                .closed 119,
                .node ⟨(0,6,7),by decide⟩ [
                  .node ⟨(0,6,8),by decide⟩ [
                    .node ⟨(0,6,9),by decide⟩ [
                      .node ⟨(1,7,8),by decide⟩ [
                        .node ⟨(2,8,9),by decide⟩ [
                          .node ⟨(0,3,5),by decide⟩ [
                            .closed 120,
                            .node ⟨(0,4,6),by decide⟩ [
                              .node ⟨(5,8,9),by decide⟩ [
                                .closed 121,
                                .node ⟨(6,7,8),by decide⟩ [
                                  .closed 122,
                                  .closed 123]],
                              .closed 124]],
                          .closed 125],
                        .closed 126],
                      .closed 127],
                    .closed 128],
                  .closed 129]],
              .node ⟨(0,5,7),by decide⟩ [
                .node ⟨(0,5,8),by decide⟩ [
                  .node ⟨(0,5,9),by decide⟩ [
                    .node ⟨(1,7,8),by decide⟩ [
                      .closed 130,
                      .closed 131],
                    .closed 132],
                  .closed 133],
                .node ⟨(0,6,7),by decide⟩ [
                  .node ⟨(0,6,8),by decide⟩ [
                    .node ⟨(0,6,9),by decide⟩ [
                      .node ⟨(1,7,8),by decide⟩ [
                        .node ⟨(2,8,9),by decide⟩ [
                          .node ⟨(0,3,5),by decide⟩ [
                            .closed 134,
                            .node ⟨(0,4,6),by decide⟩ [
                              .node ⟨(3,5,6),by decide⟩ [
                                .closed 135,
                                .closed 136],
                              .closed 137]],
                          .closed 138],
                        .closed 139],
                      .closed 140],
                    .closed 141],
                  .closed 142]]],
            .node ⟨(2,5,6),by decide⟩ [
              .node ⟨(0,5,7),by decide⟩ [
                .closed 143,
                .node ⟨(0,6,7),by decide⟩ [
                  .node ⟨(0,6,8),by decide⟩ [
                    .node ⟨(0,6,9),by decide⟩ [
                      .node ⟨(1,7,8),by decide⟩ [
                        .closed 144,
                        .closed 145],
                      .closed 146],
                    .closed 147],
                  .closed 148]],
              .node ⟨(0,5,7),by decide⟩ [
                .closed 149,
                .node ⟨(0,6,7),by decide⟩ [
                  .node ⟨(0,6,8),by decide⟩ [
                    .node ⟨(0,6,9),by decide⟩ [
                      .closed 150,
                      .closed 151],
                    .closed 152],
                  .closed 153]]]]]],
      .node ⟨(3,7,9),by decide⟩ [
        .closed 154,
        .node ⟨(4,7,9),by decide⟩ [
          .node ⟨(2,5,6),by decide⟩ [
            .node ⟨(0,5,7),by decide⟩ [
              .closed 155,
              .node ⟨(0,6,7),by decide⟩ [
                .node ⟨(0,6,8),by decide⟩ [
                  .node ⟨(0,6,9),by decide⟩ [
                    .node ⟨(1,7,9),by decide⟩ [
                      .node ⟨(0,3,5),by decide⟩ [
                        .closed 156,
                        .node ⟨(0,4,6),by decide⟩ [
                          .node ⟨(6,7,9),by decide⟩ [
                            .closed 157,
                            .node ⟨(6,8,9),by decide⟩ [
                              .closed 158,
                              .closed 159]],
                          .closed 160]],
                      .closed 161],
                    .closed 162],
                  .closed 163],
                .closed 164]],
            .node ⟨(0,5,7),by decide⟩ [
              .node ⟨(0,5,8),by decide⟩ [
                .closed 165,
                .node ⟨(0,6,8),by decide⟩ [
                  .node ⟨(0,6,9),by decide⟩ [
                    .node ⟨(1,7,9),by decide⟩ [
                      .closed 166,
                      .closed 167],
                    .closed 168],
                  .closed 169]],
              .node ⟨(0,6,7),by decide⟩ [
                .node ⟨(0,6,8),by decide⟩ [
                  .node ⟨(0,6,9),by decide⟩ [
                    .node ⟨(1,7,9),by decide⟩ [
                      .node ⟨(0,3,5),by decide⟩ [
                        .closed 170,
                        .node ⟨(0,4,6),by decide⟩ [
                          .node ⟨(3,5,6),by decide⟩ [
                            .closed 171,
                            .closed 172],
                          .closed 173]],
                      .closed 174],
                    .closed 175],
                  .closed 176],
                .closed 177]]],
          .node ⟨(3,8,9),by decide⟩ [
            .node ⟨(2,5,6),by decide⟩ [
              .node ⟨(0,5,7),by decide⟩ [
                .closed 178,
                .node ⟨(0,6,7),by decide⟩ [
                  .node ⟨(0,6,8),by decide⟩ [
                    .node ⟨(0,6,9),by decide⟩ [
                      .node ⟨(2,8,9),by decide⟩ [
                        .closed 179,
                        .closed 180],
                      .closed 181],
                    .closed 182],
                  .closed 183]],
              .node ⟨(0,5,7),by decide⟩ [
                .node ⟨(0,5,8),by decide⟩ [
                  .closed 184,
                  .closed 185],
                .closed 186]],
            .node ⟨(4,8,9),by decide⟩ [
              .node ⟨(2,5,6),by decide⟩ [
                .node ⟨(0,5,7),by decide⟩ [
                  .closed 187,
                  .node ⟨(0,6,7),by decide⟩ [
                    .node ⟨(0,6,8),by decide⟩ [
                      .node ⟨(0,6,9),by decide⟩ [
                        .node ⟨(1,8,9),by decide⟩ [
                          .closed 188,
                          .closed 189],
                        .closed 190],
                      .closed 191],
                    .closed 192]],
                .node ⟨(0,5,7),by decide⟩ [
                  .node ⟨(0,5,8),by decide⟩ [
                    .closed 193,
                    .node ⟨(0,6,8),by decide⟩ [
                      .node ⟨(0,6,9),by decide⟩ [
                        .node ⟨(1,8,9),by decide⟩ [
                          .closed 194,
                          .closed 195],
                        .closed 196],
                      .closed 197]],
                  .node ⟨(0,6,7),by decide⟩ [
                    .node ⟨(0,6,8),by decide⟩ [
                      .closed 198,
                      .closed 199],
                    .closed 200]]],
              .node ⟨(7,8,9),by decide⟩ [
                .closed 201,
                .closed 202]]]]]]]

end Heilbronn.Ten.OneCorner.TwoLowerThreeTop
