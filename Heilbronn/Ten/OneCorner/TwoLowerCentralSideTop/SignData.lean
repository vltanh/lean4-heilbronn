module

public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.SignData.Rows1
public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.SignData.Rows2
public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.SignData.Rows3
public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.SignData.Rows4
public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.SignData.Rows5
public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.SignData.Rows6
public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.SignData.Rows7
public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.SignData.Rows8
public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.SignData.Rows9
public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.SignData.Rows10
public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.SignData.Rows11
public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.SignData.Rows12
public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.SignData.Rows13
public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.SignData.Rows14
public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.SignData.Rows15
public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.SignData.Rows16
public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.SignData.Rows17
public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.SignData.Rows18
public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.SignData.Rows19
public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.SignData.Rows20
public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.SignData.Rows21
public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.SignData.Rows22
public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.SignData.Rows23
public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.SignData.Rows24
public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.SignData.Rows25
public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.SignData.Rows26
public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.SignData.Rows27
public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.SignData.Rows28
public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.SignData.Rows29
public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.SignData.Rows30
public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.SignData.Rows31
public import Heilbronn.Ten.OneCorner.Pentagon.CaseTypes

/-! The complete six trees of 205 sign splits. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop

open Cover SignTrace
open TwoLowerThreeTop (Step conclusions)
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def path : ℕ → List SFact
  | 0 => pathURT
  | 1 => pathRUTmmm
  | 2 => pathRUTmmpmmmmm
  | 3 => pathRUTmmpmmmmpmm
  | 4 => pathRUTmmpmmmmpmpm
  | 5 => pathRUTmmpmmmmpmppm
  | 6 => pathRUTmmpmmmmpmpppm
  | 7 => pathRUTmmpmmmmpmppppm
  | 8 => pathRUTmmpmmmmpmppppp
  | 9 => pathRUTmmpmmmmpp
  | 10 => pathRUTmmpmmmp
  | 11 => pathRUTmmpmmpmmmmmm
  | 12 => pathRUTmmpmmpmmmmmp
  | 13 => pathRUTmmpmmpmmmmp
  | 14 => pathRUTmmpmmpmmmpmm
  | 15 => pathRUTmmpmmpmmmpmpm
  | 16 => pathRUTmmpmmpmmmpmppm
  | 17 => pathRUTmmpmmpmmmpmppp
  | 18 => pathRUTmmpmmpmmmpp
  | 19 => pathRUTmmpmmpmmp
  | 20 => pathRUTmmpmmpmp
  | 21 => pathRUTmmpmmppmmmm
  | 22 => pathRUTmmpmmppmmmpm
  | 23 => pathRUTmmpmmppmmmppm
  | 24 => pathRUTmmpmmppmmmppp
  | 25 => pathRUTmmpmmppmmp
  | 26 => pathRUTmmpmmppmpm
  | 27 => pathRUTmmpmmppmpp
  | 28 => pathRUTmmpmmpppmm
  | 29 => pathRUTmmpmmpppmp
  | 30 => pathRUTmmpmmpppp
  | 31 => pathRUTmmpmp
  | 32 => pathRUTmmpp
  | 33 => pathRUTmp
  | 34 => pathRUTpmmmm
  | 35 => pathRUTpmmmpmm
  | 36 => pathRUTpmmmpmp
  | 37 => pathRUTpmmmppmmm
  | 38 => pathRUTpmmmppmmpm
  | 39 => pathRUTpmmmppmmpp
  | 40 => pathRUTpmmmppmp
  | 41 => pathRUTpmmmppp
  | 42 => pathRUTpmmpmm
  | 43 => pathRUTpmmpmpm
  | 44 => pathRUTpmmpmppm
  | 45 => pathRUTpmmpmpppmm
  | 46 => pathRUTpmmpmpppmpm
  | 47 => pathRUTpmmpmpppmpp
  | 48 => pathRUTpmmpmpppp
  | 49 => pathRUTpmmpp
  | 50 => pathRUTpmpmmm
  | 51 => pathRUTpmpmmpmmmmm
  | 52 => pathRUTpmpmmpmmmmp
  | 53 => pathRUTpmpmmpmmmp
  | 54 => pathRUTpmpmmpmmp
  | 55 => pathRUTpmpmmpmp
  | 56 => pathRUTpmpmmppmmm
  | 57 => pathRUTpmpmmppmmpm
  | 58 => pathRUTpmpmmppmmpp
  | 59 => pathRUTpmpmmppmp
  | 60 => pathRUTpmpmmpppmm
  | 61 => pathRUTpmpmmpppmp
  | 62 => pathRUTpmpmmpppp
  | 63 => pathRUTpmpmp
  | 64 => pathRUTpmpp
  | 65 => pathRUTpp
  | 66 => pathRTUmmm
  | 67 => pathRTUmmpmmmm
  | 68 => pathRTUmmpmmmpmm
  | 69 => pathRTUmmpmmmpmpmm
  | 70 => pathRTUmmpmmmpmpmp
  | 71 => pathRTUmmpmmmpmpp
  | 72 => pathRTUmmpmmmpp
  | 73 => pathRTUmmpmmpmmmm
  | 74 => pathRTUmmpmmpmmmpmm
  | 75 => pathRTUmmpmmpmmmpmpmmm
  | 76 => pathRTUmmpmmpmmmpmpmmp
  | 77 => pathRTUmmpmmpmmmpmpmp
  | 78 => pathRTUmmpmmpmmmpmpp
  | 79 => pathRTUmmpmmpmmmpp
  | 80 => pathRTUmmpmmpmmp
  | 81 => pathRTUmmpmmpmp
  | 82 => pathRTUmmpmmppmmmm
  | 83 => pathRTUmmpmmppmmmp
  | 84 => pathRTUmmpmmppmmp
  | 85 => pathRTUmmpmmppmp
  | 86 => pathRTUmmpmmppp
  | 87 => pathRTUmmpmp
  | 88 => pathRTUmmpp
  | 89 => pathRTUmp
  | 90 => pathRTUpmm
  | 91 => pathRTUpmpmmm
  | 92 => pathRTUpmpmmpmmmm
  | 93 => pathRTUpmpmmpmmmpm
  | 94 => pathRTUpmpmmpmmmppm
  | 95 => pathRTUpmpmmpmmmppp
  | 96 => pathRTUpmpmmpmmp
  | 97 => pathRTUpmpmmpmp
  | 98 => pathRTUpmpmmppmmm
  | 99 => pathRTUpmpmmppmmpm
  | 100 => pathRTUpmpmmppmmpp
  | 101 => pathRTUpmpmmppmp
  | 102 => pathRTUpmpmmppp
  | 103 => pathRTUpmpmpm
  | 104 => pathRTUpmpmppm
  | 105 => pathRTUpmpmppp
  | 106 => pathRTUpmpp
  | 107 => pathRTUpp
  | 108 => pathUTLmm
  | 109 => pathUTLmpmmm
  | 110 => pathUTLmpmmpmmmmm
  | 111 => pathUTLmpmmpmmmmpm
  | 112 => pathUTLmpmmpmmmmppm
  | 113 => pathUTLmpmmpmmmmppp
  | 114 => pathUTLmpmmpmmmp
  | 115 => pathUTLmpmmpmmp
  | 116 => pathUTLmpmmpmpmmm
  | 117 => pathUTLmpmmpmpmmpmm
  | 118 => pathUTLmpmmpmpmmpmpm
  | 119 => pathUTLmpmmpmpmmpmppmm
  | 120 => pathUTLmpmmpmpmmpmppmp
  | 121 => pathUTLmpmmpmpmmpmppp
  | 122 => pathUTLmpmmpmpmmpp
  | 123 => pathUTLmpmmpmpmp
  | 124 => pathUTLmpmmpmppm
  | 125 => pathUTLmpmmpmpppm
  | 126 => pathUTLmpmmpmpppp
  | 127 => pathUTLmpmmpp
  | 128 => pathUTLmpmp
  | 129 => pathUTLmpp
  | 130 => pathUTLpmmm
  | 131 => pathUTLpmmpm
  | 132 => pathUTLpmmpp
  | 133 => pathUTLpmpmm
  | 134 => pathUTLpmpmpmm
  | 135 => pathUTLpmpmpmpm
  | 136 => pathUTLpmpmpmpp
  | 137 => pathUTLpmpmpp
  | 138 => pathUTLpmpp
  | 139 => pathUTLppmmm
  | 140 => pathUTLppmmpmm
  | 141 => pathUTLppmmpmpmmm
  | 142 => pathUTLppmmpmpmmpmm
  | 143 => pathUTLppmmpmpmmpmp
  | 144 => pathUTLppmmpmpmmpp
  | 145 => pathUTLppmmpmpmp
  | 146 => pathUTLppmmpmppm
  | 147 => pathUTLppmmpmpppm
  | 148 => pathUTLppmmpmppppm
  | 149 => pathUTLppmmpmppppp
  | 150 => pathUTLppmmpp
  | 151 => pathUTLppmp
  | 152 => pathUTLppp
  | 153 => pathTULmm
  | 154 => pathTULmpmmm
  | 155 => pathTULmpmmpmmmmm
  | 156 => pathTULmpmmpmmmmpmmmm
  | 157 => pathTULmpmmpmmmmpmmmp
  | 158 => pathTULmpmmpmmmmpmmp
  | 159 => pathTULmpmmpmmmmpmp
  | 160 => pathTULmpmmpmmmmpp
  | 161 => pathTULmpmmpmmmp
  | 162 => pathTULmpmmpmmp
  | 163 => pathTULmpmmpmpmmm
  | 164 => pathTULmpmmpmpmmpmm
  | 165 => pathTULmpmmpmpmmpmpmmm
  | 166 => pathTULmpmmpmpmmpmpmmp
  | 167 => pathTULmpmmpmpmmpmpmp
  | 168 => pathTULmpmmpmpmmpmpp
  | 169 => pathTULmpmmpmpmmpp
  | 170 => pathTULmpmmpmpmpm
  | 171 => pathTULmpmmpmpmppm
  | 172 => pathTULmpmmpmpmppp
  | 173 => pathTULmpmmpmppm
  | 174 => pathTULmpmmpmpppmm
  | 175 => pathTULmpmmpmpppmpmm
  | 176 => pathTULmpmmpmpppmpmp
  | 177 => pathTULmpmmpmpppmpp
  | 178 => pathTULmpmmpmpppp
  | 179 => pathTULmpmmppm
  | 180 => pathTULmpmmpppm
  | 181 => pathTULmpmmppppm
  | 182 => pathTULmpmmpppppm
  | 183 => pathTULmpmmpppppp
  | 184 => pathTULmpmp
  | 185 => pathTULmpp
  | 186 => pathTULpmm
  | 187 => pathTULpmpmm
  | 188 => pathTULpmpmpm
  | 189 => pathTULpmpmpp
  | 190 => pathTULpmpp
  | 191 => pathTULppmmm
  | 192 => pathTULppmmpmm
  | 193 => pathTULppmmpmpmmm
  | 194 => pathTULppmmpmpmmpm
  | 195 => pathTULppmmpmpmmpp
  | 196 => pathTULppmmpmpmp
  | 197 => pathTULppmmpmppm
  | 198 => pathTULppmmpmpppm
  | 199 => pathTULppmmpmppppm
  | 200 => pathTULppmmpmpppppmm
  | 201 => pathTULppmmpmpppppmp
  | 202 => pathTULppmmpmpppppp
  | 203 => pathTULppmmppm
  | 204 => pathTULppmmpppm
  | 205 => pathTULppmmppppm
  | 206 => pathTULppmmppppp
  | 207 => pathTULppmpm
  | 208 => pathTULppmpp
  | 209 => pathTULppp
  | 210 => pathTLU
  | _ => []

def leafMode : ℕ → Fin 6
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 1
  | 10 => 1
  | 11 => 1
  | 12 => 1
  | 13 => 1
  | 14 => 1
  | 15 => 1
  | 16 => 1
  | 17 => 1
  | 18 => 1
  | 19 => 1
  | 20 => 1
  | 21 => 1
  | 22 => 1
  | 23 => 1
  | 24 => 1
  | 25 => 1
  | 26 => 1
  | 27 => 1
  | 28 => 1
  | 29 => 1
  | 30 => 1
  | 31 => 1
  | 32 => 1
  | 33 => 1
  | 34 => 1
  | 35 => 1
  | 36 => 1
  | 37 => 1
  | 38 => 1
  | 39 => 1
  | 40 => 1
  | 41 => 1
  | 42 => 1
  | 43 => 1
  | 44 => 1
  | 45 => 1
  | 46 => 1
  | 47 => 1
  | 48 => 1
  | 49 => 1
  | 50 => 1
  | 51 => 1
  | 52 => 1
  | 53 => 1
  | 54 => 1
  | 55 => 1
  | 56 => 1
  | 57 => 1
  | 58 => 1
  | 59 => 1
  | 60 => 1
  | 61 => 1
  | 62 => 1
  | 63 => 1
  | 64 => 1
  | 65 => 1
  | 66 => 2
  | 67 => 2
  | 68 => 2
  | 69 => 2
  | 70 => 2
  | 71 => 2
  | 72 => 2
  | 73 => 2
  | 74 => 2
  | 75 => 2
  | 76 => 2
  | 77 => 2
  | 78 => 2
  | 79 => 2
  | 80 => 2
  | 81 => 2
  | 82 => 2
  | 83 => 2
  | 84 => 2
  | 85 => 2
  | 86 => 2
  | 87 => 2
  | 88 => 2
  | 89 => 2
  | 90 => 2
  | 91 => 2
  | 92 => 2
  | 93 => 2
  | 94 => 2
  | 95 => 2
  | 96 => 2
  | 97 => 2
  | 98 => 2
  | 99 => 2
  | 100 => 2
  | 101 => 2
  | 102 => 2
  | 103 => 2
  | 104 => 2
  | 105 => 2
  | 106 => 2
  | 107 => 2
  | 108 => 3
  | 109 => 3
  | 110 => 3
  | 111 => 3
  | 112 => 3
  | 113 => 3
  | 114 => 3
  | 115 => 3
  | 116 => 3
  | 117 => 3
  | 118 => 3
  | 119 => 3
  | 120 => 3
  | 121 => 3
  | 122 => 3
  | 123 => 3
  | 124 => 3
  | 125 => 3
  | 126 => 3
  | 127 => 3
  | 128 => 3
  | 129 => 3
  | 130 => 3
  | 131 => 3
  | 132 => 3
  | 133 => 3
  | 134 => 3
  | 135 => 3
  | 136 => 3
  | 137 => 3
  | 138 => 3
  | 139 => 3
  | 140 => 3
  | 141 => 3
  | 142 => 3
  | 143 => 3
  | 144 => 3
  | 145 => 3
  | 146 => 3
  | 147 => 3
  | 148 => 3
  | 149 => 3
  | 150 => 3
  | 151 => 3
  | 152 => 3
  | 153 => 4
  | 154 => 4
  | 155 => 4
  | 156 => 4
  | 157 => 4
  | 158 => 4
  | 159 => 4
  | 160 => 4
  | 161 => 4
  | 162 => 4
  | 163 => 4
  | 164 => 4
  | 165 => 4
  | 166 => 4
  | 167 => 4
  | 168 => 4
  | 169 => 4
  | 170 => 4
  | 171 => 4
  | 172 => 4
  | 173 => 4
  | 174 => 4
  | 175 => 4
  | 176 => 4
  | 177 => 4
  | 178 => 4
  | 179 => 4
  | 180 => 4
  | 181 => 4
  | 182 => 4
  | 183 => 4
  | 184 => 4
  | 185 => 4
  | 186 => 4
  | 187 => 4
  | 188 => 4
  | 189 => 4
  | 190 => 4
  | 191 => 4
  | 192 => 4
  | 193 => 4
  | 194 => 4
  | 195 => 4
  | 196 => 4
  | 197 => 4
  | 198 => 4
  | 199 => 4
  | 200 => 4
  | 201 => 4
  | 202 => 4
  | 203 => 4
  | 204 => 4
  | 205 => 4
  | 206 => 4
  | 207 => 4
  | 208 => 4
  | 209 => 4
  | 210 => 5
  | _ => 0

def treeURT : Cover.Tree Pentagon.Split :=
  .closed 0

def treeRUT : Cover.Tree Pentagon.Split :=
  .node ⟨(2,5,6),by decide⟩ [
    .node ⟨(0,5,7),by decide⟩ [
      .node ⟨(0,5,8),by decide⟩ [
        .closed 1,
        .node ⟨(0,6,8),by decide⟩ [
          .node ⟨(0,6,9),by decide⟩ [
            .node ⟨(1,7,8),by decide⟩ [
              .node ⟨(2,8,9),by decide⟩ [
                .node ⟨(2,4,8),by decide⟩ [
                  .closed 2,
                  .node ⟨(0,3,5),by decide⟩ [
                    .node ⟨(0,4,6),by decide⟩ [
                      .closed 3,
                      .node ⟨(0,3,8),by decide⟩ [
                        .closed 4,
                        .node ⟨(3,6,8),by decide⟩ [
                          .closed 5,
                          .node ⟨(4,5,8),by decide⟩ [
                            .closed 6,
                            .node ⟨(5,8,9),by decide⟩ [
                              .closed 7,
                              .closed 8]]]]],
                    .closed 9]],
                .closed 10],
              .node ⟨(4,7,8),by decide⟩ [
                .node ⟨(2,8,9),by decide⟩ [
                  .node ⟨(1,3,8),by decide⟩ [
                    .node ⟨(2,4,8),by decide⟩ [
                      .node ⟨(0,3,5),by decide⟩ [
                        .node ⟨(0,4,6),by decide⟩ [
                          .closed 11,
                          .closed 12],
                        .closed 13],
                      .node ⟨(0,3,5),by decide⟩ [
                        .node ⟨(0,4,6),by decide⟩ [
                          .closed 14,
                          .node ⟨(0,3,8),by decide⟩ [
                            .closed 15,
                            .node ⟨(3,6,8),by decide⟩ [
                              .closed 16,
                              .closed 17]]],
                        .closed 18]],
                    .closed 19],
                  .closed 20],
                .node ⟨(2,8,9),by decide⟩ [
                  .node ⟨(1,3,8),by decide⟩ [
                    .node ⟨(0,3,5),by decide⟩ [
                      .node ⟨(0,4,6),by decide⟩ [
                        .closed 21,
                        .node ⟨(0,3,8),by decide⟩ [
                          .closed 22,
                          .node ⟨(3,6,8),by decide⟩ [
                            .closed 23,
                            .closed 24]]],
                      .closed 25],
                    .node ⟨(0,3,5),by decide⟩ [
                      .closed 26,
                      .closed 27]],
                  .node ⟨(1,3,8),by decide⟩ [
                    .node ⟨(7,8,9),by decide⟩ [
                      .closed 28,
                      .closed 29],
                    .closed 30]]]],
            .closed 31],
          .closed 32]],
      .closed 33],
    .node ⟨(0,5,7),by decide⟩ [
      .node ⟨(0,5,8),by decide⟩ [
        .node ⟨(0,5,9),by decide⟩ [
          .node ⟨(1,7,8),by decide⟩ [
            .closed 34,
            .node ⟨(4,7,8),by decide⟩ [
              .node ⟨(2,8,9),by decide⟩ [
                .closed 35,
                .closed 36],
              .node ⟨(2,8,9),by decide⟩ [
                .node ⟨(1,3,8),by decide⟩ [
                  .node ⟨(5,6,7),by decide⟩ [
                    .closed 37,
                    .node ⟨(5,6,8),by decide⟩ [
                      .closed 38,
                      .closed 39]],
                  .closed 40],
                .closed 41]]],
          .node ⟨(0,6,9),by decide⟩ [
            .node ⟨(1,7,8),by decide⟩ [
              .closed 42,
              .node ⟨(4,7,8),by decide⟩ [
                .closed 43,
                .node ⟨(2,8,9),by decide⟩ [
                  .closed 44,
                  .node ⟨(1,3,8),by decide⟩ [
                    .node ⟨(5,6,7),by decide⟩ [
                      .closed 45,
                      .node ⟨(5,6,8),by decide⟩ [
                        .closed 46,
                        .closed 47]],
                    .closed 48]]]],
            .closed 49]],
        .node ⟨(0,6,8),by decide⟩ [
          .node ⟨(0,6,9),by decide⟩ [
            .node ⟨(1,7,8),by decide⟩ [
              .closed 50,
              .node ⟨(4,7,8),by decide⟩ [
                .node ⟨(2,8,9),by decide⟩ [
                  .node ⟨(1,3,8),by decide⟩ [
                    .node ⟨(2,4,8),by decide⟩ [
                      .node ⟨(5,6,7),by decide⟩ [
                        .closed 51,
                        .closed 52],
                      .closed 53],
                    .closed 54],
                  .closed 55],
                .node ⟨(2,8,9),by decide⟩ [
                  .node ⟨(1,3,8),by decide⟩ [
                    .node ⟨(5,6,7),by decide⟩ [
                      .closed 56,
                      .node ⟨(0,3,5),by decide⟩ [
                        .closed 57,
                        .closed 58]],
                    .closed 59],
                  .node ⟨(1,3,8),by decide⟩ [
                    .node ⟨(5,6,7),by decide⟩ [
                      .closed 60,
                      .closed 61],
                    .closed 62]]]],
            .closed 63],
          .closed 64]],
      .closed 65]]

def treeRTU : Cover.Tree Pentagon.Split :=
  .node ⟨(2,5,6),by decide⟩ [
    .node ⟨(0,5,7),by decide⟩ [
      .node ⟨(0,5,8),by decide⟩ [
        .closed 66,
        .node ⟨(0,6,8),by decide⟩ [
          .node ⟨(0,6,9),by decide⟩ [
            .node ⟨(1,7,9),by decide⟩ [
              .node ⟨(2,4,9),by decide⟩ [
                .closed 67,
                .node ⟨(0,3,5),by decide⟩ [
                  .node ⟨(0,4,6),by decide⟩ [
                    .closed 68,
                    .node ⟨(0,4,9),by decide⟩ [
                      .node ⟨(3,6,9),by decide⟩ [
                        .closed 69,
                        .closed 70],
                      .closed 71]],
                  .closed 72]],
              .node ⟨(4,7,9),by decide⟩ [
                .node ⟨(1,8,9),by decide⟩ [
                  .node ⟨(1,3,9),by decide⟩ [
                    .node ⟨(2,4,9),by decide⟩ [
                      .closed 73,
                      .node ⟨(0,3,5),by decide⟩ [
                        .node ⟨(0,4,6),by decide⟩ [
                          .closed 74,
                          .node ⟨(0,4,9),by decide⟩ [
                            .node ⟨(3,6,9),by decide⟩ [
                              .node ⟨(4,5,9),by decide⟩ [
                                .closed 75,
                                .closed 76],
                              .closed 77],
                            .closed 78]],
                        .closed 79]],
                    .closed 80],
                  .closed 81],
                .node ⟨(1,8,9),by decide⟩ [
                  .node ⟨(1,3,9),by decide⟩ [
                    .node ⟨(0,3,5),by decide⟩ [
                      .node ⟨(0,4,6),by decide⟩ [
                        .closed 82,
                        .closed 83],
                      .closed 84],
                    .closed 85],
                  .closed 86]]],
            .closed 87],
          .closed 88]],
      .closed 89],
    .node ⟨(0,5,7),by decide⟩ [
      .node ⟨(0,5,8),by decide⟩ [
        .closed 90,
        .node ⟨(0,6,8),by decide⟩ [
          .node ⟨(0,6,9),by decide⟩ [
            .node ⟨(1,7,9),by decide⟩ [
              .closed 91,
              .node ⟨(4,7,9),by decide⟩ [
                .node ⟨(1,8,9),by decide⟩ [
                  .node ⟨(1,3,9),by decide⟩ [
                    .node ⟨(2,4,9),by decide⟩ [
                      .closed 92,
                      .node ⟨(5,6,7),by decide⟩ [
                        .closed 93,
                        .node ⟨(0,3,5),by decide⟩ [
                          .closed 94,
                          .closed 95]]],
                    .closed 96],
                  .closed 97],
                .node ⟨(1,8,9),by decide⟩ [
                  .node ⟨(1,3,9),by decide⟩ [
                    .node ⟨(5,6,7),by decide⟩ [
                      .closed 98,
                      .node ⟨(0,3,5),by decide⟩ [
                        .closed 99,
                        .closed 100]],
                    .closed 101],
                  .closed 102]]],
            .node ⟨(1,7,9),by decide⟩ [
              .closed 103,
              .node ⟨(4,7,9),by decide⟩ [
                .closed 104,
                .closed 105]]],
          .closed 106]],
      .closed 107]]

def treeUTL : Cover.Tree Pentagon.Split :=
  .node ⟨(2,5,6),by decide⟩ [
    .node ⟨(0,5,7),by decide⟩ [
      .closed 108,
      .node ⟨(0,6,7),by decide⟩ [
        .node ⟨(0,6,8),by decide⟩ [
          .node ⟨(0,6,9),by decide⟩ [
            .closed 109,
            .node ⟨(2,7,8),by decide⟩ [
              .node ⟨(2,7,9),by decide⟩ [
                .node ⟨(1,3,7),by decide⟩ [
                  .node ⟨(0,3,5),by decide⟩ [
                    .node ⟨(0,4,6),by decide⟩ [
                      .closed 110,
                      .node ⟨(0,3,7),by decide⟩ [
                        .closed 111,
                        .node ⟨(3,6,7),by decide⟩ [
                          .closed 112,
                          .closed 113]]],
                    .closed 114],
                  .closed 115],
                .node ⟨(3,7,9),by decide⟩ [
                  .node ⟨(1,3,7),by decide⟩ [
                    .node ⟨(2,4,7),by decide⟩ [
                      .closed 116,
                      .node ⟨(0,3,5),by decide⟩ [
                        .node ⟨(0,4,6),by decide⟩ [
                          .closed 117,
                          .node ⟨(0,3,7),by decide⟩ [
                            .closed 118,
                            .node ⟨(3,6,7),by decide⟩ [
                              .node ⟨(4,5,7),by decide⟩ [
                                .closed 119,
                                .closed 120],
                              .closed 121]]],
                        .closed 122]],
                    .closed 123],
                  .node ⟨(2,4,7),by decide⟩ [
                    .closed 124,
                    .node ⟨(0,3,5),by decide⟩ [
                      .closed 125,
                      .closed 126]]]],
              .closed 127]],
          .closed 128],
        .closed 129]],
    .node ⟨(0,5,7),by decide⟩ [
      .node ⟨(0,5,8),by decide⟩ [
        .node ⟨(0,5,9),by decide⟩ [
          .closed 130,
          .node ⟨(0,6,9),by decide⟩ [
            .closed 131,
            .closed 132]],
        .node ⟨(0,6,8),by decide⟩ [
          .node ⟨(0,6,9),by decide⟩ [
            .closed 133,
            .node ⟨(2,7,8),by decide⟩ [
              .node ⟨(2,7,9),by decide⟩ [
                .closed 134,
                .node ⟨(3,7,9),by decide⟩ [
                  .closed 135,
                  .closed 136]],
              .closed 137]],
          .closed 138]],
      .node ⟨(0,6,7),by decide⟩ [
        .node ⟨(0,6,8),by decide⟩ [
          .node ⟨(0,6,9),by decide⟩ [
            .closed 139,
            .node ⟨(2,7,8),by decide⟩ [
              .node ⟨(2,7,9),by decide⟩ [
                .closed 140,
                .node ⟨(3,7,9),by decide⟩ [
                  .node ⟨(1,3,7),by decide⟩ [
                    .node ⟨(2,4,7),by decide⟩ [
                      .closed 141,
                      .node ⟨(0,3,5),by decide⟩ [
                        .node ⟨(0,4,6),by decide⟩ [
                          .closed 142,
                          .closed 143],
                        .closed 144]],
                    .closed 145],
                  .node ⟨(2,4,7),by decide⟩ [
                    .closed 146,
                    .node ⟨(0,3,5),by decide⟩ [
                      .closed 147,
                      .node ⟨(0,4,6),by decide⟩ [
                        .closed 148,
                        .closed 149]]]]],
              .closed 150]],
          .closed 151],
        .closed 152]]]

def treeTUL : Cover.Tree Pentagon.Split :=
  .node ⟨(2,5,6),by decide⟩ [
    .node ⟨(0,5,7),by decide⟩ [
      .closed 153,
      .node ⟨(0,6,7),by decide⟩ [
        .node ⟨(0,6,8),by decide⟩ [
          .node ⟨(0,6,9),by decide⟩ [
            .closed 154,
            .node ⟨(1,7,8),by decide⟩ [
              .node ⟨(2,8,9),by decide⟩ [
                .node ⟨(1,3,8),by decide⟩ [
                  .node ⟨(0,3,5),by decide⟩ [
                    .node ⟨(0,4,6),by decide⟩ [
                      .closed 155,
                      .node ⟨(0,4,8),by decide⟩ [
                        .node ⟨(3,6,8),by decide⟩ [
                          .node ⟨(4,5,8),by decide⟩ [
                            .node ⟨(6,7,8),by decide⟩ [
                              .closed 156,
                              .closed 157],
                            .closed 158],
                          .closed 159],
                        .closed 160]],
                    .closed 161],
                  .closed 162],
                .node ⟨(3,8,9),by decide⟩ [
                  .node ⟨(1,3,8),by decide⟩ [
                    .node ⟨(2,4,8),by decide⟩ [
                      .closed 163,
                      .node ⟨(0,3,5),by decide⟩ [
                        .node ⟨(0,4,6),by decide⟩ [
                          .closed 164,
                          .node ⟨(0,4,8),by decide⟩ [
                            .node ⟨(3,6,8),by decide⟩ [
                              .node ⟨(4,5,8),by decide⟩ [
                                .closed 165,
                                .closed 166],
                              .closed 167],
                            .closed 168]],
                        .closed 169]],
                    .node ⟨(2,4,8),by decide⟩ [
                      .closed 170,
                      .node ⟨(0,3,5),by decide⟩ [
                        .closed 171,
                        .closed 172]]],
                  .node ⟨(2,4,8),by decide⟩ [
                    .closed 173,
                    .node ⟨(0,3,5),by decide⟩ [
                      .node ⟨(0,4,6),by decide⟩ [
                        .closed 174,
                        .node ⟨(0,4,8),by decide⟩ [
                          .node ⟨(4,5,8),by decide⟩ [
                            .closed 175,
                            .closed 176],
                          .closed 177]],
                      .closed 178]]]],
              .node ⟨(2,8,9),by decide⟩ [
                .closed 179,
                .node ⟨(3,8,9),by decide⟩ [
                  .closed 180,
                  .node ⟨(2,4,8),by decide⟩ [
                    .closed 181,
                    .node ⟨(7,8,9),by decide⟩ [
                      .closed 182,
                      .closed 183]]]]]],
          .closed 184],
        .closed 185]],
    .node ⟨(0,5,7),by decide⟩ [
      .node ⟨(0,5,8),by decide⟩ [
        .closed 186,
        .node ⟨(0,6,8),by decide⟩ [
          .node ⟨(0,6,9),by decide⟩ [
            .closed 187,
            .node ⟨(1,7,8),by decide⟩ [
              .closed 188,
              .closed 189]],
          .closed 190]],
      .node ⟨(0,6,7),by decide⟩ [
        .node ⟨(0,6,8),by decide⟩ [
          .node ⟨(0,6,9),by decide⟩ [
            .closed 191,
            .node ⟨(1,7,8),by decide⟩ [
              .node ⟨(2,8,9),by decide⟩ [
                .closed 192,
                .node ⟨(3,8,9),by decide⟩ [
                  .node ⟨(1,3,8),by decide⟩ [
                    .node ⟨(2,4,8),by decide⟩ [
                      .closed 193,
                      .node ⟨(0,3,5),by decide⟩ [
                        .closed 194,
                        .closed 195]],
                    .closed 196],
                  .node ⟨(2,4,8),by decide⟩ [
                    .closed 197,
                    .node ⟨(0,3,5),by decide⟩ [
                      .closed 198,
                      .node ⟨(0,4,6),by decide⟩ [
                        .closed 199,
                        .node ⟨(0,4,8),by decide⟩ [
                          .node ⟨(3,5,6),by decide⟩ [
                            .closed 200,
                            .closed 201],
                          .closed 202]]]]]],
              .node ⟨(2,8,9),by decide⟩ [
                .closed 203,
                .node ⟨(3,8,9),by decide⟩ [
                  .closed 204,
                  .node ⟨(2,4,8),by decide⟩ [
                    .closed 205,
                    .closed 206]]]]],
          .node ⟨(1,7,8),by decide⟩ [
            .closed 207,
            .closed 208]],
        .closed 209]]]

def treeTLU : Cover.Tree Pentagon.Split :=
  .closed 210


end Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop
