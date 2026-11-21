module

public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.ScalarData.Rows1
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.ScalarData.Rows2
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.ScalarData.Rows3
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.ScalarData.Rows4
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.ScalarData.Rows5
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.ScalarData.Rows6
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.ScalarData.Rows7
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.ScalarData.Rows8
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.ScalarData.Rows9
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.ScalarData.Rows10

/-! Literal immutable interval deductions from the right-pair proof. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.LowerCentralSidePair

set_option maxRecDepth 32768

def scalarAt : ℕ → Option ScalarLeaf
  | 1 => some scalarrmmpp
  | 3 => some scalarrpmpm
  | 5 => some scalarrmmmpp
  | 7 => some scalarrmpmpm
  | 8 => some scalarrmpmpp
  | 9 => some scalarrpmppp
  | 10 => some scalarrpppmp
  | 14 => some scalarrmmpmpm
  | 15 => some scalarrmmpmpp
  | 19 => some scalarrpmppmm
  | 20 => some scalarrpmppmp
  | 23 => some scalarrmmmmmpp
  | 25 => some scalarrmmmpmpm
  | 26 => some scalarrmmmpmpp
  | 27 => some scalarrpmmmmmm
  | 29 => some scalarrpmmmmpm
  | 31 => some scalarrpmmpppp
  | 36 => some scalarrppmpmpm
  | 37 => some scalarrppmpppm
  | 38 => some scalarrppmpppp
  | 39 => some scalarrmmmmmpmp
  | 40 => some scalarrmmmmpmpm
  | 41 => some scalarrmmmmpmpp
  | 42 => some scalarrpmmpmpmm
  | 50 => some scalarrppmpmppp
  | 52 => some scalarrppmppmpm
  | 53 => some scalarrppmppmpp
  | 54 => some scalarrpppmmpmm
  | 57 => some scalarrpppmmppp
  | 58 => some scalarrmmmmmpmmm
  | 60 => some scalarrpmmppmmmm
  | 61 => some scalarrpmmpppmmm
  | 62 => some scalarrpmmpppmmp
  | 63 => some scalarrpmmpppmpp
  | 66 => some scalarrppmmpmpmm
  | 67 => some scalarrppmmpmppm
  | 70 => some scalarrppmpmppmm
  | 71 => some scalarrppmpmppmp
  | 72 => some scalarrppmppmmpm
  | 73 => some scalarrppmppmmpp
  | 74 => some scalarrpmmpmpmpmm
  | 75 => some scalarrpmmpmpmpmp
  | 76 => some scalarrpmmpmpmppp
  | 77 => some scalarrpmmppmmmpm
  | 79 => some scalarrpmmppmmpmm
  | 81 => some scalarrpmmpppmpmp
  | 82 => some scalarrppmmpmpmpm
  | 83 => some scalarrppmmpmpmpp
  | 84 => some scalarrppmmpmpppp
  | 85 => some scalarrppmmppmpmm
  | 86 => some scalarrppmmppppmp
  | 87 => some scalarrpmmpmpmppmp
  | 88 => some scalarrpmmppmmpmpm
  | 90 => some scalarrpmmppmmpppm
  | 91 => some scalarrpmmpppmpmmm
  | 92 => some scalarrpmmpppmpmmp
  | 93 => some scalarrppmmpmpppmp
  | 94 => some scalarrppmmppmpmpp
  | 95 => some scalarrppmmppppmmm
  | 96 => some scalarrppmmppppmmp
  | 97 => some scalarrpmmpmpmppmmp
  | 98 => some scalarrpmmppmmppppm
  | 99 => some scalarrpmmppmmppppp
  | 101 => some scalarrppmmpmpppmmp
  | 104 => some scalarrppmmppmpmpmpm
  | 106 => some scalarrpmmpmpmppmmmpm
  | 107 => some scalarrpmmpmpmppmmmpp
  | _ => none

end Heilbronn.Ten.OneCorner.LowerCentralSidePair
