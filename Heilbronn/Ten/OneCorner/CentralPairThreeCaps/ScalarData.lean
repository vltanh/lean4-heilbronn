module

public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.ScalarData.Rows1
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.ScalarData.Rows2
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.ScalarData.Rows3
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.ScalarData.Rows4
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.ScalarData.Rows5
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.ScalarData.Rows6
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.ScalarData.Rows7
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.ScalarData.Rows8
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.ScalarData.Rows9
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.ScalarData.Rows10
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.ScalarData.Rows11

/-! Dispatch the printed scalar stages by the leaf index. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.CentralPairThreeCaps

open Cover SignTrace
open LowerCentralSidePair (SignStep signConclusions)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def stages : ℕ → ScalarStage
  | 0 => stagermmmmmmmmmmm
  | 1 => stagermmmmmmmmmmp
  | 2 => stagermmmmmmmmmpm
  | 3 => stagermmmmmmmmmpp
  | 4 => stagermmmmmmmmpm
  | 5 => stagermmmmmmmmppm
  | 6 => stagermmmmmmmmppp
  | 7 => stagermmmmmmmp
  | 8 => stagermmmmmmpmmm
  | 9 => stagermmmmmmpmmpmmm
  | 10 => stagermmmmmmpmmpmmpm
  | 11 => stagermmmmmmpmmpmmpp
  | 12 => stagermmmmmmpmmpmpm
  | 13 => stagermmmmmmpmmpmpp
  | 14 => stagermmmmmmpmmpp
  | 15 => stagermmmmmmpmp
  | 16 => stagermmmmmmppmm
  | 17 => stagermmmmmmppmpmm
  | 18 => stagermmmmmmppmpmpm
  | 19 => stagermmmmmmppmpmppm
  | 20 => stagermmmmmmppmpmppp
  | 21 => stagermmmmmmppmppmmm
  | 22 => stagermmmmmmppmppmmp
  | 23 => stagermmmmmmppmppmpm
  | 24 => stagermmmmmmppmppmpp
  | 25 => stagermmmmmmppmpppm
  | 26 => stagermmmmmmppmppppm
  | 27 => stagermmmmmmppmppppp
  | 28 => stagermmmmmmppp
  | 29 => stagermmmmmpmmm
  | 30 => stagermmmmmpmmp
  | 31 => stagermmmmmpmpm
  | 32 => stagermmmmmpmpp
  | 33 => stagermmmmmpp
  | 34 => stagermmmmp
  | 35 => stagermmmp
  | 36 => stagermmpmmm
  | 37 => stagermmpmmp
  | 38 => stagermmpmpm
  | 39 => stagermmpmpp
  | 40 => stagermmppm
  | 41 => stagermmppp
  | 42 => stagermpmmm
  | 43 => stagermpmmp
  | 44 => stagermpmpm
  | 45 => stagermpmppm
  | 46 => stagermpmpppmm
  | 47 => stagermpmpppmp
  | 48 => stagermpmpppp
  | 49 => stagermppm
  | 50 => stagermpppm
  | 51 => stagermpppp
  | 52 => stagerpmmm
  | 53 => stagerpmmp
  | 54 => stagerpmp
  | 55 => stagerppm
  | 56 => stagerpppm
  | 57 => stagerpppp
  | _ => stageroot

end Heilbronn.Ten.OneCorner.CentralPairThreeCaps
