module

public import Heilbronn.Ten.OneCorner.Pentagon.CaseTypes

/-! The exhaustive binary sign tree. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.CentralPairSidePairTop

open Cover SignTrace

open Pentagon (Split)

def pathAt : ℕ → List SFact
  | 0 => [((4, 7, 8), false), ((2, 5, 6), false), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), false), ((1, 7, 8), false)]
  | 1 => [((4, 7, 8), false), ((2, 5, 6), false), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), false), ((1, 7, 8), true)]
  | 2 => [((4, 7, 8), false), ((2, 5, 6), false), ((0, 5, 7), true)]
  | 3 => [((4, 7, 8), false), ((2, 5, 6), false), ((0, 5, 7), false), ((0, 5, 8), true)]
  | 4 => [((4, 7, 8), false), ((2, 5, 6), false), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), false), ((1, 7, 8), true)]
  | 5 => [((4, 7, 8), false), ((2, 5, 6), false), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), true), ((1, 7, 8), true)]
  | 6 => [((4, 7, 8), false), ((2, 5, 6), false), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), false), ((1, 7, 8), false), ((0, 3, 5), false)]
  | 7 => [((4, 7, 8), false), ((2, 5, 6), false), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), false), ((1, 7, 8), false), ((0, 3, 5), true)]
  | 8 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), true)]
  | 9 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), true)]
  | 10 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), false), ((1, 7, 8), true)]
  | 11 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), false), ((1, 7, 8), false), ((5, 6, 7), false), ((5, 6, 8), true)]
  | 12 => [((4, 7, 8), false), ((2, 5, 6), false), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), true), ((1, 7, 8), false), ((5, 6, 9), false)]
  | 13 => [((4, 7, 8), false), ((2, 5, 6), false), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), true), ((1, 7, 8), false), ((5, 6, 9), true), ((0, 3, 5), false)]
  | 14 => [((4, 7, 8), false), ((2, 5, 6), false), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), true), ((1, 7, 8), false), ((5, 6, 9), true), ((0, 3, 5), true)]
  | 15 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), false), ((1, 7, 8), false), ((5, 6, 7), false), ((5, 6, 8), false), ((0, 4, 5), true)]
  | 16 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), false), ((1, 7, 8), false), ((5, 6, 7), false), ((5, 6, 8), false), ((0, 4, 5), false), ((0, 4, 6), true)]
  | 17 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), false), ((1, 7, 8), false), ((5, 6, 7), false), ((5, 6, 8), false), ((0, 4, 5), false), ((0, 4, 6), false), ((1, 3, 5), true)]
  | 18 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), false), ((1, 7, 8), false), ((5, 6, 7), false), ((5, 6, 8), false), ((0, 4, 5), false), ((0, 4, 6), false), ((1, 3, 5), false), ((1, 3, 6), false)]
  | 19 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), false), ((1, 7, 8), false), ((5, 6, 7), false), ((5, 6, 8), false), ((0, 4, 5), false), ((0, 4, 6), false), ((1, 3, 5), false), ((1, 3, 6), true)]
  | 20 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), false), ((1, 7, 8), false), ((5, 6, 7), true), ((5, 6, 8), false)]
  | 21 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), false), ((1, 7, 8), false), ((5, 6, 7), true), ((5, 6, 8), true), ((5, 6, 9), false), ((0, 4, 5), false), ((0, 4, 6), false), ((1, 3, 5), false), ((1, 3, 6), false), ((1, 5, 6), false), ((1, 5, 7), false), ((1, 6, 7), false)]
  | 22 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), false), ((1, 7, 8), false), ((5, 6, 7), true), ((5, 6, 8), true), ((5, 6, 9), false), ((0, 4, 5), false), ((0, 4, 6), false), ((1, 3, 5), false), ((1, 3, 6), false), ((1, 5, 6), false), ((1, 5, 7), false), ((1, 6, 7), true)]
  | 23 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), false), ((1, 7, 8), false), ((5, 6, 7), true), ((5, 6, 8), true), ((5, 6, 9), false), ((0, 4, 5), false), ((0, 4, 6), false), ((1, 3, 5), false), ((1, 3, 6), false), ((1, 5, 6), false), ((1, 5, 7), true)]
  | 24 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), false), ((1, 7, 8), false), ((5, 6, 7), true), ((5, 6, 8), true), ((5, 6, 9), false), ((0, 4, 5), false), ((0, 4, 6), false), ((1, 3, 5), false), ((1, 3, 6), false), ((1, 5, 6), true)]
  | 25 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), false), ((1, 7, 8), false), ((5, 6, 7), true), ((5, 6, 8), true), ((5, 6, 9), false), ((0, 4, 5), false), ((0, 4, 6), false), ((1, 3, 5), false), ((1, 3, 6), true)]
  | 26 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), false), ((1, 7, 8), false), ((5, 6, 7), true), ((5, 6, 8), true), ((5, 6, 9), false), ((0, 4, 5), false), ((0, 4, 6), false), ((1, 3, 5), true)]
  | 27 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), false), ((1, 7, 8), false), ((5, 6, 7), true), ((5, 6, 8), true), ((5, 6, 9), false), ((0, 4, 5), false), ((0, 4, 6), true)]
  | 28 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), false), ((1, 7, 8), false), ((5, 6, 7), true), ((5, 6, 8), true), ((5, 6, 9), false), ((0, 4, 5), true)]
  | 29 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), false), ((1, 7, 8), false), ((5, 6, 7), true), ((5, 6, 8), true), ((5, 6, 9), true), ((0, 4, 5), false), ((0, 4, 6), false), ((1, 3, 5), false)]
  | 30 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), false), ((1, 7, 8), false), ((5, 6, 7), true), ((5, 6, 8), true), ((5, 6, 9), true), ((0, 4, 5), false), ((0, 4, 6), false), ((1, 3, 5), true)]
  | 31 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), false), ((1, 7, 8), false), ((5, 6, 7), true), ((5, 6, 8), true), ((5, 6, 9), true), ((0, 4, 5), false), ((0, 4, 6), true)]
  | 32 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), false), ((1, 7, 8), false), ((5, 6, 7), true), ((5, 6, 8), true), ((5, 6, 9), true), ((0, 4, 5), true)]
  | 33 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), false), ((1, 7, 8), false), ((5, 6, 7), false), ((5, 6, 8), false), ((0, 3, 5), false)]
  | 34 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), false), ((1, 7, 8), false), ((5, 6, 7), false), ((5, 6, 8), false), ((0, 3, 5), true), ((0, 4, 6), false), ((1, 3, 5), false), ((1, 3, 6), false), ((1, 5, 6), false)]
  | 35 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), false), ((1, 7, 8), false), ((5, 6, 7), false), ((5, 6, 8), false), ((0, 3, 5), true), ((0, 4, 6), false), ((1, 3, 5), false), ((1, 3, 6), false), ((1, 5, 6), true), ((1, 5, 7), false)]
  | 36 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), false), ((1, 7, 8), false), ((5, 6, 7), false), ((5, 6, 8), false), ((0, 3, 5), true), ((0, 4, 6), false), ((1, 3, 5), false), ((1, 3, 6), false), ((1, 5, 6), true), ((1, 5, 7), true), ((1, 5, 8), false)]
  | 37 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), false), ((1, 7, 8), false), ((5, 6, 7), false), ((5, 6, 8), false), ((0, 3, 5), true), ((0, 4, 6), false), ((1, 3, 5), false), ((1, 3, 6), false), ((1, 5, 6), true), ((1, 5, 7), true), ((1, 5, 8), true), ((1, 6, 7), false)]
  | 38 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), false), ((1, 7, 8), false), ((5, 6, 7), false), ((5, 6, 8), false), ((0, 3, 5), true), ((0, 4, 6), false), ((1, 3, 5), false), ((1, 3, 6), false), ((1, 5, 6), true), ((1, 5, 7), true), ((1, 5, 8), true), ((1, 6, 7), true)]
  | 39 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), false), ((1, 7, 8), false), ((5, 6, 7), false), ((5, 6, 8), false), ((0, 3, 5), true), ((0, 4, 6), false), ((1, 3, 5), false), ((1, 3, 6), true)]
  | 40 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), false), ((1, 7, 8), false), ((5, 6, 7), false), ((5, 6, 8), false), ((0, 3, 5), true), ((0, 4, 6), false), ((1, 3, 5), true)]
  | 41 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), false), ((1, 7, 8), false), ((5, 6, 7), false), ((5, 6, 8), false), ((0, 3, 5), true), ((0, 4, 6), true)]
  | 42 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), false), ((1, 7, 8), false), ((5, 6, 7), false), ((5, 6, 8), true)]
  | 43 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), false), ((1, 7, 8), false), ((5, 6, 7), true), ((5, 6, 8), false)]
  | 44 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), false), ((1, 7, 8), false), ((5, 6, 7), true), ((5, 6, 8), true), ((0, 3, 5), false)]
  | 45 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), false), ((1, 7, 8), false), ((5, 6, 7), true), ((5, 6, 8), true), ((0, 3, 5), true), ((0, 4, 6), false), ((1, 3, 5), false), ((1, 3, 6), false), ((1, 5, 6), false), ((1, 5, 7), false), ((1, 6, 7), false)]
  | 46 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), false), ((1, 7, 8), false), ((5, 6, 7), true), ((5, 6, 8), true), ((0, 3, 5), true), ((0, 4, 6), false), ((1, 3, 5), false), ((1, 3, 6), false), ((1, 5, 6), false), ((1, 5, 7), false), ((1, 6, 7), true), ((1, 6, 8), false)]
  | 47 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), false), ((1, 7, 8), false), ((5, 6, 7), true), ((5, 6, 8), true), ((0, 3, 5), true), ((0, 4, 6), false), ((1, 3, 5), false), ((1, 3, 6), false), ((1, 5, 6), false), ((1, 5, 7), false), ((1, 6, 7), true), ((1, 6, 8), true), ((2, 4, 5), false), ((2, 4, 6), false), ((2, 5, 9), false)]
  | 48 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), false), ((1, 7, 8), false), ((5, 6, 7), true), ((5, 6, 8), true), ((0, 3, 5), true), ((0, 4, 6), false), ((1, 3, 5), false), ((1, 3, 6), false), ((1, 5, 6), false), ((1, 5, 7), false), ((1, 6, 7), true), ((1, 6, 8), true), ((2, 4, 5), false), ((2, 4, 6), false), ((2, 5, 9), true), ((3, 5, 6), false)]
  | 49 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), false), ((1, 7, 8), false), ((5, 6, 7), true), ((5, 6, 8), true), ((0, 3, 5), true), ((0, 4, 6), false), ((1, 3, 5), false), ((1, 3, 6), false), ((1, 5, 6), false), ((1, 5, 7), false), ((1, 6, 7), true), ((1, 6, 8), true), ((2, 4, 5), false), ((2, 4, 6), false), ((2, 5, 9), true), ((3, 5, 6), true)]
  | 50 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), false), ((1, 7, 8), false), ((5, 6, 7), true), ((5, 6, 8), true), ((0, 3, 5), true), ((0, 4, 6), false), ((1, 3, 5), false), ((1, 3, 6), false), ((1, 5, 6), false), ((1, 5, 7), false), ((1, 6, 7), true), ((1, 6, 8), true), ((2, 4, 5), false), ((2, 4, 6), true)]
  | 51 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), false), ((1, 7, 8), false), ((5, 6, 7), true), ((5, 6, 8), true), ((0, 3, 5), true), ((0, 4, 6), false), ((1, 3, 5), false), ((1, 3, 6), false), ((1, 5, 6), false), ((1, 5, 7), false), ((1, 6, 7), true), ((1, 6, 8), true), ((2, 4, 5), true)]
  | 52 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), false), ((1, 7, 8), false), ((5, 6, 7), true), ((5, 6, 8), true), ((0, 3, 5), true), ((0, 4, 6), false), ((1, 3, 5), false), ((1, 3, 6), false), ((1, 5, 6), false), ((1, 5, 7), true)]
  | 53 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), false), ((1, 7, 8), false), ((5, 6, 7), true), ((5, 6, 8), true), ((0, 3, 5), true), ((0, 4, 6), false), ((1, 3, 5), false), ((1, 3, 6), false), ((1, 5, 6), true)]
  | 54 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), false), ((1, 7, 8), false), ((5, 6, 7), true), ((5, 6, 8), true), ((0, 3, 5), true), ((0, 4, 6), false), ((1, 3, 5), false), ((1, 3, 6), true)]
  | 55 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), false), ((1, 7, 8), false), ((5, 6, 7), true), ((5, 6, 8), true), ((0, 3, 5), true), ((0, 4, 6), false), ((1, 3, 5), true)]
  | 56 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), false), ((1, 7, 8), false), ((5, 6, 7), true), ((5, 6, 8), true), ((0, 3, 5), true), ((0, 4, 6), true)]
  | 57 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), false), ((1, 7, 8), true)]
  | 58 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), true), ((1, 7, 8), false), ((5, 6, 7), false), ((5, 6, 8), false), ((5, 6, 9), false)]
  | 59 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), true), ((1, 7, 8), false), ((5, 6, 7), false), ((5, 6, 8), false), ((5, 6, 9), true)]
  | 60 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), true), ((1, 7, 8), false), ((5, 6, 7), false), ((5, 6, 8), true)]
  | 61 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), true), ((1, 7, 8), false), ((5, 6, 7), true), ((5, 6, 8), false)]
  | 62 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), true), ((1, 7, 8), false), ((5, 6, 7), true), ((5, 6, 8), true), ((5, 6, 9), false), ((0, 3, 5), false)]
  | 63 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), true), ((1, 7, 8), false), ((5, 6, 7), true), ((5, 6, 8), true), ((5, 6, 9), false), ((0, 3, 5), true)]
  | 64 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), true), ((1, 7, 8), false), ((5, 6, 7), true), ((5, 6, 8), true), ((5, 6, 9), true)]
  | 65 => [((4, 7, 8), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), true), ((1, 7, 8), true)]
  | 66 => [((4, 7, 8), true), ((7, 8, 9), false), ((2, 5, 6), false)]
  | 67 => [((4, 7, 8), true), ((7, 8, 9), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), false)]
  | 68 => [((4, 7, 8), true), ((7, 8, 9), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), false), ((5, 6, 7), false), ((5, 6, 8), false), ((0, 3, 5), false)]
  | 69 => [((4, 7, 8), true), ((7, 8, 9), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), false), ((5, 6, 7), false), ((5, 6, 8), false), ((0, 3, 5), true)]
  | 70 => [((4, 7, 8), true), ((7, 8, 9), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), false), ((5, 6, 7), false), ((5, 6, 8), true)]
  | 71 => [((4, 7, 8), true), ((7, 8, 9), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), false), ((5, 6, 7), true), ((5, 6, 8), false)]
  | 72 => [((4, 7, 8), true), ((7, 8, 9), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), false), ((5, 6, 7), true), ((5, 6, 8), true)]
  | 73 => [((4, 7, 8), true), ((7, 8, 9), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), false), ((0, 5, 9), true), ((0, 6, 9), true)]
  | 74 => [((4, 7, 8), true), ((7, 8, 9), false), ((2, 5, 6), true), ((0, 5, 7), false), ((0, 5, 8), true)]
  | 75 => [((4, 7, 8), true), ((7, 8, 9), false), ((2, 5, 6), true), ((0, 5, 7), true)]
  | 76 => [((4, 7, 8), true), ((7, 8, 9), true)]
  | _ => []

def rootTree : Cover.Tree Split :=
  .node ⟨(4, 7, 8), by decide⟩ [
    .node ⟨(2, 5, 6), by decide⟩ [
      .node ⟨(0, 5, 7), by decide⟩ [
        .node ⟨(0, 5, 8), by decide⟩ [
          .node ⟨(0, 5, 9), by decide⟩ [
            .node ⟨(1, 7, 8), by decide⟩ [
              .closed 0,
              .closed 1
            ],
            .node ⟨(0, 6, 9), by decide⟩ [
              .node ⟨(1, 7, 8), by decide⟩ [
                .node ⟨(0, 3, 5), by decide⟩ [
                  .closed 6,
                  .closed 7
                ],
                .closed 4
              ],
              .node ⟨(1, 7, 8), by decide⟩ [
                .node ⟨(5, 6, 9), by decide⟩ [
                  .closed 12,
                  .node ⟨(0, 3, 5), by decide⟩ [
                    .closed 13,
                    .closed 14
                  ]
                ],
                .closed 5
              ]
            ]
          ],
          .closed 3
        ],
        .closed 2
      ],
      .node ⟨(0, 5, 7), by decide⟩ [
        .node ⟨(0, 5, 8), by decide⟩ [
          .node ⟨(0, 5, 9), by decide⟩ [
            .node ⟨(1, 7, 8), by decide⟩ [
              .node ⟨(5, 6, 7), by decide⟩ [
                .node ⟨(5, 6, 8), by decide⟩ [
                  .node ⟨(0, 4, 5), by decide⟩ [
                    .node ⟨(0, 4, 6), by decide⟩ [
                      .node ⟨(1, 3, 5), by decide⟩ [
                        .node ⟨(1, 3, 6), by decide⟩ [
                          .closed 18,
                          .closed 19
                        ],
                        .closed 17
                      ],
                      .closed 16
                    ],
                    .closed 15
                  ],
                  .closed 11
                ],
                .node ⟨(5, 6, 8), by decide⟩ [
                  .closed 20,
                  .node ⟨(5, 6, 9), by decide⟩ [
                    .node ⟨(0, 4, 5), by decide⟩ [
                      .node ⟨(0, 4, 6), by decide⟩ [
                        .node ⟨(1, 3, 5), by decide⟩ [
                          .node ⟨(1, 3, 6), by decide⟩ [
                            .node ⟨(1, 5, 6), by decide⟩ [
                              .node ⟨(1, 5, 7), by decide⟩ [
                                .node ⟨(1, 6, 7), by decide⟩ [
                                  .closed 21,
                                  .closed 22
                                ],
                                .closed 23
                              ],
                              .closed 24
                            ],
                            .closed 25
                          ],
                          .closed 26
                        ],
                        .closed 27
                      ],
                      .closed 28
                    ],
                    .node ⟨(0, 4, 5), by decide⟩ [
                      .node ⟨(0, 4, 6), by decide⟩ [
                        .node ⟨(1, 3, 5), by decide⟩ [
                          .closed 29,
                          .closed 30
                        ],
                        .closed 31
                      ],
                      .closed 32
                    ]
                  ]
                ]
              ],
              .closed 10
            ],
            .node ⟨(0, 6, 9), by decide⟩ [
              .node ⟨(1, 7, 8), by decide⟩ [
                .node ⟨(5, 6, 7), by decide⟩ [
                  .node ⟨(5, 6, 8), by decide⟩ [
                    .node ⟨(0, 3, 5), by decide⟩ [
                      .closed 33,
                      .node ⟨(0, 4, 6), by decide⟩ [
                        .node ⟨(1, 3, 5), by decide⟩ [
                          .node ⟨(1, 3, 6), by decide⟩ [
                            .node ⟨(1, 5, 6), by decide⟩ [
                              .closed 34,
                              .node ⟨(1, 5, 7), by decide⟩ [
                                .closed 35,
                                .node ⟨(1, 5, 8), by decide⟩ [
                                  .closed 36,
                                  .node ⟨(1, 6, 7), by decide⟩ [
                                    .closed 37,
                                    .closed 38
                                  ]
                                ]
                              ]
                            ],
                            .closed 39
                          ],
                          .closed 40
                        ],
                        .closed 41
                      ]
                    ],
                    .closed 42
                  ],
                  .node ⟨(5, 6, 8), by decide⟩ [
                    .closed 43,
                    .node ⟨(0, 3, 5), by decide⟩ [
                      .closed 44,
                      .node ⟨(0, 4, 6), by decide⟩ [
                        .node ⟨(1, 3, 5), by decide⟩ [
                          .node ⟨(1, 3, 6), by decide⟩ [
                            .node ⟨(1, 5, 6), by decide⟩ [
                              .node ⟨(1, 5, 7), by decide⟩ [
                                .node ⟨(1, 6, 7), by decide⟩ [
                                  .closed 45,
                                  .node ⟨(1, 6, 8), by decide⟩ [
                                    .closed 46,
                                    .node ⟨(2, 4, 5), by decide⟩ [
                                      .node ⟨(2, 4, 6), by decide⟩ [
                                        .node ⟨(2, 5, 9), by decide⟩ [
                                          .closed 47,
                                          .node ⟨(3, 5, 6), by decide⟩ [
                                            .closed 48,
                                            .closed 49
                                          ]
                                        ],
                                        .closed 50
                                      ],
                                      .closed 51
                                    ]
                                  ]
                                ],
                                .closed 52
                              ],
                              .closed 53
                            ],
                            .closed 54
                          ],
                          .closed 55
                        ],
                        .closed 56
                      ]
                    ]
                  ]
                ],
                .closed 57
              ],
              .node ⟨(1, 7, 8), by decide⟩ [
                .node ⟨(5, 6, 7), by decide⟩ [
                  .node ⟨(5, 6, 8), by decide⟩ [
                    .node ⟨(5, 6, 9), by decide⟩ [
                      .closed 58,
                      .closed 59
                    ],
                    .closed 60
                  ],
                  .node ⟨(5, 6, 8), by decide⟩ [
                    .closed 61,
                    .node ⟨(5, 6, 9), by decide⟩ [
                      .node ⟨(0, 3, 5), by decide⟩ [
                        .closed 62,
                        .closed 63
                      ],
                      .closed 64
                    ]
                  ]
                ],
                .closed 65
              ]
            ]
          ],
          .closed 9
        ],
        .closed 8
      ]
    ],
    .node ⟨(7, 8, 9), by decide⟩ [
      .node ⟨(2, 5, 6), by decide⟩ [
        .closed 66,
        .node ⟨(0, 5, 7), by decide⟩ [
          .node ⟨(0, 5, 8), by decide⟩ [
            .node ⟨(0, 5, 9), by decide⟩ [
              .closed 67,
              .node ⟨(0, 6, 9), by decide⟩ [
                .node ⟨(5, 6, 7), by decide⟩ [
                  .node ⟨(5, 6, 8), by decide⟩ [
                    .node ⟨(0, 3, 5), by decide⟩ [
                      .closed 68,
                      .closed 69
                    ],
                    .closed 70
                  ],
                  .node ⟨(5, 6, 8), by decide⟩ [
                    .closed 71,
                    .closed 72
                  ]
                ],
                .closed 73
              ]
            ],
            .closed 74
          ],
          .closed 75
        ]
      ],
      .closed 76
    ]
  ]

def caseSpec : Spec SFact Split where
  atoms := fun _ => []
  branches := fun _ t => [[t.val.fact false],[t.val.fact true]]
  closedOK := fun fs tag => decide (tag < 77) && pathAt tag == fs

set_option maxRecDepth 16384 in
theorem root_checked : checkTree caseSpec [] rootTree = true := by decide +kernel

end Heilbronn.Ten.OneCorner.CentralPairSidePairTop
