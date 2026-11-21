module

public import Heilbronn.Ten.OneCorner.CentralPairSidePairTop.UpperCaps

/-! The printed monotonicity certificates. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.CentralPairSidePairTop

open Cover SignTrace

def capCDR : AreaCap := ⟨(2, 3, 9), true, 2148523/3187500, [(1, [1, 2]), (-1, [1, 13]), (-1, [2, 12]), (1, [13])], [(12, false), (13, true), (1, false), (2, false)]⟩
def capDFP : AreaCap := ⟨(3, 4, 7), true, 1703963/2453125, [(1, []), (-1, [2, 3]), (1, [2, 8]), (1, [3, 9]), (-1, [8]), (-1, [9])], [(2, true), (3, false), (8, false), (9, false)]⟩
def capDPR : AreaCap := ⟨(3, 7, 9), false, 311605061/667250000, [(1, [2, 8]), (-1, [2, 12]), (-1, [8, 13]), (-1, [9]), (1, [9, 12]), (1, [13])], [(9, false), (12, false), (2, true), (13, true), (8, false)]⟩
def capDYP : AreaCap := ⟨(3, 5, 7), true, 106878083/157000000, [(-1, [2, 4]), (1, [2, 8]), (1, [4, 9]), (1, [5]), (-1, [5, 8]), (-1, [9])], [(4, false), (2, true), (5, true), (8, false), (9, false)]⟩
def capDZP : AreaCap := ⟨(3, 6, 7), true, 106878083/157000000, [(-1, [2, 6]), (1, [2, 8]), (1, [6, 9]), (1, [7]), (-1, [7, 8]), (-1, [9])], [(6, false), (2, true), (7, true), (8, false), (9, false)]⟩
def capHCF : AreaCap := ⟨(1, 2, 4), true, 157/250, [(-1, [0, 1]), (1, [0, 3]), (1, [1])], [(1, true), (0, false), (3, true)]⟩
def capHDF : AreaCap := ⟨(1, 3, 4), true, 153/500, [(1, []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])], [(0, false), (2, false), (3, true)]⟩
def capHPQ : AreaCap := ⟨(1, 7, 8), false, 139928870261/235971000000, [(1, [0, 8]), (-1, [0, 10]), (-1, [8, 11]), (1, [9, 10])], [(8, true), (0, true), (9, true), (10, false), (11, false)]⟩
def capOCD : AreaCap := ⟨(0, 2, 3), true, 140829/250000, [(1, [1, 2])], [(1, true), (2, true)]⟩
def capOCP : AreaCap := ⟨(0, 2, 7), true, 14757843/41750000, [(1, [1, 9])], [(1, true), (9, true)]⟩
def capOCQ : AreaCap := ⟨(0, 2, 8), true, 49035967/125250000, [(1, [1, 11])], [(1, true), (11, true)]⟩
def capOCR : AreaCap := ⟨(0, 2, 9), true, 157/250, [(1, [1, 13])], [(1, true), (13, true)]⟩
def capOCZ : AreaCap := ⟨(0, 2, 6), true, 142399/250000, [(1, [1, 7])], [(1, true), (7, true)]⟩
def capOHF : AreaCap := ⟨(0, 1, 4), false, 157/250, [(1, [0, 3])], [(0, true), (3, true)]⟩

end Heilbronn.Ten.OneCorner.CentralPairSidePairTop
