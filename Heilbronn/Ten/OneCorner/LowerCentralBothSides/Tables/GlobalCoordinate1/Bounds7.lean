module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1.Refinement

/-! Exact signed and affine deductions for root. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralBothSides

open Cover SignTrace IntervalCertificate
open TwoLowerSideTop (coordinates physicalPoint)
open LowerCentralSidePair (Endpoint areaVars recordAt ScalarEnd)
open LowerCentralThreeCaps (containsBox containsBox_sound)
open CentralPairThreeCaps (CoordinateBound CoordinateCertificate RecordsHold Combination emptyBox emptyBox_sound)
open TwoLowerCentralTwoTop (pluckerConflict pluckerConflict_false)

set_option maxRecDepth 65536
set_option maxHeartbeats 0

variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "x" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint x
local notation "A" => areaVars V

def coordinateFirst18 : CoordinateCertificate where
  target := ⟨12,false,(65087/125000)⟩
  objectiveWeight := 1000000
  combination := ⟨[.coordinate 13 false,.physical 45,.coordinate 0 true,.coordinate 1 true,.physical 111,.coordinate 2 false,.physical 109,.coordinate 3 false,.coordinate 2 true,.physical 110,.coordinate 12 true,.coordinate 13 true,.coordinate 1 false,.coordinate 3 true,.coordinate 5 true,.coordinate 10 true,.coordinate 5 false,.coordinate 7 true,.coordinate 10 false,.coordinate 0 false,.physical 37,.coordinate 6 false,.physical 95,.coordinate 12 false,.coordinate 11 false,.physical 103,.coordinate 7 false,.physical 94,.physical 39,.physical 100,.physical 51,.physical 101,.physical 48,.physical 69,.physical 86,.physical 17,.physical 77,.physical 93,.physical 90,.physical 58,.physical 36,.physical 14,.physical 163,.physical 166,.physical 1,.physical 169,.physical 4,.physical 125,.physical 135,.physical 136,.physical 124,.physical 148,.physical 149,.physical 151,.physical 152,.physical 114,.physical 116,.physical 112,.physical 155,.physical 157],
   [(647043,[0,1]),
    (32724,[2,3,4]),
    (76277,[2,5,6]),
    (2591876,[0,2,7]),
    (6,[8,8,9]),
    (1170076,[6,8,10]),
    (948067,[8,9,10]),
    (1835395,[6,8,11]),
    (422130,[8,9,11]),
    (11,[4,8,12]),
    (2177457,[0,13,14]),
    (1032,[4,13,15]),
    (998448,[0,5,13]),
    (2177457,[0,13,16]),
    (1464,[6,17,18]),
    (436,[4,15,19]),
    (1032,[4,9,15]),
    (2626180,[10,19,19]),
    (892408,[10,12,19]),
    (46221,[5,10,19]),
    (494692,[7,10,19]),
    (172651,[6,11,20]),
    (1387082,[7,19,19]),
    (1286485,[12,12,19]),
    (422130,[0,5,19]),
    (12365,[6,19,21]),
    (407319,[9,19,22]),
    (13040,[4,12,23]),
    (109006,[4,9,12]),
    (12,[1,4,5]),
    (1173,[6,7,24]),
    (115339,[6,7,25]),
    (1464,[6,18,26]),
    (10880,[6,6,26]),
    (1029694,[4,6,23]),
    (6,[1,9,25]),
    (6,[4,4,25]),
    (1197354,[1,1,6]),
    (1413265,[0,27]),
    (636589,[6,28]),
    (808301,[9,28]),
    (1173,[6,29]),
    (591,[4,30]),
    (838984,[2,31]),
    (411683,[8,31]),
    (1385935,[2,32]),
    (421153,[6,32]),
    (369268,[9,32]),
    (91215,[13,33]),
    (386843,[22,33]),
    (3066132,[17,34]),
    (510787,[5,34]),
    (3066132,[26,34]),
    (1345856,[20,34]),
    (1294982,[1,34]),
    (3640,[6,35]),
    (10880,[6,36]),
    (10880,[6,37]),
    (3640,[6,38]),
    (3640,[6,39]),
    (3640,[6,40]),
    (3640,[6,41]),
    (1251952,[0,42]),
    (17847,[6,43]),
    (13592,[9,44]),
    (6,[4,45]),
    (439,[9,45]),
    (1258133,[0,46]),
    (102997,[6,47]),
    (325876,[9,48]),
    (430290,[9,49]),
    (191275,[6,50]),
    (171811,[9,51]),
    (2549,[6,52]),
    (136,[4,53]),
    (584,[4,54]),
    (36,[4,55]),
    (464736,[6,56]),
    (171811,[9,56]),
    (300376,[9,57]),
    (2058599,[6,58]),
    (740009,[9,59])]⟩

theorem coordinateFirst18_checked : coordinateFirst18.check polynomialsGlobalCoordinate1 boxGlobalCoordinate1 = true := by decide +kernel

theorem coordinateFirst18_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathGlobalCoordinate1) : coordinateFirst18.target.Holds x :=
  CoordinateCertificate.sound (boxGlobalCoordinate1_sound S hp) (factorsGlobalCoordinate1_sound S hp) coordinateFirst18_checked

def coordinateFirst19 : CoordinateCertificate where
  target := ⟨13,true,(32071/40000)⟩
  objectiveWeight := 1000000
  combination := ⟨[.coordinate 0 true,.coordinate 13 true,.physical 109,.coordinate 1 true,.coordinate 3 true,.coordinate 12 false,.physical 110,.coordinate 12 true,.coordinate 0 false,.coordinate 7 true,.coordinate 3 false,.coordinate 1 false,.physical 103,.physical 45,.coordinate 7 false,.physical 102,.coordinate 13 false,.physical 101,.physical 105,.physical 48,.physical 86,.coordinate 8 true,.coordinate 8 false,.physical 95,.physical 98,.physical 106,.physical 81,.physical 124],
   [(226820,[0,1,2]),
    (1365835,[2,3,4]),
    (312721,[3,5,6]),
    (625441,[4,6,7]),
    (169089,[4,6,8]),
    (1365835,[2,4,6]),
    (398415,[2,6,9]),
    (9092263,[7,7,8]),
    (8000073,[1,2,7]),
    (8000073,[1,6,7]),
    (595112,[7,8,8]),
    (4881575,[7,8,10]),
    (4320606,[2,7,8]),
    (312721,[7,10,10]),
    (509912,[2,2,7]),
    (1105457,[1,8,11]),
    (3267826,[1,2,10]),
    (304117,[1,6,10]),
    (1928677,[1,6,12]),
    (1928677,[1,6,13]),
    (954224,[1,2,2]),
    (954224,[1,2,6]),
    (582791,[8,10,10]),
    (908545,[2,8,10]),
    (398415,[2,6,14]),
    (822633,[2,2,5]),
    (2286501,[15,16]),
    (1364880,[2,17]),
    (1029621,[4,18]),
    (1092190,[7,18]),
    (8000073,[16,18]),
    (426023,[6,19]),
    (3620031,[20,21]),
    (8000073,[7,20]),
    (3620031,[20,22]),
    (375047,[20,23]),
    (805997,[12,20]),
    (2857170,[2,20]),
    (1763835,[4,24]),
    (1763835,[4,25]),
    (1763835,[4,26]),
    (1617057,[6,27])]⟩

theorem coordinateFirst19_checked : coordinateFirst19.check polynomialsGlobalCoordinate1 boxGlobalCoordinate1 = true := by decide +kernel

theorem coordinateFirst19_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathGlobalCoordinate1) : coordinateFirst19.target.Holds x :=
  CoordinateCertificate.sound (boxGlobalCoordinate1_sound S hp) (factorsGlobalCoordinate1_sound S hp) coordinateFirst19_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
