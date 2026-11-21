module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate2.Refinement

/-! Exact signed and affine deductions for root-feedback. -/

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

def coordinateSecond0 : CoordinateCertificate where
  target := ⟨0,true,(528203/1000000)⟩
  objectiveWeight := 1000000
  combination := ⟨[.coordinate 0 true,.coordinate 0 false,.physical 88,.physical 87,.coordinate 1 true,.coordinate 12 false,.coordinate 2 true,.coordinate 4 true,.coordinate 7 true,.coordinate 11 true,.coordinate 3 true,.coordinate 5 true,.coordinate 10 false,.coordinate 6 true,.coordinate 4 false,.physical 89,.coordinate 10 true,.coordinate 13 false,.coordinate 2 false,.coordinate 12 true,.coordinate 7 false,.coordinate 3 false,.coordinate 6 false,.coordinate 11 false,.physical 82,.coordinate 1 false,.coordinate 8 false,.physical 40,.physical 15,.physical 23,.physical 78,.coordinate 8 true,.physical 85,.physical 60,.physical 30,.physical 68,.physical 14,.physical 28,.physical 66,.physical 37,.physical 11,.physical 73,.physical 13,.physical 6,.physical 98,.physical 95,.physical 96],
   [(2549182,[0,1,2]),
    (204216,[0,2,3]),
    (794284,[1,2,4]),
    (8681,[2,4,5]),
    (195934,[2,6,7]),
    (186546,[2,6,8]),
    (361626,[2,6,9]),
    (396685,[2,10,11]),
    (694941,[2,10,12]),
    (419722,[2,2,10]),
    (208606,[2,11,13]),
    (208606,[2,8,14]),
    (186546,[2,8,15]),
    (352641,[2,16,17]),
    (361626,[2,9,18]),
    (195934,[2,18,19]),
    (52891,[2,19,20]),
    (409357,[1,2,14]),
    (74951,[2,20,21]),
    (694941,[2,12,21]),
    (419722,[2,2,21]),
    (52891,[2,17,22]),
    (186546,[2,2,20]),
    (352641,[2,5,23]),
    (8681,[2,2,5]),
    (231687,[2,3,15]),
    (1768276,[1,24]),
    (393608,[24,25]),
    (2541737,[24,26]),
    (435874,[2,27]),
    (352641,[2,28]),
    (127354,[2,29]),
    (2541737,[30,31]),
    (387297,[1,30]),
    (2541737,[31,32]),
    (387297,[1,32]),
    (2541917,[31,33]),
    (387297,[25,33]),
    (180,[26,33]),
    (52891,[2,34]),
    (74951,[2,35]),
    (165017,[2,36]),
    (165017,[2,37]),
    (165017,[2,38]),
    (195934,[2,39]),
    (396685,[2,40]),
    (22060,[2,41]),
    (186546,[2,42]),
    (263352,[2,43]),
    (344712,[2,44]),
    (413024,[2,45]),
    (92996,[2,46])]⟩

theorem coordinateSecond0_checked : coordinateSecond0.check polynomialsGlobalCoordinate2 boxGlobalCoordinate2 = true := by decide +kernel

theorem coordinateSecond0_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathGlobalCoordinate2) : coordinateSecond0.target.Holds x :=
  CoordinateCertificate.sound (boxGlobalCoordinate2_sound S hp) (factorsGlobalCoordinate2_sound S hp) coordinateSecond0_checked

def coordinateSecond1 : CoordinateCertificate where
  target := ⟨1,true,(104617/250000)⟩
  objectiveWeight := 1000000
  combination := ⟨[.coordinate 0 true,.coordinate 10 false,.coordinate 13 false,.coordinate 1 true,.physical 88,.coordinate 12 true,.coordinate 0 false,.coordinate 3 false,.physical 87,.coordinate 3 true,.coordinate 11 true,.coordinate 10 true,.coordinate 13 true,.coordinate 12 false,.coordinate 11 false,.physical 76,.physical 82,.physical 84,.physical 40,.physical 58,.physical 55,.physical 67,.physical 32,.physical 0,.physical 34,.coordinate 1 false,.physical 108,.physical 111],
   [(35753,[0,1,2]),
    (330139,[2,3,3]),
    (602659,[3,3,4]),
    (3226274,[3,5,6]),
    (351619,[3,7,8]),
    (187915,[1,2,3]),
    (1633029,[2,9,9]),
    (240075,[8,9,10]),
    (518694,[5,8,9]),
    (2273969,[6,8,9]),
    (52160,[2,4,11]),
    (114232,[8,10,12]),
    (99487,[8,10,13]),
    (140588,[5,8,14]),
    (518694,[5,8,8]),
    (518694,[4,5,8]),
    (324861,[6,8,12]),
    (1538986,[8,8,12]),
    (1957802,[6,8,8]),
    (240075,[1,2,7]),
    (351619,[4,8,8]),
    (954278,[4,4,8]),
    (114232,[2,15]),
    (890080,[7,16]),
    (4763983,[4,16]),
    (537019,[3,17]),
    (574393,[6,17]),
    (149092,[7,17]),
    (333668,[8,18]),
    (899254,[2,19]),
    (240075,[8,20]),
    (574393,[0,21]),
    (2170561,[3,21]),
    (667786,[9,21]),
    (652371,[5,21]),
    (652371,[13,21]),
    (4189590,[22]),
    (875179,[2,23]),
    (5718262,[6,24]),
    (213686,[24,25]),
    (111664,[2,26]),
    (27209,[2,27])]⟩

theorem coordinateSecond1_checked : coordinateSecond1.check polynomialsGlobalCoordinate2 boxGlobalCoordinate2 = true := by decide +kernel

theorem coordinateSecond1_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathGlobalCoordinate2) : coordinateSecond1.target.Holds x :=
  CoordinateCertificate.sound (boxGlobalCoordinate2_sound S hp) (factorsGlobalCoordinate2_sound S hp) coordinateSecond1_checked

def coordinateSecond2 : CoordinateCertificate where
  target := ⟨3,true,(46647/125000)⟩
  objectiveWeight := 1000000
  combination := ⟨[.coordinate 0 true,.coordinate 0 false,.coordinate 13 false,.coordinate 1 true,.physical 88,.coordinate 4 true,.coordinate 11 true,.coordinate 10 false,.physical 87,.physical 89,.coordinate 3 true,.coordinate 2 true,.coordinate 4 false,.coordinate 8 true,.coordinate 8 false,.coordinate 2 false,.coordinate 7 true,.coordinate 1 false,.coordinate 3 false,.coordinate 13 true,.coordinate 7 false,.coordinate 11 false,.physical 31,.physical 82,.coordinate 12 false,.physical 84,.coordinate 9 true,.coordinate 9 false,.physical 9,.physical 58,.physical 48,.physical 67,.physical 32,.physical 2,.physical 109,.physical 106,.physical 112],
   [(1889980,[0,0,1]),
    (788228,[0,0,2]),
    (421146,[0,3,4]),
    (969669,[0,4,5]),
    (76521,[0,2,6]),
    (87011,[0,2,7]),
    (207188,[0,2,8]),
    (985649,[0,4,9]),
    (788228,[2,3,3]),
    (442465,[3,4,10]),
    (904331,[3,4,4]),
    (985649,[4,11,11]),
    (681852,[4,11,12]),
    (985649,[4,9,11]),
    (266720,[4,10,13]),
    (266720,[4,10,14]),
    (442465,[4,4,10]),
    (287817,[4,5,15]),
    (336901,[2,16,17]),
    (1007270,[2,4,13]),
    (45482,[2,6,18]),
    (788228,[4,4,19]),
    (336901,[2,17,20]),
    (969669,[4,9,12]),
    (1007270,[2,4,14]),
    (76521,[2,4,21]),
    (45482,[2,8,9]),
    (904331,[4,4,4]),
    (212860,[2,22]),
    (1889980,[0,23]),
    (442465,[10,23]),
    (405410,[23,24]),
    (483185,[4,23]),
    (405410,[3,25]),
    (511665,[25,26]),
    (2244488,[1,25]),
    (511665,[25,27]),
    (756582,[2,25]),
    (45482,[2,28]),
    (1740575,[2,29]),
    (46104,[2,30]),
    (2244488,[0,31]),
    (1645835,[13,31]),
    (756582,[19,31]),
    (1645835,[14,31]),
    (5448363,[32]),
    (206671,[2,33]),
    (45067,[2,34]),
    (1506,[2,35]),
    (739572,[2,36])]⟩

theorem coordinateSecond2_checked : coordinateSecond2.check polynomialsGlobalCoordinate2 boxGlobalCoordinate2 = true := by decide +kernel

theorem coordinateSecond2_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathGlobalCoordinate2) : coordinateSecond2.target.Holds x :=
  CoordinateCertificate.sound (boxGlobalCoordinate2_sound S hp) (factorsGlobalCoordinate2_sound S hp) coordinateSecond2_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
