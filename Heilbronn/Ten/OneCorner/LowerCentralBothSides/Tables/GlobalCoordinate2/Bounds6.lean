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

def coordinateSecond15 : CoordinateCertificate where
  target := ⟨12,false,(227731/500000)⟩
  objectiveWeight := 1000000
  combination := ⟨[.coordinate 0 true,.coordinate 12 false,.coordinate 0 false,.physical 88,.coordinate 1 true,.coordinate 7 true,.physical 87,.coordinate 3 false,.coordinate 6 false,.coordinate 2 true,.coordinate 13 false,.coordinate 7 false,.coordinate 3 true,.coordinate 5 true,.coordinate 12 true,.coordinate 1 false,.coordinate 4 true,.coordinate 9 true,.coordinate 9 false,.coordinate 6 true,.coordinate 8 true,.coordinate 8 false,.coordinate 4 false,.coordinate 2 false,.coordinate 5 false,.physical 89,.physical 77,.physical 81,.physical 84,.physical 7,.physical 40,.physical 64,.physical 67,.physical 43,.physical 27,.physical 71,.physical 11,.physical 13,.physical 115,.physical 116,.physical 33,.physical 34,.coordinate 10 false,.physical 102,.physical 103,.physical 104,.physical 97,.physical 107],
   [(11056937,[0,0,1]),
    (5651812,[0,2,3]),
    (918,[4,5,6]),
    (2099765,[3,4,7]),
    (14,[4,6,8]),
    (3618902,[5,9,10]),
    (14,[2,6,9]),
    (3618902,[9,10,11]),
    (14,[3,6,9]),
    (116,[6,12,13]),
    (4432712,[3,12,14]),
    (1777072,[2,3,12]),
    (6865622,[10,12,15]),
    (2099765,[6,12,15]),
    (14,[6,11,12]),
    (1006870,[3,10,12]),
    (918,[6,11,16]),
    (1317,[6,13,17]),
    (1317,[6,13,18]),
    (822,[6,19,20]),
    (822,[6,19,21]),
    (405,[5,6,20]),
    (405,[5,6,21]),
    (7504891,[7,14,15]),
    (361544,[2,2,6]),
    (4856720,[2,3,7]),
    (1034,[2,6,22]),
    (7502152,[1,2,6]),
    (2325477,[1,2,3]),
    (3596,[2,3,6]),
    (2840728,[10,15,23]),
    (2099765,[7,7,15]),
    (2371643,[3,10,15]),
    (960363,[6,10,23]),
    (3072179,[1,3,7]),
    (918,[6,8,24]),
    (14,[3,6,8]),
    (24,[1,6,25]),
    (1064323,[6,26]),
    (321436,[3,27]),
    (4841752,[10,28]),
    (750796,[10,29]),
    (1302717,[3,30]),
    (24,[6,31]),
    (3552047,[0,32]),
    (13658910,[16,32]),
    (13658910,[22,32]),
    (5179414,[3,32]),
    (1034,[6,33]),
    (14,[6,34]),
    (1034,[6,35]),
    (116,[6,36]),
    (918,[6,37]),
    (2013963,[10,38]),
    (16,[6,39]),
    (1129569,[10,40]),
    (738429,[20,41]),
    (6009759,[2,41]),
    (738429,[21,41]),
    (1864,[41,42]),
    (90,[6,43]),
    (1822,[6,44]),
    (3515,[6,45]),
    (7406589,[10,46]),
    (27,[6,47])]⟩

theorem coordinateSecond15_checked : coordinateSecond15.check polynomialsGlobalCoordinate2 boxGlobalCoordinate2 = true := by decide +kernel

theorem coordinateSecond15_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathGlobalCoordinate2) : coordinateSecond15.target.Holds x :=
  CoordinateCertificate.sound (boxGlobalCoordinate2_sound S hp) (factorsGlobalCoordinate2_sound S hp) coordinateSecond15_checked

def coordinateSecond16 : CoordinateCertificate where
  target := ⟨13,true,(417837/500000)⟩
  objectiveWeight := 1000000
  combination := ⟨[.coordinate 1 true,.physical 87,.coordinate 0 true,.coordinate 13 false,.physical 88,.coordinate 13 true,.coordinate 0 false,.coordinate 12 false,.coordinate 12 true,.coordinate 1 false,.coordinate 3 false,.physical 82,.physical 81,.physical 84,.physical 67,.physical 96],
   [(292119,[0,1]),
    (25169709,[2,2,3]),
    (810199,[0,2,4]),
    (8426652,[1,2,5]),
    (4351446,[2,4,5]),
    (11594998,[1,2,6]),
    (6405307,[2,4,6]),
    (3377083,[2,4,7]),
    (9865289,[0,4,5]),
    (17392288,[6,8,8]),
    (15301039,[1,5,8]),
    (15301039,[4,5,8]),
    (22166755,[1,6,8]),
    (16154597,[4,6,8]),
    (8096121,[5,9,9]),
    (5478590,[5,10,10]),
    (1754844,[1,1,5]),
    (6592237,[1,6,10]),
    (6877768,[1,3,6]),
    (20818263,[3,4,6]),
    (3709422,[1,4,6]),
    (2899223,[4,4,6]),
    (2290468,[2,11]),
    (553453,[1,12]),
    (2091249,[8,13]),
    (4613798,[6,13]),
    (247739,[9,13]),
    (273479,[10,13]),
    (15301039,[3,13]),
    (11594998,[2,14]),
    (27931664,[8,14]),
    (12630625,[7,14]),
    (6592237,[1,14]),
    (3709422,[4,14]),
    (99772,[1,15])]⟩

theorem coordinateSecond16_checked : coordinateSecond16.check polynomialsGlobalCoordinate2 boxGlobalCoordinate2 = true := by decide +kernel

theorem coordinateSecond16_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathGlobalCoordinate2) : coordinateSecond16.target.Holds x :=
  CoordinateCertificate.sound (boxGlobalCoordinate2_sound S hp) (factorsGlobalCoordinate2_sound S hp) coordinateSecond16_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
