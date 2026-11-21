module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmmp

/-! Exact signed and affine deductions for rootpmmpmmpp. -/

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
set_option Elab.async false

variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "x" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint x
local notation "A" => areaVars V

def pathRootpmmpmmpp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) false,Bracket.fact (5,7,9) false,Bracket.fact (1,7,8) true,Bracket.fact (1,6,7) true]

def inputRootpmmpmmpp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(454067/1000000)),((269511/1000000),(171459/200000)),((37733/200000),(19669/25000)),((3022/15625),(580837/1000000)),((317247/1000000),(742899/1000000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootpmmpmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmpp) : inputRootpmmpmmpp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmpmmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmpp) (by decide +kernel) hp))) (boxRootpmmpmmp_sound S (scope_sound (earlier := pathRootpmmpmmp) (later := pathRootpmmpmmpp) (by decide +kernel) hp))
  exact b₀

def traceRootpmmpmmpp : List SignStep := [
   .box (0,5,9) true (2252580449/125000000000),
   .box (1,3,5) false (-16566575503/500000000000),
   .box (1,4,5) false (-134250851597/1000000000000),
   .box (3,5,9) false (-147392302741/1000000000000),
   .box (4,5,8) true (23952306791/500000000000),
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 0 2 true ⟨(1,3,5),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(1,4,7),[],8,Bracket.fact (4,7,8) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (7,9,8) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],0,Bracket.fact (4,5,0) false⟩,
   .extreme 9 1 true ⟨(3,7,8),[],1,Bracket.fact (3,7,1) false⟩,
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(0,2,7),[5],6,Bracket.fact (2,7,6) false⟩ true (653334353661/1000000000000) .box,
   .plucker ⟨1,0,6,7,8⟩ (Bracket.fact (1,6,8) true),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨5,0,4,7,9⟩ (Bracket.fact (5,4,7) true),
   .plucker ⟨5,1,3,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨5,1,6,7,9⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨6,1,2,3,7⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨6,1,2,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨6,1,2,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨6,1,3,4,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨7,1,2,4,6⟩ (Bracket.fact (7,4,6) false),
   .plucker ⟨7,1,2,6,9⟩ (Bracket.fact (7,6,9) true)]

def tableRootpmmpmmpp : List SFact := conclusions (initial ++ pathRootpmmpmmpp) traceRootpmmpmmpp

theorem signsRootpmmpmmpp_checked :
    replaySigns inputRootpmmpmmpp (initial ++ pathRootpmmpmmpp) traceRootpmmpmmpp = some tableRootpmmpmmpp := by decide +kernel

theorem signsRootpmmpmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmpp) : AllHold (SFact.Holds V) tableRootpmmpmmpp :=
  S.stage_signs hp (inputRootpmmpmmpp_sound S hp) signsRootpmmpmmpp_checked

def seedsRootpmmpmmpp : List (Seed × ℚ) := [
   (.cost (0,2,3) true [5],(279/1000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,7) true [5],(279/1000)),
   (.floor (0,2,9) true,(43712853429/125000000000)),
   (.cost (0,3,5) false [],(93/1000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,6) true [],(93/1000)),
   (.cost (1,2,8) true [6,7],(347/500)),
   (.cost (1,2,9) true [7],(279/1000)),
   (.floor (1,3,4) true,(15030046647/125000000000)),
   (.cost (1,3,6) false [7],(279/1000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.cost (1,3,8) false [],(93/1000)),
   (.floor (1,4,8) false,(5780684349/31250000000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,9) true [7],(279/1000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.cost (1,6,8) true [7],(279/1000)),
   (.cost (1,6,9) true [7],(279/1000)),
   (.cost (1,7,8) true [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.floor (2,3,9) true,(296520648887/1000000000000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,5,7) false [],(93/1000)),
   (.cost (2,5,9) false [],(93/1000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,5,8) true [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (5,6,9) true [],(93/1000)),
   (.cost (5,7,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,8) false .box,(10997/12500)),
   (.cap (0,2,8) true .sideBase,(21/50)),
   (.cap (1,2,3) true .box,(219939895383/250000000000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.cap (1,2,8) true .box,(12006155439/15625000000)),
   (.cap (1,2,9) true .box,(655493076669/1000000000000)),
   (.cap (1,3,6) false .box,(691094730489/1000000000000)),
   (.cap (1,5,8) true .box,(44618076571/62500000000)),
   (.cap (1,5,9) true .box,(96703136503/200000000000)),
   (.cap (2,4,8) false .box,(2380174299/3906250000)),
   (.cap (2,7,8) false .box,(142530889797/250000000000))]

def ancestorsRootpmmpmmpp : Array Endpoint := #[
   ]

theorem seedsRootpmmpmmpp_checked :
    (seedsRootpmmpmmpp.all (fun (b,v) => b.check inputRootpmmpmmpp tableRootpmmpmmpp ancestorsRootpmmpmmpp v)) = true := by decide +kernel

def stepsRootpmmpmmpp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (1,2,8) 6)) [41,29,18],⟨126,false,(198197/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 6)) [41,29,7],⟨168,false,(291197/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [5,15,9,10,40],⟨139,true,(22307/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,5,9⟩)) [5,16,6,50,42],⟨135,true,(155607/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,6,7⟩)) [5,17,7,12,43],⟨127,true,(21181/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,7,8⟩)) [5,20,52,13,41],⟨137,true,(96813/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,8,9⟩)) [8,15,9,14,40],⟨189,true,(66037/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,6,7,8⟩)) [8,17,7,20,49],⟨127,true,(15709/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,5⟩)) [5,1,6,0,36],⟨235,true,(29239/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,6,7,8⟩)) [28,8,29,55,47],⟨126,true,(66853/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,1,2,3,4⟩)) [23,14,31,8,46],⟨138,true,(134157/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 2 3 6 9)) [22,54,30,58,24,18,41],⟨369,true,(139887/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 2 5 7 9)) [26,54,35,8,27,20,44],⟨279,true,(119729/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 6 8 9)) [18,24,54,22,19,23,39],⟨689,true,(137491/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 1 3 5 9)) [51,30,16,22,50,25,48],⟨359,true,(1029/6250)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [11,60,17,24,53,30,42],⟨367,true,(53383/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 2 3 8)) [23,16,58,27,8,62,39],⟨589,true,(173551/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 6 7 8)) [17,64,20,34,18,35,45],⟨678,true,(104931/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,8))) [8,38,37],⟨12,false,(1893/3125)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [56,1,4],⟨23,true,(75739/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,8))) [29,41,57],⟨168,false,(67711/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [55,41,20],⟨278,false,(274861/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [60,55,21],⟨129,true,(338401/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [63,53,17],⟨136,true,(296579/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,6,7,8))) [20,17,65],⟨168,true,(290931/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [22,30,59],⟨239,true,(325887/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [29,30,61],⟨289,true,(323491/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,2) 5)) [66,6,1],⟨15,false,(5247/12500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [5,15,70,10,40],⟨139,true,(119657/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,7,8⟩)) [5,20,55,58,41],⟨137,true,(105937/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,8,9⟩)) [8,76,70,58,39],⟨189,true,(29199/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,6,7,8⟩)) [8,17,57,20,68],⟨127,true,(28421/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,5⟩)) [5,1,6,67,66],⟨235,true,(76529/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,5,9⟩)) [70,1,6,3,66],⟨259,true,(105641/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,6,7,8⟩)) [28,8,29,79,69],⟨126,true,(141449/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 2 3 6 9)) [22,78,30,58,73,72,41],⟨369,true,(31459/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 2 5 7 9)) [26,78,35,8,81,20,44],⟨279,true,(12319/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [71,84,17,73,77,30,42],⟨367,true,(117003/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 6 7 8)) [17,74,20,30,72,84,42],⟨678,true,(56883/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 3 9)) [73,72,76,29,70,33,39],⟨689,true,(15619/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [80,1,4],⟨23,true,(169529/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,8))) [29,41,82],⟨168,false,(106789/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [79,41,20],⟨278,false,(533289/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [84,79,21],⟨129,true,(71659/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [85,77,17],⟨136,true,(15797/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,6,7,8))) [20,17,86],⟨168,true,(149883/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [22,30,83],⟨239,true,(68659/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [29,30,87],⟨289,true,(34219/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 6)) [41,29,93],⟨126,false,(93907/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [5,15,91,10,40],⟨139,true,(122377/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,7,8⟩)) [5,20,79,58,41],⟨137,true,(54403/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,8,9⟩)) [8,97,91,58,39],⟨189,true,(75587/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,6,7,8⟩)) [8,17,82,20,89],⟨127,true,(72757/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,5⟩)) [5,1,6,88,66],⟨235,true,(158601/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,5,6,9⟩)) [25,91,30,6,96],⟨259,true,(55867/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,6,7,8⟩)) [28,8,29,100,90],⟨126,true,(73201/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 2 3 6 9)) [22,99,30,58,94,93,41],⟨369,true,(8423/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 2 5 7 9)) [26,99,35,8,102,20,44],⟨279,true,(62329/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [92,105,17,94,98,30,42],⟨367,true,(62113/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 6 7 8)) [17,95,20,30,93,105,42],⟨678,true,(118751/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 3 9)) [94,93,97,29,91,33,39],⟨689,true,(33557/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [101,1,4],⟨23,true,(344601/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,8))) [29,41,103],⟨168,false,(16531/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [100,41,20],⟨278,false,(13247/25000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [105,100,21],⟨129,true,(90793/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [106,98,17],⟨136,true,(20377/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,6,7,8))) [20,17,107],⟨168,true,(304751/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [22,30,104],⟨239,true,(17723/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [29,30,108],⟨289,true,(70757/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 6)) [41,29,114],⟨126,false,(370643/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [5,15,112,10,40],⟨139,true,(30761/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,7,8⟩)) [5,20,100,58,41],⟨137,true,(109401/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,8,9⟩)) [8,118,112,58,39],⟨189,true,(38111/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,6,7,8⟩)) [8,17,103,20,110],⟨127,true,(147747/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,5⟩)) [5,1,6,109,66],⟨235,true,(39863/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,5,6,9⟩)) [25,112,30,6,117],⟨259,true,(5723/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,6,7,8⟩)) [28,8,29,121,111],⟨126,true,(18467/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 2 3 6 9)) [22,120,30,58,115,114,41],⟨369,true,(175269/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 2 5 7 9)) [26,120,35,8,123,20,44],⟨279,true,(125179/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [113,126,17,115,119,30,42],⟨367,true,(128073/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 6 7 8)) [17,116,20,30,114,126,42],⟨678,true,(60793/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 3 9)) [115,114,118,29,112,33,39],⟨689,true,(21773/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [122,1,4],⟨23,true,(86363/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,8))) [29,41,124],⟨168,false,(263829/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [121,41,20],⟨278,false,(527647/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [126,121,21],⟨129,true,(182963/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [127,119,17],⟨136,true,(165237/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,6,7,8))) [20,17,128],⟨168,true,(153793/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [22,30,125],⟨239,true,(361269/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [29,30,129],⟨289,true,(45023/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 6)) [41,29,135],⟨126,false,(5747/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [5,15,133,10,40],⟨139,true,(6171/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,7,8⟩)) [5,20,121,58,41],⟨137,true,(109791/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,8,9⟩)) [8,139,133,58,39],⟨189,true,(153161/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,6,7,8⟩)) [8,17,124,20,131],⟨127,true,(37089/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,5⟩)) [5,1,6,130,66],⟨235,true,(159583/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,5,6,9⟩)) [25,133,30,6,138],⟨259,true,(116039/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,6,7,8⟩)) [28,8,29,142,132],⟨126,true,(37117/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 2 3 6 9)) [22,141,30,58,136,135,41],⟨369,true,(179389/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 2 5 7 9)) [26,141,35,8,144,20,44],⟨279,true,(62739/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [134,147,17,136,140,30,42],⟨367,true,(65047/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 6 7 8)) [17,137,20,30,135,147,42],⟨678,true,(15397/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 3 9)) [136,135,139,29,133,33,39],⟨689,true,(178037/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [143,1,4],⟨23,true,(345583/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,8))) [29,41,145],⟨168,false,(263463/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [142,41,20],⟨278,false,(263519/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [147,142,21],⟨129,true,(183417/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [148,140,17],⟨136,true,(66577/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,6,7,8))) [20,17,149],⟨168,true,(38647/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [22,30,146],⟨239,true,(365389/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [29,30,150],⟨289,true,(364037/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 6)) [41,29,156],⟨126,false,(183109/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [5,15,154,10,40],⟨139,true,(15443/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,7,8⟩)) [5,20,142,58,41],⟨137,true,(54949/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,8,9⟩)) [8,160,154,58,39],⟨189,true,(153397/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,6,7,8⟩)) [8,17,145,20,152],⟨127,true,(148691/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,5⟩)) [5,1,6,151,66],⟨235,true,(159603/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,5,6,9⟩)) [25,154,30,6,159],⟨259,true,(116773/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,6,7,8⟩)) [28,8,29,163,153],⟨126,true,(148699/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 2 3 6 9)) [22,162,30,58,157,156,41],⟨369,true,(181823/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 2 5 7 9)) [26,162,35,8,165,20,44],⟨279,true,(31401/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [155,168,17,157,161,30,42],⟨367,true,(131219/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 6 7 8)) [17,158,20,30,156,168,42],⟨678,true,(124087/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 3 9)) [157,156,160,29,154,33,39],⟨689,true,(180247/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [164,1,4],⟨23,true,(345603/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,8))) [29,41,166],⟨168,false,(105339/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [163,41,20],⟨278,false,(526703/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [168,163,21],⟨129,true,(73459/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [169,161,17],⟨136,true,(334117/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,6,7,8))) [20,17,170],⟨168,true,(310087/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [22,30,167],⟨239,true,(367823/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [29,30,171],⟨289,true,(366247/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 6)) [41,29,177],⟨126,false,(365307/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [5,15,175,10,40],⟨139,true,(123607/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,7,8⟩)) [5,20,163,58,41],⟨137,true,(27489/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,8,9⟩)) [8,181,175,58,39],⟨189,true,(153517/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,6,7,8⟩)) [8,17,166,20,173],⟨127,true,(148797/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,5⟩)) [5,1,6,172,66],⟨235,true,(79803/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,5,6,9⟩)) [25,175,30,6,180],⟨259,true,(58591/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,6,7,8⟩)) [28,8,29,184,174],⟨126,true,(37203/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 2 3 6 9)) [22,183,30,58,178,177,41],⟨369,true,(183253/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 2 5 7 9)) [26,183,35,8,186,20,44],⟨279,true,(125673/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [176,189,17,178,182,30,42],⟨367,true,(32961/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 6 7 8)) [17,179,20,30,177,189,42],⟨678,true,(124607/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 3 9)) [178,177,181,29,175,33,39],⟨689,true,(181539/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [185,1,4],⟨23,true,(172803/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,8))) [29,41,187],⟨168,false,(263291/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [184,41,20],⟨278,false,(526597/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [189,184,21],⟨129,true,(36747/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [190,182,17],⟨136,true,(837/2500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,6,7,8))) [20,17,191],⟨168,true,(310607/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [22,30,188],⟨239,true,(369253/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [29,30,192],⟨289,true,(367539/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [193],⟨12,true,(172803/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 6)) [41,29,198],⟨126,false,(364787/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [5,15,196,10,40],⟨139,true,(123631/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,7,8⟩)) [5,20,184,58,41],⟨137,true,(4399/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,8,9⟩)) [8,203,196,58,39],⟨189,true,(153563/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,6,7,8⟩)) [8,17,187,20,194],⟨127,true,(148849/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,5,6,9⟩)) [25,196,30,6,202],⟨259,true,(117393/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,6,7,8⟩)) [28,8,29,206,195],⟨126,true,(148851/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 2 3 6 9)) [22,205,30,58,199,198,41],⟨369,true,(36817/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 2 5 7 9)) [26,205,35,8,207,20,44],⟨279,true,(125707/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [197,210,17,199,204,30,42],⟨367,true,(66099/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 6 7 8)) [17,200,20,30,198,210,42],⟨678,true,(62453/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 3 9)) [199,198,203,29,196,33,39],⟨689,true,(91141/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,8))) [8,201,37],⟨28,true,(79923/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,8))) [8,38,201],⟨18,true,(309803/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,8))) [29,41,208],⟨168,false,(526543/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [206,41,20],⟨278,false,(105309/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [210,206,21],⟨129,true,(91889/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [211,204,17],⟨136,true,(335173/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,6,7,8))) [20,17,212],⟨168,true,(155453/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [22,30,209],⟨239,true,(74017/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [29,30,213],⟨289,true,(184141/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 6)) [41,29,220],⟨126,false,(45561/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [5,15,218,10,40],⟨139,true,(123643/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,7,8⟩)) [5,20,206,58,41],⟨137,true,(3437/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,8,9⟩)) [8,224,218,58,39],⟨189,true,(30717/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,6,7,8⟩)) [8,17,208,20,216],⟨127,true,(148867/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,5,6,9⟩)) [25,218,30,6,223],⟨259,true,(117511/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,6,7,8⟩)) [28,8,29,227,217],⟨126,true,(148869/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 2 3 6 9)) [22,226,30,58,221,220,41],⟨369,true,(23071/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 2 5 7 9)) [26,226,35,8,228,20,44],⟨279,true,(5029/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [219,231,17,221,225,30,42],⟨367,true,(66199/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 6 7 8)) [17,222,20,30,220,231,42],⟨678,true,(62539/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 3 9)) [221,220,224,29,218,33,39],⟨689,true,(22839/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,8))) [29,41,229],⟨168,false,(21061/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [227,41,20],⟨278,false,(526527/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [231,227,21],⟨129,true,(45949/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [232,225,17],⟨136,true,(167691/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,6,7,8))) [20,17,233],⟨168,true,(155539/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [22,30,230],⟨239,true,(46321/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [29,30,234],⟨289,true,(46089/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 6)) [41,29,239],⟨126,false,(91079/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [5,15,237,10,40],⟨139,true,(1932/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,7,8⟩)) [5,20,227,58,41],⟨137,true,(109987/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,8,9⟩)) [8,243,237,58,39],⟨189,true,(30719/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,6,7,8⟩)) [8,17,229,20,235],⟨127,true,(1191/8000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,5,6,9⟩)) [25,237,30,6,242],⟨259,true,(14697/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,6,7,8⟩)) [28,8,29,246,236],⟨126,true,(37219/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 2 3 6 9)) [22,245,30,58,240,239,41],⟨369,true,(11553/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 2 5 7 9)) [26,245,35,8,247,20,44],⟨279,true,(25147/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [238,250,17,240,244,30,42],⟨367,true,(4141/31250)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 6 7 8)) [17,241,20,30,239,250,42],⟨678,true,(15647/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 3 9)) [240,239,243,29,237,33,39],⟨689,true,(2287/12500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,8))) [29,41,248],⟨168,false,(263259/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [246,41,20],⟨278,false,(526519/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [250,246,21],⟨129,true,(36761/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [251,244,17],⟨136,true,(335499/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,6,7,8))) [20,17,252],⟨168,true,(38897/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [22,30,249],⟨239,true,(11589/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [29,30,253],⟨289,true,(1153/3125)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 6)) [41,29,258],⟨126,false,(182109/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [5,15,256,10,40],⟨139,true,(2473/20000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,7,8⟩)) [5,20,246,58,41],⟨137,true,(27497/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,8,9⟩)) [8,262,256,58,39],⟨189,true,(153599/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,6,7,8⟩)) [8,17,248,20,254],⟨127,true,(74439/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,5,6,9⟩)) [25,256,30,6,261],⟨259,true,(29403/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,6,7,8⟩)) [28,8,29,265,255],⟨126,true,(148879/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 2 3 6 9)) [22,264,30,58,259,258,41],⟨369,true,(185009/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 2 5 7 9)) [26,264,35,8,266,20,44],⟨279,true,(6287/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [257,269,17,259,263,30,42],⟨367,true,(132577/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 6 7 8)) [17,260,20,30,258,269,42],⟨678,true,(125233/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 3 9)) [259,258,262,29,256,33,39],⟨689,true,(91551/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,8))) [29,41,267],⟨168,false,(105303/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [265,41,20],⟨278,false,(131629/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [269,265,21],⟨129,true,(183809/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [270,263,17],⟨136,true,(67113/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,6,7,8))) [20,17,271],⟨168,true,(311233/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [22,30,268],⟨239,true,(371009/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [29,30,272],⟨289,true,(184551/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 6)) [41,29,277],⟨126,false,(364161/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [5,15,275,10,40],⟨139,true,(30913/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,7,8⟩)) [5,20,265,58,41],⟨137,true,(109989/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,8,9⟩)) [8,281,275,58,39],⟨189,true,(76801/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,6,7,8⟩)) [8,17,267,20,273],⟨127,true,(1861/12500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,5,6,9⟩)) [25,275,30,6,280],⟨259,true,(117633/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,6,7,8⟩)) [28,8,29,284,274],⟨126,true,(1861/12500)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 2 3 6 9)) [22,283,30,58,278,277,41],⟨369,true,(92551/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 2 5 7 9)) [26,283,35,8,285,20,44],⟨279,true,(125743/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [276,288,17,278,282,30,42],⟨367,true,(66307/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 6 7 8)) [17,279,20,30,277,288,42],⟨678,true,(25053/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 3 9)) [278,277,281,29,275,33,39],⟨689,true,(11449/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [288,284,21],⟨129,true,(367623/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [289,282,17],⟨136,true,(335603/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,6,7,8))) [20,17,290],⟨168,true,(62253/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [22,30,287],⟨239,true,(185551/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [29,30,291],⟨289,true,(11537/31250)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 6)) [41,29,294],⟨126,false,(364129/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,7,8⟩)) [284,215,20,201,41],⟨17,true,(4047/25000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,5,6,9⟩)) [25,292,30,6,297],⟨259,true,(29411/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 2 3 6 9)) [22,283,30,58,295,294,41],⟨369,true,(37031/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 2 5 7 9)) [26,283,35,8,299,20,44],⟨279,true,(7859/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [293,301,17,295,282,30,42],⟨367,true,(26527/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 6 7 8)) [17,296,20,30,294,301,42],⟨678,true,(31321/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 3 9)) [295,294,281,29,292,33,39],⟨689,true,(183231/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [301,284,21],⟨129,true,(45953/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [302,282,17],⟨136,true,(41953/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,6,7,8))) [20,17,303],⟨168,true,(77821/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [22,30,300],⟨239,true,(74231/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [29,30,304],⟨289,true,(369231/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 6)) [41,29,307],⟨126,false,(36411/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,8,9⟩)) [8,281,305,58,39],⟨189,true,(153603/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,5,6,9⟩)) [25,305,30,6,310],⟨259,true,(117651/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 2 3 6 9)) [22,311,30,58,308,307,41],⟨369,true,(92593/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 2 5 7 9)) [26,311,35,8,312,20,44],⟨279,true,(25149/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [306,314,17,308,282,30,42],⟨367,true,(132647/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 6 7 8)) [17,309,20,30,307,314,42],⟨678,true,(62647/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 3 9)) [308,307,281,29,305,33,39],⟨689,true,(91629/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [314,284,21],⟨129,true,(2941/8000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [315,282,17],⟨136,true,(83909/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,6,7,8))) [20,17,316],⟨168,true,(155647/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [22,30,313],⟨239,true,(185593/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [29,30,317],⟨289,true,(184629/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 6)) [41,29,320],⟨126,false,(3641/10000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,5,6,9⟩)) [25,318,30,6,323],⟨259,true,(58827/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 2 3 6 9)) [22,311,30,58,321,320,41],⟨369,true,(46301/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 2 5 7 9)) [26,311,35,8,324,20,44],⟨279,true,(62873/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [319,326,17,321,282,30,42],⟨367,true,(66327/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 6 7 8)) [17,322,20,30,320,326,42],⟨678,true,(125301/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [326,284,21],⟨129,true,(183813/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [327,282,17],⟨136,true,(335643/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,6,7,8))) [20,17,328],⟨168,true,(311301/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [22,30,325],⟨239,true,(92801/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,8⟩)) [286,215,331,201,41],⟨16,true,(260067/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [330,326,17,332,282,30,42],⟨367,true,(66329/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [334,282,17],⟨136,true,(335647/1000000)⟩⟩]

def recordsRootpmmpmmpp : Array Endpoint := recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 288

private theorem areaRootpmmpmmppSlice0 :
    runArea tableRootpmmpmmpp (seedRecords seedsRootpmmpmmpp) ((stepsRootpmmpmmpp.drop 0).take 20) =
      some (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 20) := by decide +kernel

private theorem areaRootpmmpmmppSlice1 :
    runArea tableRootpmmpmmpp (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 20) ((stepsRootpmmpmmpp.drop 20).take 20) =
      some (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 40) := by decide +kernel

private theorem areaRootpmmpmmppSlice2 :
    runArea tableRootpmmpmmpp (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 40) ((stepsRootpmmpmmpp.drop 40).take 20) =
      some (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 60) := by decide +kernel

private theorem areaRootpmmpmmppSlice3 :
    runArea tableRootpmmpmmpp (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 60) ((stepsRootpmmpmmpp.drop 60).take 20) =
      some (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 80) := by decide +kernel

private theorem areaRootpmmpmmppSlice4 :
    runArea tableRootpmmpmmpp (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 80) ((stepsRootpmmpmmpp.drop 80).take 20) =
      some (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 100) := by decide +kernel

private theorem areaRootpmmpmmppSlice5 :
    runArea tableRootpmmpmmpp (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 100) ((stepsRootpmmpmmpp.drop 100).take 20) =
      some (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 120) := by decide +kernel

private theorem areaRootpmmpmmppSlice6 :
    runArea tableRootpmmpmmpp (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 120) ((stepsRootpmmpmmpp.drop 120).take 20) =
      some (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 140) := by decide +kernel

private theorem areaRootpmmpmmppSlice7 :
    runArea tableRootpmmpmmpp (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 140) ((stepsRootpmmpmmpp.drop 140).take 20) =
      some (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 160) := by decide +kernel

private theorem areaRootpmmpmmppSlice8 :
    runArea tableRootpmmpmmpp (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 160) ((stepsRootpmmpmmpp.drop 160).take 20) =
      some (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 180) := by decide +kernel

private theorem areaRootpmmpmmppSlice9 :
    runArea tableRootpmmpmmpp (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 180) ((stepsRootpmmpmmpp.drop 180).take 20) =
      some (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 200) := by decide +kernel

private theorem areaRootpmmpmmppSlice10 :
    runArea tableRootpmmpmmpp (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 200) ((stepsRootpmmpmmpp.drop 200).take 20) =
      some (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 220) := by decide +kernel

private theorem areaRootpmmpmmppSlice11 :
    runArea tableRootpmmpmmpp (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 220) ((stepsRootpmmpmmpp.drop 220).take 20) =
      some (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 240) := by decide +kernel

private theorem areaRootpmmpmmppSlice12 :
    runArea tableRootpmmpmmpp (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 240) ((stepsRootpmmpmmpp.drop 240).take 20) =
      some (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 260) := by decide +kernel

private theorem areaRootpmmpmmppSlice13 :
    runArea tableRootpmmpmmpp (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 260) ((stepsRootpmmpmmpp.drop 260).take 20) =
      some (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 280) := by decide +kernel

private theorem areaRootpmmpmmppSlice14 :
    runArea tableRootpmmpmmpp (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 280) ((stepsRootpmmpmmpp.drop 280).take 8) =
      some (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 288) := by decide +kernel

theorem recordsRootpmmpmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmpp) : RecordsHold A recordsRootpmmpmmpp := by
  have hsigns := signsRootpmmpmmpp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmpmmpp_sound S hp) records_empty seedsRootpmmpmmpp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 20) :=
    S.run_area hsigns hbase areaRootpmmpmmppSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 40) :=
    S.run_area hsigns h0 areaRootpmmpmmppSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 60) :=
    S.run_area hsigns h1 areaRootpmmpmmppSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 80) :=
    S.run_area hsigns h2 areaRootpmmpmmppSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 100) :=
    S.run_area hsigns h3 areaRootpmmpmmppSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 120) :=
    S.run_area hsigns h4 areaRootpmmpmmppSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 140) :=
    S.run_area hsigns h5 areaRootpmmpmmppSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 160) :=
    S.run_area hsigns h6 areaRootpmmpmmppSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 180) :=
    S.run_area hsigns h7 areaRootpmmpmmppSlice8
  have h9 : RecordsHold A (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 200) :=
    S.run_area hsigns h8 areaRootpmmpmmppSlice9
  have h10 : RecordsHold A (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 220) :=
    S.run_area hsigns h9 areaRootpmmpmmppSlice10
  have h11 : RecordsHold A (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 240) :=
    S.run_area hsigns h10 areaRootpmmpmmppSlice11
  have h12 : RecordsHold A (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 260) :=
    S.run_area hsigns h11 areaRootpmmpmmppSlice12
  have h13 : RecordsHold A (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 280) :=
    S.run_area hsigns h12 areaRootpmmpmmppSlice13
  have h14 : RecordsHold A (recordsThrough seedsRootpmmpmmpp stepsRootpmmpmmpp 288) :=
    S.run_area hsigns h13 areaRootpmmpmmppSlice14
  exact h14

def factorsRootpmmpmmpp : List PhysicalFactor := [
   ⟨.quadArea (3,1,2,8) false (.original (.scalar 39)) [6,7] 5 58 23 8,[((-32271/500000),[]),((12900645383/250000000000),[0]),((-12900645383/250000000000),[0,10]),((-828157/1000000),[1,2]),((828157/1000000),[1,11]),((219939895383/250000000000),[2,10]),((-219939895383/250000000000),[11])]⟩,
   ⟨.endpoint (0,1,5) false 75,[((5247/12500),[]),((-1),[0,4])]⟩,
   ⟨.endpoint (2,3,8) false 23,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,7,9) false 326,[((-62873/500000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (2,6,7) true 28,[((-93/1000),[]),(1,[1,7]),((-1),[1,9]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (2,6,9) true 30,[((-93/1000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,4,8) true 31,[((907/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,11]),((-1),[10]),((-1),[11])]⟩,
   ⟨.endpoint (3,5,8) true 32,[((-93/1000),[]),((-1),[2,4]),(1,[2,10]),(1,[4,11]),(1,[5]),((-1),[5,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,6,8) true 33,[((-93/1000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (1,2,7) true 284,[((-1861/12500),[]),((-1),[0,1]),(1,[0,8]),(1,[1,9])]⟩,
   ⟨.endpoint (1,2,8) true 8,[((-347/500),[]),((-1),[0,1]),(1,[0,10]),(1,[1,11])]⟩,
   ⟨.endpoint (1,2,9) true 329,[((-183813/500000),[]),((-1),[0,1]),(1,[0,12]),(1,[1,13])]⟩,
   ⟨.endpoint (1,2,5) false 6,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,3,8) false 58,[((-134157/1000000),[]),(1,[0]),((-1),[0,10]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (1,3,6) false 335,[((-335647/1000000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,4,9) true 15,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,8) true 20,[((-93/1000),[]),((-1),[0,8]),(1,[0,10]),(1,[8,11]),((-1),[9,10])]⟩,
   ⟨.endpoint (1,6,7) true 17,[((-93/1000),[]),((-1),[0,6]),(1,[0,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (1,6,9) true 19,[((-279/1000),[]),((-1),[0,6]),(1,[0,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (0,2,7) true 2,[((-279/1000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 214,[((-79923/500000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 1,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,3,5) false 4,[((-93/1000),[]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (0,1,7) false 298,[((-4047/25000),[]),(1,[0,8])]⟩,
   ⟨.endpoint (0,1,8) false 215,[((-309803/500000),[]),(1,[0,10])]⟩,
   ⟨.endpoint (0,1,6) false 333,[((-260067/1000000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (5,7,9) false 35,[((-93/1000),[]),((-1),[4,9]),(1,[4,13]),(1,[5,8]),((-1),[5,12]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.relation (.quad (0,2,8,3) [5] false) true,[((-449/1000),[]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (1,2,8,3) [6,7] false) true,[((-93/125),[]),(1,[0]),((-1),[0,1]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (1,2,6,9) [7] false) true,[((-449/1000),[]),((-1),[0,1]),(1,[0,12]),(1,[1,7]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.quadSupport (3,1,2,8) false (.original (.scalar 39)) [6,7] (.opposite [] [6,7] (139/10)),[((-103235104617/250000000000),[0]),((103235104617/250000000000),[0,10]),((-12927/10000),[1,2]),((12927/10000),[1,11]),((219939895383/250000000000),[2,10]),((-219939895383/250000000000),[11])]⟩]

def polynomialsRootpmmpmmpp : List Polynomial := factorsRootpmmpmmpp.map PhysicalFactor.polynomial

theorem factorsRootpmmpmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmpp) : ∀ p ∈ polynomialsRootpmmpmmpp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmpmmpp_sound S hp) (signsRootpmmpmmpp_sound S hp) (recordsRootpmmpmmpp_sound S hp)
  decide +kernel

def midRootpmmpmmpp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(454067/1000000)),((269511/1000000),(171459/200000)),((37733/200000),(19669/25000)),((3022/15625),(580837/1000000)),((317247/1000000),(742899/1000000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootpmmpmmpp : Box := [((93979/125000),(416191/500000)),((633317/1000000),(69801/100000)),((17237/25000),(416191/500000)),((633317/1000000),(69801/100000)),((51431/200000),(118639/250000)),((26647/200000),(64899/200000)),((256457/500000),(24703/31250)),((37733/200000),(423497/1000000)),((51921/250000),(5566/15625)),((99297/200000),(694977/1000000)),((122097/125000),1),((87171/200000),(578757/1000000)),((258571/1000000),(87731/200000)),((29533/31250),1)]

def cutsRootpmmpmmpp : List Cut := [
   ⟨20,11,true,(181759/1000000)⟩,
   ⟨24,0,true,(309803/500000)⟩,
   ⟨2,1,false,(866763/1000000)⟩,
   ⟨10,0,true,(93979/125000)⟩,
   ⟨10,1,false,(69801/100000)⟩,
   ⟨10,10,true,(457719/500000)⟩,
   ⟨10,11,true,(87171/200000)⟩,
   ⟨11,12,true,(258571/1000000)⟩,
   ⟨6,2,true,(64923/125000)⟩,
   ⟨6,3,false,(813401/1000000)⟩,
   ⟨13,2,true,(541399/1000000)⟩,
   ⟨15,0,false,(416191/500000)⟩,
   ⟨15,3,true,(633317/1000000)⟩,
   ⟨15,12,false,(87731/200000)⟩,
   ⟨15,13,true,(29533/31250)⟩,
   ⟨21,5,true,(26647/200000)⟩,
   ⟨7,2,true,(138999/250000)⟩,
   ⟨1,4,false,(558317/1000000)⟩,
   ⟨12,4,false,(118639/250000)⟩,
   ⟨12,5,false,(26859/62500)⟩,
   ⟨8,6,false,(24703/31250)⟩,
   ⟨18,7,false,(563019/1000000)⟩,
   ⟨25,6,true,(312437/1000000)⟩,
   ⟨19,9,true,(399707/1000000)⟩,
   ⟨23,8,true,(97239/500000)⟩,
   ⟨9,8,true,(40599/200000)⟩,
   ⟨5,6,true,(210721/500000)⟩,
   ⟨3,8,false,(234299/500000)⟩,
   ⟨14,7,false,(534187/1000000)⟩,
   ⟨22,4,true,(51431/200000)⟩,
   ⟨22,5,false,(64899/200000)⟩,
   ⟨26,8,false,(5566/15625)⟩,
   ⟨16,9,false,(694977/1000000)⟩,
   ⟨17,7,false,(423497/1000000)⟩,
   ⟨17,8,true,(51921/250000)⟩,
   ⟨17,9,true,(99297/200000)⟩,
   ⟨4,6,true,(2649/6250)⟩,
   ⟨28,2,false,(416191/500000)⟩,
   ⟨27,1,true,(633317/1000000)⟩,
   ⟨27,3,false,(69801/100000)⟩,
   ⟨29,2,true,(580623/1000000)⟩,
   ⟨30,2,true,(2993/5000)⟩,
   ⟨32,10,true,(122097/125000)⟩,
   ⟨0,2,true,(617523/1000000)⟩,
   ⟨31,6,true,(256457/500000)⟩,
   ⟨2,2,true,(17237/25000)⟩,
   ⟨2,11,false,(578757/1000000)⟩]

theorem midRootpmmpmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmpp) : midRootpmmpmmpp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmpmmpp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmpmmpp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpp) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmpmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmpp) : boxRootpmmpmmpp.Holds x := by
  have hb := midRootpmmpmmpp_sound S hp
  have hf := factorsRootpmmpmmpp_sound S hp
  have b0 : Box.Holds [((93979/125000),(416191/500000)),((104617/250000),(69801/100000)),((138999/250000),(879759/1000000)),((633317/1000000),(813401/1000000)),((51431/200000),(118639/250000)),((26647/200000),(64899/200000)),((210721/500000),(24703/31250)),((37733/200000),(534187/1000000)),((40599/200000),(5566/15625)),((399707/1000000),(742899/1000000)),((457719/500000),1),((87171/200000),(9588/15625)),((258571/1000000),(87731/200000)),((29533/31250),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmpmmpp.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((93979/125000),(416191/500000)),((633317/1000000),(69801/100000)),((17237/25000),(416191/500000)),((633317/1000000),(69801/100000)),((51431/200000),(118639/250000)),((26647/200000),(64899/200000)),((256457/500000),(24703/31250)),((37733/200000),(423497/1000000)),((51921/250000),(5566/15625)),((99297/200000),(694977/1000000)),((122097/125000),1),((87171/200000),(578757/1000000)),((258571/1000000),(87731/200000)),((29533/31250),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpmmpmmpp.drop 32).take 15) (by decide +kernel)
  exact b1

theorem terminalRootpmmpmmpp_checked : emptyBox polynomialsRootpmmpmmpp[10]! boxRootpmmpmmpp = true := by decide +kernel

theorem caseRootpmmpmmpp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmmpmmpp) : False :=
  by
  apply emptyBox_sound terminalRootpmmpmmpp_checked (boxRootpmmpmmpp_sound S hp)
  apply factorsRootpmmpmmpp_sound S hp
  exact List.getElem_mem (l := polynomialsRootpmmpmmpp) (n := 10) (by decide +kernel)

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
