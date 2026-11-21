module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmmp

/-! Exact signed and affine deductions for rootppppmmpp. -/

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

def pathRootppppmmpp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) false,Bracket.fact (2,4,7) true,Bracket.fact (2,6,7) true]

def inputRootppppmmpp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((87171/200000),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((134643/500000),(171459/200000)),((37733/200000),(182781/250000)),((273781/1000000),(19661/25000)),((271159/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(298373/500000)),((10571/100000),(290629/1000000)),((417837/500000),1)]

theorem inputRootppppmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpp) : inputRootppppmmpp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpp) (by decide +kernel) hp))) (boxRootppppmmp_sound S (scope_sound (earlier := pathRootppppmmp) (later := pathRootppppmmpp) (by decide +kernel) hp))
  exact b₀

def traceRootppppmmpp : List SignStep := [
   .box (0,5,9) true (86037429573/1000000000000),
   .box (0,6,9) true (-1568683971/125000000000),
   .box (0,7,9) true (-68195677/500000000000),
   .box (1,4,5) false (1326485449/100000000000),
   .box (3,5,9) false (-6335729811/1000000000000),
   .box (4,5,8) true (16464934931/200000000000),
   .extreme 2 8 true ⟨(0,7,9),[],8,Bracket.fact (0,7,8) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (1,7,8) false⟩,
   .extreme 8 3 true ⟨(1,7,9),[],3,Bracket.fact (7,9,3) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 3 4 true ⟨(2,7,8),[],4,Bracket.fact (7,8,4) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],2,Bracket.fact (5,3,2) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨3,1,2,5,6⟩ (Bracket.fact (3,1,6) true),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨6,1,2,3,7⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨6,1,2,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨7,1,2,4,6⟩ (Bracket.fact (7,4,6) false)]

def tableRootppppmmpp : List SFact := conclusions (initial ++ pathRootppppmmpp) traceRootppppmmpp

theorem signsRootppppmmpp_checked :
    replaySigns inputRootppppmmpp (initial ++ pathRootppppmmpp) traceRootppppmmpp = some tableRootppppmmpp := by decide +kernel

theorem signsRootppppmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpp) : AllHold (SFact.Holds V) tableRootppppmmpp :=
  S.stage_signs hp (inputRootppppmmpp_sound S hp) signsRootppppmmpp_checked

def seedsRootppppmmpp : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.ancestor ⟨18,true,(404027/1000000)⟩ 0,(404027/1000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,3) true,(9119568507/50000000000)),
   (.floor (0,2,4) true,(104617/250000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [],(93/1000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 1,(374863/1000000)),
   (.floor (0,3,9) true,(579990521589/1000000000000)),
   (.cost (0,5,9) true [],(93/1000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨127,true,(1923/15625)⟩ 2,(1923/15625)),
   (.cost (1,3,7) false [],(93/1000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 3,(60101/500000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨158,true,(124599/1000000)⟩ 4,(124599/1000000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.ancestor ⟨189,true,(121583/1000000)⟩ 5,(121583/1000000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.cost (2,3,5) true [6],(279/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,7) true [6],(279/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.cost (2,4,7) true [],(93/1000)),
   (.ancestor ⟨248,true,(60101/500000)⟩ 6,(60101/500000)),
   (.ancestor ⟨259,true,(123477/1000000)⟩ 7,(123477/1000000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.ancestor ⟨279,true,(109981/1000000)⟩ 8,(109981/1000000)),
   (.ancestor ⟨289,true,(18341/125000)⟩ 9,(18341/125000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (3,8,9) false [7],(279/1000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (4,6,9) false [7],(279/1000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.cost (7,8,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,3,9) true .box,(19078515359/20000000000)),
   (.cap (1,2,3) true .box,(219939895383/250000000000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.cap (1,2,9) true .box,(56842779157/100000000000)),
   (.ancestor ⟨134,false,(153/500)⟩ 10,(153/500)),
   (.cap (1,3,6) false .box,(345547365357/500000000000)),
   (.cap (2,3,7) true .box,(313842824391/500000000000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000)),
   (.cap (2,4,9) true .box,(77373/100000)),
   (.cap (3,8,9) false .box,(363380186887/500000000000)),
   (.cap (4,6,9) false .box,(12555084591/20000000000))]

def ancestorsRootppppmmpp : Array Endpoint := #[
   recordAt recordsGlobalFinal 135,
   recordAt recordsGlobalFinal 141,
   recordAt recordsRootppppmmp 40,
   recordAt recordsGlobalFinal 137,
   recordAt recordsGlobalFinal 131,
   recordAt recordsGlobalFinal 134,
   recordAt recordsGlobalFinal 136,
   recordAt recordsGlobalFinal 132,
   recordAt recordsRootppppmmp 36,
   recordAt recordsGlobalFinal 127,
   recordAt recordsRootppppmmp 33]

theorem seedsRootppppmmpp_checked :
    (seedsRootppppmmpp.all (fun (b,v) => b.check inputRootppppmmpp tableRootppppmmpp ancestorsRootppppmmpp v)) = true := by decide +kernel

theorem ancestorsRootppppmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpp) : RecordsHold A ancestorsRootppppmmpp := by
  intro i hi
  have h : i < 11 := hi
  interval_cases i
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpp) (by decide +kernel) hp)) 135
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpp) (by decide +kernel) hp)) 141
  · exact S.area_record (recordsRootppppmmp_sound S (scope_sound (earlier := pathRootppppmmp) (later := pathRootppppmmpp) (by decide +kernel) hp)) 40
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpp) (by decide +kernel) hp)) 137
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpp) (by decide +kernel) hp)) 131
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpp) (by decide +kernel) hp)) 134
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpp) (by decide +kernel) hp)) 136
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpp) (by decide +kernel) hp)) 132
  · exact S.area_record (recordsRootppppmmp_sound S (scope_sound (earlier := pathRootppppmmp) (later := pathRootppppmmpp) (by decide +kernel) hp)) 36
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpp) (by decide +kernel) hp)) 127
  · exact S.area_record (recordsRootppppmmp_sound S (scope_sound (earlier := pathRootppppmmp) (later := pathRootppppmmpp) (by decide +kernel) hp)) 33

def stepsRootppppmmpp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [50,26,15],⟨127,false,(6347/12500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [25,14,32,12,55],⟨126,true,(6053/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [28,32,25,34,55],⟨269,true,(1489/12500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,4,9⟩)) [56,53,23,16,12],⟨349,false,(7137/20000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,7,9⟩)) [26,16,28,15,50],⟨379,true,(111483/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,7,8,9⟩)) [26,40,27,64,56],⟨378,true,(20593/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,3⟩)) [28,4,16,9,49],⟨129,true,(57447/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 9 1 2 3 5)) [12,11,24,4,13,10,48],⟨135,true,(164227/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [32,16,43,12,62,15,54],⟨279,true,(31399/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 7 8 9)) [44,12,22,26,21,27,56],⟨178,true,(125031/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 2 3 9)) [5,43,10,32,9,38,56],⟨67,true,(123457/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 9)) [12,43,16,32,66,38,56],⟨167,true,(5043/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 1 2 3 7)) [12,44,26,22,15,35,58],⟨127,true,(154259/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [25,50,61],⟨136,false,(6657/10000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [38,15,71],⟨136,true,(14343/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [65,15,69],⟨138,true,(80249/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,7,9))) [56,68,64],⟨237,false,(123921/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [64,38,43],⟨369,true,(297483/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,7,8,9))) [65,64,44],⟨389,true,(38431/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,9,false⟩) [45,13,7,2,10,16,28],⟨359,true,(244441/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,true⟩) [50,25,74,61,45,47],⟨26,false,(26071/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,9,false⟩) [50,25,74,61,4,48,49],⟨69,false,(818967/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,1,4,false⟩) [50,25,74,61,51,53],⟨146,false,(353783/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,1,false⟩) [50,26,15,72,45,46],⟨17,false,(147387/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,9,false⟩) [50,26,15,72,4,48,49],⟨79,false,(307019/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,4,9,false⟩) [73,38,71,15,18,37,42],⟨479,true,(14873/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,3,8,true⟩) [82,41,71,17,75,36,39],⟨378,true,(61483/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,2,false⟩) [76,38,32,25,12,72],⟨126,true,(127319/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,2,9,true⟩) [76,38,32,25,28,68],⟨269,true,(123017/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [56,77,88,25,50,16],⟨136,false,(5159/8000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,2,9,false⟩) [56,77,88,25,56],⟨269,false,(466201/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,3,9,true⟩) [56,77,88,25,56],⟨369,false,(640667/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [91,43,64,38,12,87,66],⟨127,true,(201119/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),7,0,1,true⟩) [58,44,64,86,1,3,4],⟨17,true,(196401/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),7,1,5,false⟩) [58,44,64,86,67,19,20],⟨157,true,(106961/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,3,8,true⟩) [59,43,85,41,36,39,78],⟨378,true,(124769/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [50,92,15],⟨237,false,(585641/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,8,9) 7)) [95,64,44],⟨389,true,(82313/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [85,41,43],⟨469,true,(38123/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [25,92,32,12,96],⟨126,true,(28429/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [28,32,25,68,96],⟨269,true,(16269/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [32,16,43,12,100,15,89],⟨279,true,(136189/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [25,50,99],⟨136,false,(128923/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,4,9,false⟩) [102,38,71,15,18,37,98],⟨479,true,(123583/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,2,9,true⟩) [96,38,32,25,28,101],⟨269,true,(65917/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [56,77,104,25,50,16],⟨136,false,(635821/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,3,9,true⟩) [56,77,104,25,56],⟨369,false,(12637/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,4,9,true⟩) [56,77,104,25,57,63],⟨469,false,(625583/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [106,43,64,38,12,99,66],⟨127,true,(102469/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,3,8,true⟩) [107,43,103,41,36,39,97],⟨378,true,(128121/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [50,108,15],⟨237,false,(290911/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,8,9) 7)) [109,64,44],⟨389,true,(83151/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [103,41,43],⟨469,true,(309583/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [25,108,32,12,110],⟨126,true,(17961/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [28,32,25,101,110],⟨269,true,(132699/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [32,16,43,12,114,15,105],⟨279,true,(277/2000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,4,9,false⟩) [105,38,71,15,18,37,112],⟨479,true,(124679/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,2,9,true⟩) [110,38,32,25,28,115],⟨269,true,(133069/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [56,77,117,25,50,16],⟨136,false,(634553/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,3,9,true⟩) [56,77,117,25,56],⟨369,false,(126123/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,4,9,true⟩) [56,77,117,25,57,63],⟨469,false,(312491/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [119,43,64,38,12,113,66],⟨127,true,(51347/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,3,8,true⟩) [120,43,116,41,36,39,111],⟨378,true,(64327/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [50,121,15],⟨237,false,(145343/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,8,9) 7)) [122,64,44],⟨389,true,(333137/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [116,41,43],⟨469,true,(310679/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [25,121,32,12,123],⟨126,true,(143871/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [28,32,25,115,123],⟨269,true,(33293/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [32,16,43,12,127,15,118],⟨279,true,(138847/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,4,9,false⟩) [118,38,71,15,18,37,125],⟨479,true,(124903/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,2,9,true⟩) [123,38,32,25,28,128],⟨269,true,(133227/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [56,77,130,25,50,16],⟨136,false,(63439/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,3,9,true⟩) [56,77,130,25,56],⟨369,false,(630457/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,4,9,true⟩) [56,77,130,25,57,63],⟨469,false,(124981/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [132,43,64,38,12,126,66],⟨127,true,(205443/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,2,8,false⟩) [133,43,129,41,30,33,35],⟨278,true,(26261/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,3,8,true⟩) [133,43,129,41,36,39,124],⟨378,true,(128737/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [50,134,15],⟨237,false,(581317/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,8,9) 7)) [136,64,44],⟨389,true,(16661/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [129,41,43],⟨469,true,(310903/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [25,134,32,12,137],⟨126,true,(71947/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [28,32,25,128,137],⟨269,true,(3331/25000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [32,16,43,12,141,15,131],⟨279,true,(34723/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,4,9,false⟩) [131,38,71,15,18,37,139],⟨479,true,(7809/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [137,38,32,25,13,67,94],⟨156,true,(26657/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,9,true⟩) [137,38,32,25,66,16,21],⟨169,true,(50427/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,2,9,true⟩) [137,38,32,25,28,142],⟨269,true,(133247/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [56,77,146,25,50,16],⟨136,false,(63437/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,3,9,true⟩) [56,77,146,25,56],⟨369,false,(630437/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,4,9,true⟩) [56,77,146,25,57,63],⟨469,false,(124979/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [148,43,64,38,12,140,66],⟨127,true,(4109/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,0,2,false⟩) [149,43,143,41,6,8,9],⟨27,true,(91693/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,3,8,true⟩) [149,43,143,41,36,39,138],⟨378,true,(103/800)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [50,150,15],⟨237,false,(58131/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [50,26,150],⟨137,false,(39531/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,4) 7)) [29,150,17],⟨124,true,(7829/20000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,8,9) 7)) [152,64,44],⟨389,true,(333233/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [143,41,43],⟨469,true,(9717/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [25,150,32,12,153],⟨126,true,(143897/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [28,32,25,142,153],⟨269,true,(2082/15625)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [32,16,43,12,159,15,147],⟨279,true,(69449/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [155],⟨234,false,(12171/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,4,9,false⟩) [147,38,71,15,18,37,157],⟨479,true,(124951/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,1,true⟩) [153,38,32,25,0,1,93],⟨16,true,(131349/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,2,9,true⟩) [153,38,32,25,28,160],⟨269,true,(133249/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [56,77,164,25,50,16],⟨136,false,(9912/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,3,9,true⟩) [56,77,164,25,56],⟨369,false,(126087/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,4,9,true⟩) [56,77,164,25,57,63],⟨469,false,(312447/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,3,8,true⟩) [167,43,162,41,36,39,156],⟨378,true,(8047/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,8,9) 7)) [168,64,44],⟨389,true,(66647/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [162,41,43],⟨469,true,(310951/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 2 7 9)) [151,16,160,1,9,15,50],⟨79,true,(37019/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [45,13,7,2,171,21,160],⟨579,true,(105137/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,4,9,false⟩) [165,38,71,15,18,37,170],⟨479,true,(15619/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,5,9,true⟩) [153,38,32,25,31,79,172],⟨569,true,(130357/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,3,8,true⟩) [167,43,173,41,36,39,169],⟨378,true,(128753/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,8) 7)) [175,15,69],⟨138,true,(10837/31250)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [29,160,173],⟨249,true,(7137/20000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,8,9) 7)) [175,64,44],⟨389,true,(83309/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [173,41,43],⟨469,true,(38869/125000)⟩⟩]

def recordsRootppppmmpp : Array Endpoint := recordsThrough seedsRootppppmmpp stepsRootppppmmpp 120

theorem recordsRootppppmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpp) : RecordsHold A recordsRootppppmmpp := by
  have hsigns := signsRootppppmmpp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmmpp_sound S hp) (ancestorsRootppppmmpp_sound S hp) seedsRootppppmmpp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmmpp stepsRootppppmmpp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppppmmpp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppppmmpp stepsRootppppmmpp 48) :=
    S.run_area hsigns h0 (ss := (stepsRootppppmmpp.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootppppmmpp stepsRootppppmmpp 72) :=
    S.run_area hsigns h1 (ss := (stepsRootppppmmpp.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootppppmmpp stepsRootppppmmpp 96) :=
    S.run_area hsigns h2 (ss := (stepsRootppppmmpp.drop 72).take 24) (by decide +kernel)
  have h4 : RecordsHold A (recordsThrough seedsRootppppmmpp stepsRootppppmmpp 120) :=
    S.run_area hsigns h3 (ss := (stepsRootppppmmpp.drop 96).take 24) (by decide +kernel)
  exact h4

def factorsRootppppmmpp : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(2,3,7),6,0,1,true⟩,153,38,32,25,0,1,93⟩,[((-5937398631/100000000000),[]),((-93/1000),[0]),((-93/1000),[0,1]),((58131/100000),[0,6]),((-93/1000),[0,8])]⟩,
   ⟨.barycentric ⟨⟨(2,3,9),7,0,1,true⟩,56,64,160,26,0,1,4⟩,[((-15219573937473/500000000000000),[]),((-69449/500000),[0]),((-111483/1000000),[0,1]),((428341832661/500000000000),[0,8]),((-279/1000),[0,12])]⟩,
   ⟨.barycentric ⟨⟨(2,3,9),7,0,2,false⟩,56,64,160,26,0,5,9⟩,[((-69449/500000),[1,2]),((428341832661/500000000000),[1,9]),((-279/1000),[1,13])]⟩,
   ⟨.barycentric ⟨⟨(3,9,8),7,0,1,true⟩,58,44,175,64,1,4,3⟩,[((-18298883380491/500000000000000),[]),((-93/1000),[0]),((363380186887/500000000000),[0,8]),((-111483/1000000),[0,10]),((-128753/1000000),[0,12])]⟩,
   ⟨.barycentric ⟨⟨(4,9,6),7,0,2,false⟩,167,43,41,173,6,9,8⟩,[((-14598303/500000000),[]),((-93/1000),[1]),((-15619/125000),[1,7]),((312447/500000),[1,9]),((-93/1000),[1,13])]⟩,
   ⟨.endpoint (2,4,9) true 177,[((-7137/20000),[]),(1,[1]),((-1),[1,13]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (2,7,9) true 160,[((-69449/500000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (2,6,9) true 164,[((-133249/1000000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,8,9) false 178,[((-83309/250000),[]),(1,[2,10]),((-1),[2,12]),((-1),[10,13]),((-1),[11]),(1,[11,12]),(1,[13])]⟩,
   ⟨.endpoint (4,6,9) false 179,[((-38869/125000),[]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[6,13]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,3,8) false 176,[((-10837/31250),[]),(1,[0]),((-1),[0,10]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (1,3,6) false 74,[((-14343/50000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (0,1,6) false 163,[((-131349/500000),[]),(1,[0,6])]⟩,
   ⟨.supportEnvelope ⟨.quad (2,3,4,7) [6] true (.standard 0),(2,3,7),(2,3,4),(2,4,7),true,true,true,(2697/5000),26,161⟩,[((2184291/20000000),[]),((651/2500),[1]),((6963/20000),[1,2]),((-12171/20000),[1,9]),((-279/1000),[2,3]),((-1383/20000),[2,8]),((2697/5000),[3,9]),((-2697/5000),[8]),((1383/20000),[9])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (0,2,6,7,1) true,(0,1,2),(0,1,7),(0,2,7),false,false,true,(1023/1000),0,83⟩,[((-41120973/250000000),[]),((-108363/250000),[0,1]),((279/1000),[0,8]),((1023/1000),[1,9])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (0,2,6,7,9) true,(0,2,9),(0,7,9),(0,2,7),true,true,true,(1023/1000),9,84⟩,[((-115090063397/500000000000),[]),((1023/1000),[1,9]),((-204481/500000),[1,13]),((374863/1000000),[8,13]),((-374863/1000000),[9,12])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (2,6,7,9,0) true,(0,2,6),(0,2,9),(2,6,9),true,true,true,(1023/1000),80,9⟩,[((-9773053273/50000000000),[]),((374863/1000000),[1,7]),((-25079/50000),[1,13]),((1023/1000),[6,13]),((-1023/1000),[7,12])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (2,6,7,9,1) true,(1,2,6),(1,2,9),(2,6,9),true,true,true,(1023/1000),158,52⟩,[((-8179505392354829/100000000000000000),[]),((31067520843/100000000000),[0,1]),((-45457220843/100000000000),[0,6]),((143897/1000000),[0,12]),((56842779157/100000000000),[1,7]),((-879103/1000000),[1,13]),((1023/1000),[6,13]),((-1023/1000),[7,12])]⟩]

def polynomialsRootppppmmpp : List Polynomial := factorsRootppppmmpp.map PhysicalFactor.polynomial

theorem factorsRootppppmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpp) : ∀ p ∈ polynomialsRootppppmmpp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppppmmpp_sound S hp) (signsRootppppmmpp_sound S hp) (recordsRootppppmmpp_sound S hp)
  decide +kernel

def midRootppppmmpp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((87171/200000),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((134643/500000),(171459/200000)),((37733/200000),(182781/250000)),((273781/1000000),(19661/25000)),((271159/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(298373/500000)),((10571/100000),(290629/1000000)),((417837/500000),1)]

def boxRootppppmmpp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((87171/200000),(879759/1000000)),((395423/1000000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((19657/50000),(171459/200000)),((37733/200000),(5929/10000)),((156613/500000),(352921/500000)),((364047/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(33311/62500)),((10571/100000),(290629/1000000)),((417837/500000),1)]

def cutsRootppppmmpp : List Cut := [
   ⟨5,3,true,(76117/200000)⟩,
   ⟨8,11,false,(545791/1000000)⟩,
   ⟨10,11,false,(33311/62500)⟩,
   ⟨9,3,true,(395423/1000000)⟩,
   ⟨9,7,false,(299057/500000)⟩,
   ⟨12,6,true,(298601/1000000)⟩,
   ⟨7,6,true,(354069/1000000)⟩,
   ⟨6,8,true,(290227/1000000)⟩,
   ⟨11,7,false,(5929/10000)⟩,
   ⟨13,8,false,(184091/250000)⟩,
   ⟨14,9,true,(286011/1000000)⟩,
   ⟨15,9,true,(40313/125000)⟩,
   ⟨16,6,true,(184001/500000)⟩,
   ⟨17,6,true,(378149/1000000)⟩,
   ⟨0,6,true,(19473/50000)⟩,
   ⟨1,8,true,(58281/200000)⟩,
   ⟨2,9,true,(42853/125000)⟩,
   ⟨3,8,true,(156613/500000)⟩,
   ⟨4,9,true,(364047/1000000)⟩,
   ⟨13,8,false,(352921/500000)⟩,
   ⟨0,6,true,(19657/50000)⟩]

theorem midRootppppmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpp) : midRootppppmmpp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppppmmpp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppppmmpp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpp) (by decide +kernel) hp))
  exact b20

theorem boxRootppppmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpp) : boxRootppppmmpp.Holds x := by
  have hb := midRootppppmmpp_sound S hp
  have hf := factorsRootppppmmpp_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((87171/200000),(879759/1000000)),((395423/1000000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((19657/50000),(171459/200000)),((37733/200000),(5929/10000)),((156613/500000),(352921/500000)),((364047/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(33311/62500)),((10571/100000),(290629/1000000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppppmmpp.drop 0).take 21) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
