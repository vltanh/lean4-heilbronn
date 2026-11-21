module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmppmmp

/-! Exact signed and affine deductions for rootpmmppmmpp. -/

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

def pathRootpmmppmmpp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) true,Bracket.fact (0,5,6) false,Bracket.fact (6,7,8) false,Bracket.fact (5,6,8) true,Bracket.fact (1,6,7) true]

def inputRootpmmppmmpp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((140369/1000000),(617011/1000000)),((145217/1000000),(599997/1000000)),((26827/62500),(171459/200000)),((37733/200000),(1199/2000)),((3022/15625),(315207/500000)),((73601/200000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootpmmppmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmpp) : inputRootpmmppmmpp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmppmmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmpp) (by decide +kernel) hp))) (boxRootpmmppmmp_sound S (scope_sound (earlier := pathRootpmmppmmp) (later := pathRootpmmppmmpp) (by decide +kernel) hp))
  exact b₀

def traceRootpmmppmmpp : List SignStep := [
   .box (0,6,9) true (-10706069171/125000000000),
   .box (1,4,5) false (-3087157733/1000000000000),
   .box (2,3,5) true (90221658693/1000000000000),
   .box (3,5,9) false (3289174443/125000000000),
   .box (4,5,8) true (16464934931/200000000000),
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .extreme 0 2 true ⟨(3,5,8),[],0,Bracket.fact (5,8,0) false⟩,
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩,
   .extreme 2 8 true ⟨(4,7,9),[],8,Bracket.fact (4,7,8) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(2,5,8),[6],7,Bracket.fact (5,8,7) true⟩ false (525853240557/1000000000000) .box,
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨0,1,3,7,8⟩ (Bracket.fact (0,7,8) false),
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨5,0,1,3,7⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,0,3,6,8⟩ (Bracket.fact (5,3,6) false),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,1,2,3,7⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨6,1,2,5,8⟩ (Bracket.fact (6,1,8) false),
   .plucker ⟨6,1,2,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨6,1,3,4,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨7,1,2,4,6⟩ (Bracket.fact (7,4,6) false),
   .plucker ⟨7,1,2,6,9⟩ (Bracket.fact (7,6,9) true)]

def tableRootpmmppmmpp : List SFact := conclusions (initial ++ pathRootpmmppmmpp) traceRootpmmppmmpp

theorem signsRootpmmppmmpp_checked :
    replaySigns inputRootpmmppmmpp (initial ++ pathRootpmmppmmpp) traceRootpmmppmmpp = some tableRootpmmppmmpp := by decide +kernel

theorem signsRootpmmppmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmpp) : AllHold (SFact.Holds V) tableRootpmmppmmpp :=
  S.stage_signs hp (inputRootpmmppmmpp_sound S hp) signsRootpmmppmmpp_checked

def seedsRootpmmppmmpp : List (Seed × ℚ) := [
   (.floor (0,1,3) false,(528203/1000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.floor (0,1,7) false,(798114733/7812500000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.ancestor ⟨23,true,(78889/500000)⟩ 0,(78889/500000)),
   (.floor (0,2,4) true,(104617/250000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.floor (0,3,4) true,(2828809313/12500000000)),
   (.cost (0,3,5) true [],(93/1000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (0,5,8) false [],(93/1000)),
   (.cost (0,6,7) true [5],(279/1000)),
   (.ancestor ⟨69,true,(171651/500000)⟩ 1,(171651/500000)),
   (.ancestor ⟨78,true,(81/250)⟩ 2,(81/250)),
   (.ancestor ⟨89,true,(428087/1000000)⟩ 3,(428087/1000000)),
   (.floor (1,2,3) true,(390831989883/1000000000000)),
   (.floor (1,2,4) true,(1183193469/3125000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,6) true [],(93/1000)),
   (.cost (1,2,7) true [],(93/1000)),
   (.floor (1,3,4) true,(15030046647/125000000000)),
   (.ancestor ⟨135,true,(148193/1000000)⟩ 4,(148193/1000000)),
   (.ancestor ⟨138,true,(37697/250000)⟩ 5,(37697/250000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 6,(60101/500000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.ancestor ⟨148,true,(218287/1000000)⟩ 7,(218287/1000000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.cost (1,6,8) true [],(93/1000)),
   (.cost (1,6,9) true [7],(279/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,7) true [6],(279/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,3,9) true [6],(279/1000)),
   (.ancestor ⟨248,true,(60101/500000)⟩ 8,(60101/500000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,5,8) false [6],(279/1000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (2,7,8) false [6],(279/1000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.cost (2,8,9) true [6],(279/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,7) false [],(93/1000)),
   (.ancestor ⟨359,true,(189701/1000000)⟩ 9,(189701/1000000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.ancestor ⟨389,true,(119711/1000000)⟩ 10,(119711/1000000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.ancestor ⟨489,true,(59437/500000)⟩ 11,(59437/500000)),
   (.cost (5,6,8) true [],(93/1000)),
   (.cost (5,7,8) false [],(93/1000)),
   (.cost (6,7,9) false [],(93/1000)),
   (.cost (6,8,9) true [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.cap (0,1,8) false .box,(10997/12500)),
   (.cap (0,1,9) false .box,(2504357807/6250000000)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,8) true .sideBase,(21/50)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,3,4) true .box,(26911829/31250000)),
   (.cap (0,7,8) false .box,(3289676943/3906250000)),
   (.cap (0,8,9) true .box,(98882127321/100000000000)),
   (.cap (1,2,3) true .box,(219939895383/250000000000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.cap (1,2,8) true .box,(12006155439/15625000000)),
   (.cap (1,2,9) true .box,(655493076669/1000000000000)),
   (.cap (1,3,9) true .box,(271470765393/500000000000)),
   (.cap (1,4,6) false .box,(222143043/312500000)),
   (.cap (1,5,9) true .box,(465539508299/1000000000000)),
   (.cap (1,6,8) true .box,(9013505411/15625000000)),
   (.cap (1,6,9) true .box,(559115865671/1000000000000)),
   (.cap (1,8,9) true .box,(166052185937/250000000000)),
   (.cap (2,3,7) true .box,(707539070739/1000000000000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000)),
   (.cap (2,4,8) false .box,(2380174299/3906250000)),
   (.cap (2,5,8) false .box,(525853240557/1000000000000)),
   (.cap (2,8,9) true .box,(3021290301/3906250000)),
   (.ancestor ⟨369,false,(167671/250000)⟩ 12,(167671/250000))]

def ancestorsRootpmmppmmpp : Array Endpoint := #[
   recordAt recordsGlobalFinal 144,
   recordAt recordsRootpmmppmmp 25,
   recordAt recordsRootpmmppmmp 26,
   recordAt recordsGlobalFinal 121,
   recordAt recordsGlobalFinal 128,
   recordAt recordsGlobalFinal 126,
   recordAt recordsGlobalFinal 137,
   recordAt recordsGlobalFinal 129,
   recordAt recordsGlobalFinal 136,
   recordAt recordsGlobalFinal 122,
   recordAt recordsGlobalFinal 138,
   recordAt recordsGlobalFinal 140,
   recordAt recordsRootpmmppmmp 22]

theorem seedsRootpmmppmmpp_checked :
    (seedsRootpmmppmmpp.all (fun (b,v) => b.check inputRootpmmppmmpp tableRootpmmppmmpp ancestorsRootpmmppmmpp v)) = true := by decide +kernel

theorem ancestorsRootpmmppmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmpp) : RecordsHold A ancestorsRootpmmppmmpp := by
  intro i hi
  have h : i < 13 := hi
  interval_cases i
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmpp) (by decide +kernel) hp)) 144
  · exact S.area_record (recordsRootpmmppmmp_sound S (scope_sound (earlier := pathRootpmmppmmp) (later := pathRootpmmppmmpp) (by decide +kernel) hp)) 25
  · exact S.area_record (recordsRootpmmppmmp_sound S (scope_sound (earlier := pathRootpmmppmmp) (later := pathRootpmmppmmpp) (by decide +kernel) hp)) 26
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmpp) (by decide +kernel) hp)) 121
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmpp) (by decide +kernel) hp)) 128
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmpp) (by decide +kernel) hp)) 126
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmpp) (by decide +kernel) hp)) 137
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmpp) (by decide +kernel) hp)) 129
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmpp) (by decide +kernel) hp)) 136
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmpp) (by decide +kernel) hp)) 122
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmpp) (by decide +kernel) hp)) 138
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmpp) (by decide +kernel) hp)) 140
  · exact S.area_record (recordsRootpmmppmmp_sound S (scope_sound (earlier := pathRootpmmppmmp) (later := pathRootpmmppmmpp) (by decide +kernel) hp)) 22

def stepsRootpmmppmmpp : List AreaStep := [
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,5,8⟩)) [37,19,39,18,69],⟨245,true,(152023/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 9 2 5 6 8)) [38,50,53,36,41,48,80],⟨369,true,(104063/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [33,42,84],⟨239,true,(290063/1000000)⟩⟩,
   ⟨.support (.pentagon (0,4,3,8,2) false) [5,62],⟨48,true,(123331/500000)⟩⟩,
   ⟨.support (.pentagon (9,6,2,5,1) false) [30,73],⟨569,true,(76017/500000)⟩⟩,
   ⟨.support (.pentagon (1,9,3,8,6) false) [30,74],⟨189,true,(121673/1000000)⟩⟩,
   ⟨.support (.pentagon (2,7,9,4,8) false) [43,79],⟨247,true,(5641/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,4,false⟩) [57,19,6,1,8,22,32],⟨345,true,(133027/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,4,8,true⟩) [57,19,6,1,86,27,37],⟨458,true,(18399/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [57,19,6,1,13,28,40],⟨567,true,(115357/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,8,9,false⟩) [57,19,6,1,16,88,45],⟨589,true,(35483/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),5,1,9,false⟩) [58,23,9,1,60,71],⟨159,false,(461587/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,7),5,2,3,true⟩) [65,54,12,11,61,77,35],⟨235,false,(16767/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,3,true⟩) [68,89,26,21,58,4,64],⟨37,false,(768077/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,3,9,false⟩) [69,41,29,20,25,85,50],⟨369,true,(35097/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,0,2,true⟩) [70,44,31,21,57,63],⟨27,false,(46229/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,0,8,true⟩) [70,44,31,21,59,7,66],⟨78,false,(409931/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,3,4,false⟩) [70,44,31,21,22,32,46],⟨347,true,(50387/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,8,true⟩) [70,44,31,21,27,37,52],⟨478,true,(66583/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [72,51,28,26,19,83,38],⟨257,true,(100721/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,3,8,true⟩) [75,55,31,28,24,49,50],⟨378,true,(21411/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [78,97,42,33,67,25],⟨136,false,(675701/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,1,3,true⟩) [80,53,41,38,17,23,24],⟨136,true,(191563/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,7,false⟩) [80,53,41,38,34,47,103],⟨367,true,(6419/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [80,53,41,38,85,48,50],⟨369,true,(20277/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),6,1,8,false⟩) [81,56,42,41,69,88],⟨168,false,(28449/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [102,6,11],⟨27,true,(286721/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [11,10,92],⟨67,true,(301357/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [33,40,106],⟨237,true,(15719/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [33,42,107],⟨239,true,(43527/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 5 6 8 9)) [53,112,93,33,87,35,95],⟨689,true,(5873/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [41,42,113],⟨289,true,(8749/31250)⟩⟩,
   ⟨.support (.pentagon (9,6,2,5,1) false) [30,94],⟨569,true,(19139/125000)⟩⟩,
   ⟨.support (.pentagon (1,9,3,8,6) false) [30,108],⟨189,true,(123823/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [57,19,6,1,110,28,40],⟨567,true,(23609/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,8,9,false⟩) [57,19,6,1,16,116,114],⟨589,true,(35833/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,7),5,2,3,true⟩) [99,54,12,11,61,77,35],⟨235,false,(333939/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,7,false⟩) [80,53,41,38,111,47,103],⟨367,true,(134637/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [80,53,41,38,112,48,50],⟨369,true,(172501/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),6,1,8,false⟩) [81,113,42,41,69,116],⟨168,false,(284361/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [11,10,117],⟨67,true,(60809/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [33,40,120],⟨237,true,(320637/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [33,42,121],⟨239,true,(358501/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 5 6 8 9)) [53,125,118,33,115,35,119],⟨689,true,(24047/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [41,42,126],⟨289,true,(70547/250000)⟩⟩,
   ⟨.support (.pentagon (1,9,3,8,6) false) [30,122],⟨189,true,(61947/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [57,19,6,1,123,28,40],⟨567,true,(3699/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,8,9,false⟩) [57,19,6,1,16,128,127],⟨589,true,(89743/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,7,false⟩) [77,120,40,33,98,96],⟨67,false,(330857/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,7,false⟩) [80,53,41,38,124,47,103],⟨367,true,(2121/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [80,53,41,38,125,48,50],⟨369,true,(2179/12500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),6,1,8,false⟩) [81,126,42,41,69,128],⟨168,false,(568713/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [11,10,129],⟨67,true,(19023/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [33,40,132],⟨237,true,(20109/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [33,42,133],⟨239,true,(1126/3125)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 5 6 8 9)) [53,137,130,33,115,35,119],⟨689,true,(48243/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [41,42,138],⟨289,true,(141243/500000)⟩⟩,
   ⟨.support (.pentagon (1,9,3,8,6) false) [30,134],⟨189,true,(15487/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [57,19,6,1,135,28,40],⟨567,true,(59203/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,8,9,false⟩) [57,19,6,1,16,140,139],⟨589,true,(179523/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,1,9,true⟩) [131,141,11,10,3,30,31],⟨159,true,(119141/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,5,false⟩) [78,133,42,33,19,23,143],⟨156,true,(101829/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,7,false⟩) [80,53,41,38,136,47,103],⟨367,true,(6797/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [80,53,41,38,137,48,50],⟨369,true,(87321/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [11,10,141],⟨67,true,(152203/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [33,40,145],⟨237,true,(16097/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [33,42,146],⟨239,true,(180321/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 5 6 8 9)) [53,149,142,33,115,35,119],⟨689,true,(12067/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [41,42,150],⟨289,true,(35317/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [57,19,6,1,147,28,40],⟨567,true,(118411/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,8,9,false⟩) [57,19,6,1,16,140,151],⟨589,true,(179529/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,7,false⟩) [77,145,40,33,98,96],⟨67,false,(661661/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,7,false⟩) [80,53,41,38,148,47,103],⟨367,true,(67987/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [80,53,41,38,149,48,50],⟨369,true,(174699/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [11,10,152],⟨67,true,(304411/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [33,40,155],⟨237,true,(160987/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [33,42,156],⟨239,true,(360699/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 5 6 8 9)) [53,159,153,33,115,35,119],⟨689,true,(19309/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [41,42,160],⟨289,true,(56509/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [57,19,6,1,157,28,40],⟨567,true,(29603/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,8,9,false⟩) [57,19,6,1,16,140,161],⟨589,true,(17953/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,1,9,true⟩) [154,162,11,10,3,30,31],⟨159,true,(119143/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,7,false⟩) [80,53,41,38,158,47,103],⟨367,true,(6799/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [80,53,41,38,159,48,50],⟨369,true,(174709/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [11,10,162],⟨67,true,(76103/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [33,40,165],⟨237,true,(16099/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [33,42,166],⟨239,true,(360709/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,7,false⟩) [80,53,41,38,168,47,103],⟨367,true,(67991/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [80,53,41,38,169,48,50],⟨369,true,(17471/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [33,40,170],⟨237,true,(160991/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [33,42,171],⟨239,true,(36071/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [80,53,41,38,173,48,50],⟨369,true,(174711/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [33,42,174],⟨239,true,(360711/1000000)⟩⟩]

def recordsRootpmmppmmpp : Array Endpoint := recordsThrough seedsRootpmmppmmpp stepsRootpmmppmmpp 93

theorem recordsRootpmmppmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmpp) : RecordsHold A recordsRootpmmppmmpp := by
  have hsigns := signsRootpmmppmmpp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmppmmpp_sound S hp) (ancestorsRootpmmppmmpp_sound S hp) seedsRootpmmppmmpp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmppmmpp stepsRootpmmppmmpp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpmmppmmpp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpmmppmmpp stepsRootpmmppmmpp 48) :=
    S.run_area hsigns h0 (ss := (stepsRootpmmppmmpp.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootpmmppmmpp stepsRootpmmppmmpp 72) :=
    S.run_area hsigns h1 (ss := (stepsRootpmmppmmpp.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootpmmppmmpp stepsRootpmmppmmpp 93) :=
    S.run_area hsigns h2 (ss := (stepsRootpmmppmmpp.drop 72).take 21) (by decide +kernel)
  exact h3

def factorsRootpmmppmmpp : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(0,3,7),5,0,1,true⟩,96,47,11,9,0,0,2⟩,[((-93/1000),[0]),((768077/1000000),[0,4]),((-93/1000),[0,8])]⟩,
   ⟨.endpoint (2,7,9) false 44,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (0,3,5) true 9,[((-93/1000),[]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (0,6,7) true 167,[((-76103/250000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.supportEnvelope ⟨.quad (9,1,6,8) [7] true (.standard 0),(1,8,9),(1,6,9),(6,8,9),true,true,true,(2697/5000),76,30⟩,[((-46328559876423/250000000000000),[]),((-166052185937/250000000000),[0,6]),((651/2500),[0,10]),((100952185937/250000000000),[0,12]),((2697/5000),[6,11]),((31202185937/250000000000),[6,13]),((-2697/5000),[7,10]),((-31202185937/250000000000),[7,12]),((279/1000),[10,13]),((-279/1000),[11,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (2,8,9,7) [6] true (.standard 0),(2,7,8),(2,8,9),(2,7,9),false,true,false,(2697/5000),43,81⟩,[((-842939993979/3906250000000),[]),((-3021290301/3906250000),[1,9]),((2004102801/3906250000),[1,11]),((651/2500),[1,13]),((-914259051/3906250000),[8,11]),((-2697/5000),[8,13]),((914259051/3906250000),[9,10]),((2697/5000),[9,12]),((279/1000),[10,13]),((-279/1000),[11,12])]⟩]

def polynomialsRootpmmppmmpp : List Polynomial := factorsRootpmmppmmpp.map PhysicalFactor.polynomial

theorem factorsRootpmmppmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmpp) : ∀ p ∈ polynomialsRootpmmppmmpp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmppmmpp_sound S hp) (signsRootpmmppmmpp_sound S hp) (recordsRootpmmppmmpp_sound S hp)
  decide +kernel

def midRootpmmppmmpp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((140369/1000000),(617011/1000000)),((145217/1000000),(599997/1000000)),((26827/62500),(171459/200000)),((37733/200000),(1199/2000)),((3022/15625),(315207/500000)),((73601/200000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootpmmppmmpp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((144499/1000000),(617011/1000000)),((146753/1000000),(599997/1000000)),((26827/62500),(171459/200000)),((37733/200000),(147351/250000)),((3022/15625),(120461/200000)),((397647/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsRootpmmppmmpp : List Cut := [
   ⟨3,9,true,(397647/1000000)⟩,
   ⟨1,8,false,(308923/500000)⟩,
   ⟨4,7,false,(147351/250000)⟩,
   ⟨5,8,false,(120461/200000)⟩,
   ⟨0,4,true,(144499/1000000)⟩,
   ⟨2,5,true,(146753/1000000)⟩]

theorem midRootpmmppmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmpp) : midRootpmmppmmpp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmppmmpp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmppmmpp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmpp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmpp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmpp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmpp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmpp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmpp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmpp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmpp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmpp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmpp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmpp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmpp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmpp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmpp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmpp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmpp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmpp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmpp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmpp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmpp) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmppmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmpp) : boxRootpmmppmmpp.Holds x := by
  have hb := midRootpmmppmmpp_sound S hp
  have hf := factorsRootpmmppmmpp_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((144499/1000000),(617011/1000000)),((146753/1000000),(599997/1000000)),((26827/62500),(171459/200000)),((37733/200000),(147351/250000)),((3022/15625),(120461/200000)),((397647/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmppmmpp.drop 0).take 6) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
