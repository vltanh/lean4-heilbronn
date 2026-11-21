module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmmmmp

/-! Exact signed and affine deductions for rootppmmmmpp. -/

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

def pathRootppmmmmpp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) false,Bracket.fact (1,6,8) false,Bracket.fact (4,6,7) false,Bracket.fact (1,6,7) true,Bracket.fact (2,6,7) true]

def inputRootppmmmmpp : Box := [((95379/125000),(10997/12500)),((100129/200000),(879439/1000000)),((95379/125000),(879759/1000000)),((62271/125000),(10993/12500)),((10571/100000),(99871/200000)),((105749/1000000),(1161/6250)),((169933/500000),(183727/250000)),((108549/500000),(15019/25000)),((257997/1000000),(144257/200000)),((24347/62500),(19669/25000)),((356243/500000),1),((105749/1000000),(1161/6250)),((10571/100000),(133277/500000)),((179453/200000),1)]

theorem inputRootppmmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmpp) : inputRootppmmmmpp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppmmmmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmpp) (by decide +kernel) hp))) (boxRootppmmmmp_sound S (scope_sound (earlier := pathRootppmmmmp) (later := pathRootppmmmmpp) (by decide +kernel) hp))
  exact b₀

def traceRootppmmmmpp : List SignStep := [
   .box (0,4,5) false (18017117/312500000),
   .box (0,5,7) true (145009937/1562500000),
   .box (0,5,8) false (8707751393/500000000000),
   .box (0,5,9) true (-4533481211/100000000000),
   .box (0,6,8) false (-4540693887/250000000000),
   .box (0,6,9) true (-2896297709/20000000000),
   .box (0,7,8) false (-140199653/976562500),
   .box (0,7,9) true (-4355530633/200000000000),
   .box (1,3,5) false (-72159/125000),
   .box (1,3,6) false (-5071/31250),
   .box (1,4,5) false (-19539270311/62500000000),
   .box (1,5,7) true (821723723/12500000000),
   .box (1,5,8) true (-83080665727/1000000000000),
   .box (2,3,5) true (-2151624127/40000000000),
   .box (2,4,5) true (-5186703/6250000000),
   .box (2,5,6) false (1479312531/50000000000),
   .box (2,5,7) false (55714713/1250000000),
   .box (2,5,9) false (57764523/800000000),
   .box (3,5,9) false (-490600919597/1000000000000),
   .box (3,6,9) false (-38650460937/250000000000),
   .box (3,7,9) false (-647721499/40000000000),
   .box (4,5,8) true (-80090814473/500000000000),
   .box (5,6,8) false (6081775101/1000000000000),
   .box (5,7,8) false (-12061548907/500000000000),
   .box (5,8,9) true (-6007392103/50000000000),
   .extreme 4 9 true ⟨(2,5,6),[],9,Bracket.fact (5,6,9) true⟩,
   .extreme 9 1 true ⟨(2,5,6),[],1,Bracket.fact (5,6,1) true⟩,
   .extreme 4 9 true ⟨(2,5,7),[],9,Bracket.fact (5,7,9) true⟩,
   .line ⟨6,7,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨1,0,6,7,8⟩ (Bracket.fact (1,7,8) false),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨6,1,2,3,7⟩ (Bracket.fact (6,3,7) true)]

def tableRootppmmmmpp : List SFact := conclusions (initial ++ pathRootppmmmmpp) traceRootppmmmmpp

theorem signsRootppmmmmpp_checked :
    replaySigns inputRootppmmmmpp (initial ++ pathRootppmmmmpp) traceRootppmmmmpp = some tableRootppmmmmpp := by decide +kernel

theorem signsRootppmmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmpp) : AllHold (SFact.Holds V) tableRootppmmmmpp :=
  S.stage_signs hp (inputRootppmmmmpp_sound S hp) signsRootppmmmmpp_checked

def seedsRootppmmmmpp : List (Seed × ℚ) := [
   (.floor (0,1,2) false,(9550203891/25000000000)),
   (.floor (0,1,3) false,(95379/125000)),
   (.floor (0,1,8) false,(33978101097/62500000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,3) true,(9550203891/25000000000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,7) true [5],(279/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,4,5) false [],(93/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (0,5,8) false [],(93/1000)),
   (.floor (0,8,9) true,(2359094719/4000000000)),
   (.floor (1,2,3) true,(95379/125000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨126,true,(30227/250000)⟩ 0,(30227/250000)),
   (.floor (1,3,4) true,(15030062271/125000000000)),
   (.cost (1,3,5) false [6,7],(347/500)),
   (.cost (1,3,6) false [7],(279/1000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.cost (1,3,8) false [6,7],(347/500)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 1,(60101/500000)),
   (.cost (1,4,6) false [7],(279/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.cost (1,6,8) false [],(93/1000)),
   (.cost (1,6,9) true [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,5,7) false [],(93/1000)),
   (.cost (2,5,8) false [],(93/1000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,7,8) false [],(93/1000)),
   (.cost (2,7,9) true [],(93/1000)),
   (.floor (3,4,5) true,(28773314977/200000000000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) false [],(93/1000)),
   (.cost (3,5,7) false [6],(279/1000)),
   (.cost (3,5,9) false [6,7],(347/500)),
   (.cost (3,6,7) false [],(93/1000)),
   (.ancestor ⟨368,true,(70421/500000)⟩ 2,(70421/500000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.cap (0,1,8) false .box,(10997/12500)),
   (.cap (0,2,6) true .box,(13208294341/25000000000)),
   (.cap (0,2,7) true .box,(17297685691/25000000000)),
   (.cap (0,2,8) true .box,(1021028679/6250000000)),
   (.cap (0,3,8) false .box,(77401/100000)),
   (.cap (0,7,8) false .box,(759477075247/1000000000000)),
   (.cap (1,2,3) true .box,(175951899871/200000000000)),
   (.cap (1,2,8) true .box,(53231237/100000000)),
   (.cap (1,3,4) true .box,(29621/125000)),
   (.cap (1,3,5) false .box,(77401089429/100000000000)),
   (.cap (1,3,8) false .box,(387005143757/500000000000)),
   (.cap (1,3,9) true .box,(29621/125000)),
   (.cap (1,4,5) false .box,(578702093/781250000)),
   (.cap (2,3,5) true .box,(703090462671/1000000000000)),
   (.cap (2,3,7) true .box,(320785882419/500000000000)),
   (.cap (2,6,8) false .box,(8246470421/25000000000)),
   (.cap (3,4,6) true .box,(537997231/1250000000)),
   (.cap (3,4,9) true .box,(1223343639/6250000000)),
   (.cap (3,5,7) false .box,(21110330307/40000000000)),
   (.cap (3,5,9) false .box,(79971972679/100000000000))]

def ancestorsRootppmmmmpp : Array Endpoint := #[
   recordAt recordsRootppmmmmp 40,
   recordAt recordsGlobalFinal 137,
   recordAt recordsRootppmmmmp 42]

theorem seedsRootppmmmmpp_checked :
    (seedsRootppmmmmpp.all (fun (b,v) => b.check inputRootppmmmmpp tableRootppmmmmpp ancestorsRootppmmmmpp v)) = true := by decide +kernel

theorem ancestorsRootppmmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmpp) : RecordsHold A ancestorsRootppmmmmpp := by
  intro i hi
  have h : i < 3 := hi
  interval_cases i
  · exact S.area_record (recordsRootppmmmmp_sound S (scope_sound (earlier := pathRootppmmmmp) (later := pathRootppmmmmpp) (by decide +kernel) hp)) 40
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmpp) (by decide +kernel) hp)) 137
  · exact S.area_record (recordsRootppmmmmp_sound S (scope_sound (earlier := pathRootppmmmmp) (later := pathRootppmmmmpp) (by decide +kernel) hp)) 42

def stepsRootppmmmmpp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [49,5,9],⟨257,false,(126477/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,8) 6)) [57,44,24],⟨136,false,(540169/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,9⟩)) [12,3,20,0,46],⟨129,true,(66427/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,6,7⟩)) [12,23,14,18,68],⟨127,true,(76093/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,6,7,8⟩)) [18,24,19,23,68],⟨178,true,(16937/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,8⟩)) [27,13,31,12,54],⟨235,true,(37389/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [27,1,19,4,53],⟨38,true,(47751/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,5,8⟩)) [27,16,72,19,53],⟨358,true,(9567/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,6,8⟩)) [74,17,40,19,56],⟨368,true,(38089/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,6,9⟩)) [42,17,40,20,56],⟨369,true,(264601/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,7,9⟩)) [41,20,42,18,56],⟨379,true,(63357/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,3⟩)) [27,2,19,7,51],⟨128,true,(148707/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [28,22,39,69,58],⟨249,true,(64901/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 8 1 2 3 5)) [12,10,16,7,13,73,47],⟨235,true,(97203/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 1 3 5 6)) [16,32,40,70,17,30,61],⟨156,true,(163103/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 3 5 6 9)) [40,35,76,30,42,32,61],⟨569,true,(38109/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 6 7)) [32,16,23,80,70,40,65],⟨126,true,(18337/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 5)) [80,23,16,32,13,43,53],⟨567,true,(20749/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 3 5)) [80,24,16,33,13,75,53],⟨568,true,(110019/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 5)) [80,26,16,35,13,77,53],⟨579,true,(107309/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [40,56,81],⟨136,false,(129477/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [18,57,71],⟨378,false,(109103/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,7))) [40,43,84],⟨357,true,(57949/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,9))) [66,40,82],⟨369,false,(138571/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [56,89,18],⟨157,false,(195633/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,6,7⟩)) [12,23,83,18,87],⟨127,true,(21243/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,6,7,8⟩)) [18,24,19,23,87],⟨178,true,(3533/25000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,5,8⟩)) [27,16,80,19,53],⟨358,true,(1417/6250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,6,8⟩)) [94,17,40,19,56],⟨368,true,(165109/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,3,6,7,9⟩)) [42,84,40,86,65],⟨569,true,(155333/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,1,3,5,6⟩)) [89,23,18,84,91],⟨367,true,(11691/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 3 5 6 9)) [40,26,96,18,42,23,90],⟨157,true,(39527/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 6 7)) [32,16,23,80,92,40,65],⟨126,true,(186499/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 1 3 7 8)) [18,85,93,40,19,84,88],⟨156,true,(10927/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 5)) [80,23,16,32,13,97,53],⟨567,true,(519/5000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 3 5)) [80,24,16,33,13,95,53],⟨568,true,(111367/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [40,56,100],⟨136,false,(506179/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [18,56,98],⟨357,false,(522903/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [97,18,23],⟨136,true,(34941/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [18,57,93],⟨378,false,(539691/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,7))) [40,97,101],⟨357,true,(36291/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [56,107,18],⟨157,false,(390683/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,5,6⟩)) [13,105,99,16,53],⟨156,true,(176669/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,6,7⟩)) [12,23,99,18,103],⟨127,true,(21807/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,5,6,7⟩)) [18,109,16,23,103],⟨157,true,(159967/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,6,7,8⟩)) [18,24,19,23,103],⟨178,true,(28919/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,6,8⟩)) [94,105,40,19,56],⟨368,true,(10329/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,1,3,5,6⟩)) [107,23,18,101,108],⟨367,true,(4691/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 6 7)) [32,16,23,80,110,40,104],⟨126,true,(189033/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 1 3 7 8)) [18,102,112,40,19,101,106],⟨156,true,(88793/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 5)) [80,23,16,32,13,114,53],⟨567,true,(103831/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 3 5)) [80,24,16,33,13,113,53],⟨568,true,(13923/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [40,56,116],⟨136,false,(20137/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [18,56,111],⟨357,false,(130261/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [114,18,23],⟨136,true,(13991/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [18,57,112],⟨378,false,(16763/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,7))) [40,114,117],⟨357,true,(290651/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [56,123,18],⟨157,false,(9759/25000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,5,6⟩)) [13,121,115,16,53],⟨156,true,(178699/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,6,7⟩)) [12,23,115,18,119],⟨127,true,(175879/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,5,6,7⟩)) [18,125,16,23,119],⟨157,true,(161217/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,6,7,8⟩)) [18,24,19,23,119],⟨178,true,(72693/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,1,3,5,6⟩)) [123,23,18,117,124],⟨367,true,(46991/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 6 7)) [32,16,23,80,126,40,120],⟨126,true,(189961/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 1 3 7 8)) [18,118,128,40,19,117,122],⟨156,true,(3577/20000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 5)) [80,23,16,32,13,129,53],⟨567,true,(12981/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [40,56,131],⟨136,false,(502161/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [18,56,127],⟨357,false,(259897/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [129,18,23],⟨136,true,(139991/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,7))) [40,129,132],⟨357,true,(29083/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [56,136,18],⟨157,false,(390181/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,5,6⟩)) [13,135,130,16,53],⟨156,true,(22431/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,6,7⟩)) [12,23,130,18,133],⟨127,true,(176493/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,5,6,7⟩)) [18,138,16,23,133],⟨157,true,(80881/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,1,3,5,6⟩)) [136,23,18,132,137],⟨367,true,(94071/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 6 7)) [32,16,23,80,139,40,134],⟨126,true,(2977/15625)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 5)) [80,23,16,32,13,141,53],⟨567,true,(51929/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [40,56,138],⟨136,false,(501563/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [18,56,140],⟨357,false,(519249/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [141,18,23],⟨136,true,(280071/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,7))) [40,141,143],⟨357,true,(290929/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [56,147,18],⟨157,false,(195041/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,5,6⟩)) [13,146,142,16,53],⟨156,true,(2811/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,6,7⟩)) [12,23,142,18,144],⟨127,true,(176809/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,5,6,7⟩)) [18,149,16,23,144],⟨157,true,(162039/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,1,3,5,6⟩)) [147,23,18,143,148],⟨367,true,(94121/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 6 7)) [32,16,23,80,150,40,145],⟨126,true,(38157/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 5)) [80,23,16,32,13,152,53],⟨567,true,(103863/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [40,56,149],⟨136,false,(501107/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [18,56,151],⟨357,false,(129743/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [152,18,23],⟨136,true,(280121/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,7))) [40,152,154],⟨357,true,(36373/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [56,158,18],⟨157,false,(390027/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,5,6⟩)) [13,157,153,16,53],⟨156,true,(11257/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,6,7⟩)) [12,23,153,18,155],⟨127,true,(88509/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,5,6,7⟩)) [18,160,16,23,155],⟨157,true,(6489/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,1,3,5,6⟩)) [158,23,18,154,159],⟨367,true,(94149/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 6 7)) [32,16,23,80,161,40,156],⟨126,true,(47731/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 5)) [80,23,16,32,13,163,53],⟨567,true,(51933/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [40,56,160],⟨136,false,(500899/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [18,56,162],⟨357,false,(259393/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [163,18,23],⟨136,true,(280149/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,7))) [40,163,165],⟨357,true,(58203/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [56,40,168],⟨156,false,(200431/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,5,6⟩)) [13,168,164,16,53],⟨156,true,(7209/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,6,7⟩)) [12,23,164,18,166],⟨127,true,(177117/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,5,6,7⟩)) [18,171,16,23,166],⟨157,true,(81157/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,7,9⟩)) [169,20,42,18,56],⟨379,true,(6429/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,3,5,7⟩)) [40,23,168,165,170],⟨367,true,(23541/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 6 7)) [32,16,23,80,172,40,167],⟨126,true,(19101/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 5)) [80,23,16,32,13,175,53],⟨567,true,(25967/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [0,174,4,26,1,35,53],⟨79,true,(88437/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [40,56,171],⟨136,false,(250393/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [18,56,173],⟨357,false,(518697/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [175,18,23],⟨136,true,(70041/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [56,40,181],⟨156,false,(400847/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,5,7,8,9⟩)) [178,10,11,9,52],⟨59,true,(46939/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,5,6⟩)) [13,181,176,16,53],⟨156,true,(90147/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,6,7⟩)) [12,23,176,18,179],⟨127,true,(177173/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,5,6,7⟩)) [18,184,16,23,179],⟨157,true,(162363/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,3,5,7⟩)) [40,23,181,177,182],⟨367,true,(94173/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 6 7)) [32,16,23,80,185,40,180],⟨126,true,(191053/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 5)) [80,23,16,32,13,187,53],⟨567,true,(103869/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [40,56,184],⟨136,false,(500717/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [18,56,186],⟨357,false,(64831/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [187,18,23],⟨136,true,(280173/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [56,40,192],⟨156,false,(200419/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,5,6⟩)) [13,192,188,16,53],⟨156,true,(180329/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,6,7⟩)) [12,23,188,18,190],⟨127,true,(35441/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,5,6,7⟩)) [18,194,16,23,190],⟨157,true,(20299/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,6,8⟩)) [94,192,40,19,56],⟨368,true,(165453/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,3,5,7⟩)) [40,23,192,189,193],⟨367,true,(47089/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 6 7)) [32,16,23,80,195,40,191],⟨126,true,(191077/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 3 5)) [80,24,16,33,13,197,53],⟨568,true,(27851/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [40,56,194],⟨136,false,(250341/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [18,56,196],⟨357,false,(518619/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [198,18,23],⟨136,true,(140089/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [56,40,203],⟨156,false,(400833/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,5,6⟩)) [13,203,199,16,53],⟨156,true,(180349/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,6,7⟩)) [12,23,199,18,201],⟨127,true,(88611/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,5,6,7⟩)) [18,205,16,23,201],⟨157,true,(162407/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,3,5,7⟩)) [40,23,203,189,204],⟨367,true,(4709/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 6 7)) [32,16,23,80,206,40,202],⟨126,true,(19109/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [40,56,205],⟨136,false,(250331/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [18,56,207],⟨357,false,(129651/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [208,18,23],⟨136,true,(14009/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [56,40,212],⟨156,false,(400831/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,5,6⟩)) [13,212,209,16,53],⟨156,true,(180359/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,6,7⟩)) [12,23,209,18,210],⟨127,true,(11077/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,5,6,7⟩)) [18,214,16,23,210],⟨157,true,(32483/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,3,5,7⟩)) [40,23,212,189,213],⟨367,true,(94181/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 6 7)) [32,16,23,80,215,40,211],⟨126,true,(95549/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [40,56,214],⟨136,false,(125163/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [18,56,216],⟨357,false,(129649/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [217,18,23],⟨136,true,(280181/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [56,40,221],⟨156,false,(40083/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,5,6⟩)) [13,221,218,16,53],⟨156,true,(90183/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,6,7⟩)) [12,23,218,18,219],⟨127,true,(177237/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,5,6,7⟩)) [18,223,16,23,219],⟨157,true,(8121/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,5,6⟩)) [80,221,40,12,56],⟨236,true,(162053/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,3,5,7⟩)) [40,23,221,189,222],⟨367,true,(47091/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 6 7)) [32,16,23,80,224,40,220],⟨126,true,(95551/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 5)) [80,23,16,32,13,227,53],⟨567,true,(10387/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,7))) [53,224,18],⟨237,false,(609523/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [40,56,223],⟨136,false,(100129/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [18,56,225],⟨357,false,(518591/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [227,18,23],⟨136,true,(140091/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,7))) [40,227,229],⟨357,true,(72763/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [56,40,233],⟨156,false,(400829/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,5,6⟩)) [13,233,228,16,53],⟨156,true,(180369/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,6,7⟩)) [12,23,228,18,231],⟨127,true,(4431/25000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,5,6,7⟩)) [18,236,16,23,231],⟨157,true,(162423/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [28,32,226,35,230],⟨269,true,(26123/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,6,8⟩)) [94,233,40,19,56],⟨368,true,(10341/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,3,5,7⟩)) [40,23,233,229,235],⟨367,true,(94183/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 6 7)) [32,16,23,80,237,40,232],⟨126,true,(2986/15625)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 1 2 3 8)) [27,238,19,30,78,234,53],⟨578,true,(13973/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 3)) [0,241,4,23,1,32,53],⟨67,true,(161939/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 2 3)) [0,240,4,24,1,33,53],⟨68,true,(192887/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,8))) [9,10,243],⟨78,true,(32573/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,7))) [53,237,18],⟨237,false,(7619/12500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [40,56,236],⟨136,false,(250321/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [18,56,238],⟨357,false,(129647/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [241,18,23],⟨136,true,(280183/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [56,40,250],⟨156,false,(100207/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,5,6⟩)) [13,250,242,16,53],⟨156,true,(180371/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,6,7⟩)) [12,23,242,18,248],⟨127,true,(177241/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,5,6,7⟩)) [18,252,16,23,248],⟨157,true,(20303/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,6,7,8⟩)) [18,24,19,23,248],⟨178,true,(73097/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,6,9⟩)) [42,250,40,20,56],⟨369,true,(132831/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,3,5,7⟩)) [40,23,250,229,251],⟨367,true,(11773/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 3 5 6 9)) [40,35,256,30,42,32,247],⟨569,true,(80307/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 6 7)) [32,16,23,80,253,40,249],⟨126,true,(38221/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [40,56,252],⟨136,false,(3129/6250)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [18,56,254],⟨357,false,(518587/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [257,18,23],⟨136,true,(35023/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [257,260,23],⟨137,false,(19591/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [18,260,23],⟨367,false,(3933/12500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [18,57,255],⟨378,false,(534817/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [226,32,257],⟨237,true,(349237/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,7))) [40,257,229],⟨357,true,(145527/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,9))) [66,40,258],⟨369,false,(273053/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 6)) [53,226,262],⟨126,false,(437523/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [56,40,262],⟨156,false,(400827/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,5,6⟩)) [13,262,259,16,53],⟨156,true,(45093/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,6,7⟩)) [12,23,259,18,260],⟨127,true,(88621/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,5,6,7⟩)) [18,271,16,23,260],⟨157,true,(6497/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,6,9⟩)) [42,262,40,20,56],⟨369,true,(265663/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,7,8⟩)) [267,19,94,18,56],⟨378,true,(18013/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 0 2 1 3 5 6)) [40,0,271,4,262,5,56],⟨26,true,(84293/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 6 7)) [32,16,23,80,272,40,261],⟨126,true,(95553/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 6 7)) [269,261,23,80,272,40,16],⟨267,false,(138567/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 1 3 7 8)) [265,270,18,200,255,40,19],⟨567,false,(27437/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 3 4 5)) [55,279,59,264,36,23,16],⟨467,false,(102559/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,7))) [53,272,18],⟨237,false,(304759/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,7))) [38,55,263],⟨147,false,(28589/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [40,56,271],⟨136,false,(500639/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [18,56,273],⟨357,false,(259293/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [257,283,23],⟨137,false,(62691/200000)⟩⟩]

def recordsRootppmmmmpp : Array Endpoint := recordsThrough seedsRootppmmmmpp stepsRootppmmmmpp 219

private theorem areaRootppmmmmppSlice0 :
    runArea tableRootppmmmmpp (seedRecords seedsRootppmmmmpp) ((stepsRootppmmmmpp.drop 0).take 20) =
      some (recordsThrough seedsRootppmmmmpp stepsRootppmmmmpp 20) := by decide +kernel

private theorem areaRootppmmmmppSlice1 :
    runArea tableRootppmmmmpp (recordsThrough seedsRootppmmmmpp stepsRootppmmmmpp 20) ((stepsRootppmmmmpp.drop 20).take 20) =
      some (recordsThrough seedsRootppmmmmpp stepsRootppmmmmpp 40) := by decide +kernel

private theorem areaRootppmmmmppSlice2 :
    runArea tableRootppmmmmpp (recordsThrough seedsRootppmmmmpp stepsRootppmmmmpp 40) ((stepsRootppmmmmpp.drop 40).take 20) =
      some (recordsThrough seedsRootppmmmmpp stepsRootppmmmmpp 60) := by decide +kernel

private theorem areaRootppmmmmppSlice3 :
    runArea tableRootppmmmmpp (recordsThrough seedsRootppmmmmpp stepsRootppmmmmpp 60) ((stepsRootppmmmmpp.drop 60).take 20) =
      some (recordsThrough seedsRootppmmmmpp stepsRootppmmmmpp 80) := by decide +kernel

private theorem areaRootppmmmmppSlice4 :
    runArea tableRootppmmmmpp (recordsThrough seedsRootppmmmmpp stepsRootppmmmmpp 80) ((stepsRootppmmmmpp.drop 80).take 20) =
      some (recordsThrough seedsRootppmmmmpp stepsRootppmmmmpp 100) := by decide +kernel

private theorem areaRootppmmmmppSlice5 :
    runArea tableRootppmmmmpp (recordsThrough seedsRootppmmmmpp stepsRootppmmmmpp 100) ((stepsRootppmmmmpp.drop 100).take 20) =
      some (recordsThrough seedsRootppmmmmpp stepsRootppmmmmpp 120) := by decide +kernel

private theorem areaRootppmmmmppSlice6 :
    runArea tableRootppmmmmpp (recordsThrough seedsRootppmmmmpp stepsRootppmmmmpp 120) ((stepsRootppmmmmpp.drop 120).take 20) =
      some (recordsThrough seedsRootppmmmmpp stepsRootppmmmmpp 140) := by decide +kernel

private theorem areaRootppmmmmppSlice7 :
    runArea tableRootppmmmmpp (recordsThrough seedsRootppmmmmpp stepsRootppmmmmpp 140) ((stepsRootppmmmmpp.drop 140).take 20) =
      some (recordsThrough seedsRootppmmmmpp stepsRootppmmmmpp 160) := by decide +kernel

private theorem areaRootppmmmmppSlice8 :
    runArea tableRootppmmmmpp (recordsThrough seedsRootppmmmmpp stepsRootppmmmmpp 160) ((stepsRootppmmmmpp.drop 160).take 20) =
      some (recordsThrough seedsRootppmmmmpp stepsRootppmmmmpp 180) := by decide +kernel

private theorem areaRootppmmmmppSlice9 :
    runArea tableRootppmmmmpp (recordsThrough seedsRootppmmmmpp stepsRootppmmmmpp 180) ((stepsRootppmmmmpp.drop 180).take 20) =
      some (recordsThrough seedsRootppmmmmpp stepsRootppmmmmpp 200) := by decide +kernel

private theorem areaRootppmmmmppSlice10 :
    runArea tableRootppmmmmpp (recordsThrough seedsRootppmmmmpp stepsRootppmmmmpp 200) ((stepsRootppmmmmpp.drop 200).take 19) =
      some (recordsThrough seedsRootppmmmmpp stepsRootppmmmmpp 219) := by decide +kernel

theorem recordsRootppmmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmpp) : RecordsHold A recordsRootppmmmmpp := by
  have hsigns := signsRootppmmmmpp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmmmmpp_sound S hp) (ancestorsRootppmmmmpp_sound S hp) seedsRootppmmmmpp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppmmmmpp stepsRootppmmmmpp 20) :=
    S.run_area hsigns hbase areaRootppmmmmppSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootppmmmmpp stepsRootppmmmmpp 40) :=
    S.run_area hsigns h0 areaRootppmmmmppSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootppmmmmpp stepsRootppmmmmpp 60) :=
    S.run_area hsigns h1 areaRootppmmmmppSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootppmmmmpp stepsRootppmmmmpp 80) :=
    S.run_area hsigns h2 areaRootppmmmmppSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootppmmmmpp stepsRootppmmmmpp 100) :=
    S.run_area hsigns h3 areaRootppmmmmppSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootppmmmmpp stepsRootppmmmmpp 120) :=
    S.run_area hsigns h4 areaRootppmmmmppSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootppmmmmpp stepsRootppmmmmpp 140) :=
    S.run_area hsigns h5 areaRootppmmmmppSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootppmmmmpp stepsRootppmmmmpp 160) :=
    S.run_area hsigns h6 areaRootppmmmmppSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootppmmmmpp stepsRootppmmmmpp 180) :=
    S.run_area hsigns h7 areaRootppmmmmppSlice8
  have h9 : RecordsHold A (recordsThrough seedsRootppmmmmpp stepsRootppmmmmpp 200) :=
    S.run_area hsigns h8 areaRootppmmmmppSlice9
  have h10 : RecordsHold A (recordsThrough seedsRootppmmmmpp stepsRootppmmmmpp 219) :=
    S.run_area hsigns h9 areaRootppmmmmppSlice10
  exact h10

def factorsRootppmmmmpp : List PhysicalFactor := [
   ⟨.quadArea (0,2,6,7) false (.original (.scalar 48)) [5] 276 6 244 32,[((-15060327/1000000000),[]),((1983294341/25000000000),[1,9]),((449/1000),[6,9]),((-449/1000),[7,8])]⟩,
   ⟨.quadArea (0,2,6,7) true (.original (.scalar 49)) [5] 276 6 244 32,[((-15060327/1000000000),[]),((17297685691/25000000000),[1,7]),((-449/1000),[1,9]),((449/1000),[6,9]),((-449/1000),[7,8])]⟩,
   ⟨.quadArea (3,9,1,6) true (.original (.scalar 268)) [7] 20 274 262 25,[((-3257139/125000000),[]),((-48553/500000),[0]),((-449/1000),[0,6]),((273053/500000),[0,12]),((-48553/500000),[2,12]),((449/1000),[6,13]),((-449/1000),[7,12]),((48553/500000),[13])]⟩,
   ⟨.quadArea (2,3,7,5) true (.original (.scalar 60)) [6] 266 80 30 267,[((-13534011/500000000),[]),((217630462671/1000000000000),[1,2]),((-217630462671/1000000000000),[1,9]),((24273/50000),[2,4]),((-703090462671/1000000000000),[2,8]),((-24273/50000),[4,9]),((-24273/50000),[5]),((24273/50000),[5,8]),((703090462671/1000000000000),[9])]⟩,
   ⟨.quadArea (7,5,2,3) false (.original (.scalar 67)) [6] 30 267 266 80,[((-13534011/500000000),[]),((24273/50000),[1,2]),((-24273/50000),[1,9]),((639/31250),[2,4]),((-126477/250000),[2,8]),((-639/31250),[4,9]),((-639/31250),[5]),((639/31250),[5,8]),((126477/250000),[9])]⟩,
   ⟨.endpoint (2,6,8) false 62,[((8246470421/25000000000),[]),(1,[1,7]),((-1),[1,11]),(1,[6,11]),((-1),[7,10])]⟩,
   ⟨.endpoint (3,4,9) true 64,[((-5026656361/6250000000),[]),(1,[2,3]),((-1),[2,12]),((-1),[3,13]),(1,[12]),(1,[13])]⟩,
   ⟨.endpoint (3,5,7) false 284,[((259293/500000),[]),((-1),[2,4]),(1,[2,8]),(1,[4,9]),(1,[5]),((-1),[5,8]),((-1),[9])]⟩,
   ⟨.endpoint (4,6,7) false 280,[((102559/250000),[]),(1,[3,7]),((-1),[3,9]),((-1),[6]),(1,[6,9]),((-1),[7,8]),(1,[8])]⟩,
   ⟨.endpoint (1,3,4) true 55,[((-95379/125000),[]),(1,[0]),((-1),[0,3]),(1,[2,3])]⟩,
   ⟨.endpoint (1,3,7) false 285,[((62691/200000),[]),((-1),[0]),(1,[0,8]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (1,3,5) false 56,[((77401089429/100000000000),[]),((-1),[0]),(1,[0,4]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (1,3,6) false 283,[((500639/1000000),[]),((-1),[0]),(1,[0,6]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (1,4,7) false 282,[((28589/62500),[]),((-1),[0,3]),(1,[0,8]),(1,[3,9]),((-1),[8])]⟩,
   ⟨.endpoint (5,6,7) true 279,[((27437/100000),[]),((-1),[4,7]),(1,[4,9]),(1,[5,6]),((-1),[5,8]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.relation (.contact 1) true,[(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,7) true 266,[((-349237/1000000),[]),(1,[1,2]),((-1),[1,9]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (2,4,9) true 79,[((-64901/200000),[]),(1,[1]),((-1),[1,13]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (2,7,9) true 35,[((-93/1000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (2,5,8) false 31,[((-93/1000),[]),((-1),[1,5]),(1,[1,11]),((-1),[4,11]),(1,[5,10])]⟩,
   ⟨.endpoint (2,5,6) false 29,[((-93/1000),[]),((-1),[1,5]),(1,[1,7]),((-1),[4,7]),(1,[5,6])]⟩,
   ⟨.endpoint (2,6,7) true 32,[((-93/1000),[]),(1,[1,7]),((-1),[1,9]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (2,6,9) true 239,[((-26123/200000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,4,7) true 38,[((907/1000),[]),((-1),[2,3]),(1,[2,8]),(1,[3,9]),((-1),[8]),((-1),[9])]⟩,
   ⟨.endpoint (3,4,9) true 39,[((907/1000),[]),((-1),[2,3]),(1,[2,12]),(1,[3,13]),((-1),[12]),((-1),[13])]⟩,
   ⟨.endpoint (3,7,8) true 275,[((-18013/62500),[]),((-1),[2,8]),(1,[2,10]),(1,[8,11]),(1,[9]),((-1),[9,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,5,7) false 267,[((-145527/500000),[]),(1,[2,4]),((-1),[2,8]),((-1),[4,9]),((-1),[5]),(1,[5,8]),(1,[9])]⟩,
   ⟨.endpoint (3,5,9) false 42,[((-347/500),[]),(1,[2,4]),((-1),[2,12]),((-1),[4,13]),((-1),[5]),(1,[5,12]),(1,[13])]⟩,
   ⟨.endpoint (3,5,6) false 40,[((-93/1000),[]),(1,[2,4]),((-1),[2,6]),((-1),[4,7]),((-1),[5]),(1,[5,6]),(1,[7])]⟩,
   ⟨.endpoint (3,6,7) false 257,[((-11773/125000),[]),(1,[2,6]),((-1),[2,8]),((-1),[6,9]),((-1),[7]),(1,[7,8]),(1,[9])]⟩,
   ⟨.endpoint (3,6,9) false 274,[((-265663/1000000),[]),(1,[2,6]),((-1),[2,12]),((-1),[6,13]),((-1),[7]),(1,[7,12]),(1,[13])]⟩,
   ⟨.endpoint (4,6,7) false 45,[((-93/1000),[]),((-1),[3,7]),(1,[3,9]),(1,[6]),((-1),[6,9]),(1,[7,8]),((-1),[8])]⟩,
   ⟨.endpoint (1,2,3) true 12,[((-95379/125000),[]),(1,[0]),((-1),[0,1]),(1,[1,2])]⟩,
   ⟨.endpoint (1,2,5) false 13,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,2,6) true 277,[((-95553/500000),[]),((-1),[0,1]),(1,[0,6]),(1,[1,7])]⟩,
   ⟨.endpoint (1,3,7) false 18,[((-93/1000),[]),(1,[0]),((-1),[0,8]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.endpoint (1,3,8) false 19,[((-347/500),[]),(1,[0]),((-1),[0,10]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (1,3,5) false 16,[((-347/500),[]),(1,[0]),((-1),[0,4]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (1,3,6) false 262,[((-35023/125000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,4,9) true 22,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,9) true 26,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (1,6,7) true 23,[((-93/1000),[]),((-1),[0,6]),(1,[0,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (1,6,8) false 24,[((-93/1000),[]),(1,[0,6]),((-1),[0,10]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (0,2,8) true 7,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 5,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,4,5) false 8,[((-93/1000),[]),((-1),[3,5]),(1,[4])]⟩,
   ⟨.endpoint (0,5,7) true 9,[((-93/1000),[]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.endpoint (0,5,8) false 10,[((-93/1000),[]),((-1),[4,11]),(1,[5,10])]⟩,
   ⟨.endpoint (0,5,9) true 183,[((-46939/500000),[]),(1,[4,13]),((-1),[5,12])]⟩,
   ⟨.endpoint (0,6,8) false 245,[((-192887/1000000),[]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (5,6,7) true 229,[((-10387/100000),[]),(1,[4,7]),((-1),[4,9]),((-1),[5,6]),(1,[5,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.relation (.quad (0,2,7,1) [5] false) true,[((-449/1000),[]),(1,[0,8]),(1,[1,9])]⟩,
   ⟨.relation (.quad (0,8,7,1) [5] false) true,[((-449/1000),[]),(1,[0,8]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.relation (.quad (0,2,7,9) [5] false) true,[((-449/1000),[]),(1,[1,9]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.relation (.quad (1,5,2,3) [6,7] false) true,[((-93/125),[]),(1,[0]),((-1),[0,4]),(1,[1,2]),((-1),[1,5])]⟩,
   ⟨.relation (.quad (1,6,3,4) [7] false) true,[((551/1000),[]),(1,[0,3]),((-1),[0,6]),((-1),[2,3]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.relation (.quad (1,6,3,9) [7] false) true,[((-449/1000),[]),((-1),[0,6]),(1,[0,12]),(1,[2,6]),((-1),[2,12]),((-1),[7]),(1,[13])]⟩,
   ⟨.relation (.quad (1,8,3,9) [6,7] false) true,[((-93/125),[]),((-1),[0,10]),(1,[0,12]),(1,[2,10]),((-1),[2,12]),((-1),[11]),(1,[13])]⟩,
   ⟨.relation (.quad (1,6,4,9) [7] false) true,[((-449/1000),[]),((-1),[0,6]),(1,[0,12]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[12])]⟩,
   ⟨.quadSupport (2,6,7,0) false (.original (.scalar 278)) [5] (.opposite [5] [] (149/20)),[((-103929/250000),[1,7]),((13857/20000),[1,9])]⟩,
   ⟨.quadSupport (2,6,7,0) true (.original (.scalar 48)) [5] (.opposite [5] [] (149/20)),[((-4112955659/25000000000),[1,7]),((4112955659/25000000000),[1,9]),((13208294341/25000000000),[6,9]),((-13208294341/25000000000),[7,8])]⟩,
   ⟨.quadSupport (0,2,8,7) false (.original (.scalar 50)) [5] (.opposite [5] [] (149/20)),[((-3309283821/6250000000),[1,9]),((-13857/20000),[8,11]),((13857/20000),[9,10])]⟩,
   ⟨.quadSupport (6,3,4,1) false (.original (.scalar 63)) [7] (.opposite [7] [] (149/20)),[((-328065269/1250000000),[0]),((13857/20000),[0,3]),((-537997231/1250000000),[0,6]),((-328065269/1250000000),[2,6]),((-13857/20000),[3,7]),((13857/20000),[6]),((328065269/1250000000),[7])]⟩,
   ⟨.quadSupport (3,4,1,6) true (.original (.scalar 63)) [7] (.opposite [7] [7] 12),[((-857002769/1250000000),[]),((857002769/1250000000),[0]),((537997231/1250000000),[0,3]),((-279/250),[0,6]),((857002769/1250000000),[2,3]),((-279/250),[3,7]),((279/250),[6])]⟩,
   ⟨.quadSupport (3,7,5,2) true (.original (.scalar 281)) [6] (.standard 0),[((-2697/5000),[1,5]),((2697/5000),[1,9]),((35059/500000),[2,4]),((-35059/500000),[2,8]),((-304759/500000),[4,9]),((-35059/500000),[5]),((304759/500000),[5,8]),((35059/500000),[9])]⟩,
   ⟨.quadSupport (5,2,3,7) true (.original (.scalar 67)) [6] (.opposite [6] [6] 12),[((126477/250000),[1,2]),((152523/250000),[1,5]),((-279/250),[1,9]),((152523/250000),[2,4]),((-279/250),[2,8]),((-152523/250000),[5]),((279/250),[9])]⟩]

def polynomialsRootppmmmmpp : List Polynomial := factorsRootppmmmmpp.map PhysicalFactor.polynomial

theorem factorsRootppmmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmpp) : ∀ p ∈ polynomialsRootppmmmmpp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppmmmmpp_sound S hp) (signsRootppmmmmpp_sound S hp) (recordsRootppmmmmpp_sound S hp)
  decide +kernel

def midRootppmmmmpp : Box := [((95379/125000),(10997/12500)),((100129/200000),(879439/1000000)),((95379/125000),(879759/1000000)),((62271/125000),(10993/12500)),((10571/100000),(99871/200000)),((105749/1000000),(1161/6250)),((169933/500000),(183727/250000)),((108549/500000),(15019/25000)),((257997/1000000),(144257/200000)),((24347/62500),(19669/25000)),((356243/500000),1),((105749/1000000),(1161/6250)),((10571/100000),(133277/500000)),((179453/200000),1)]

def boxRootppmmmmpp : Box := [((767461/1000000),(10997/12500)),((252821/500000),(879439/1000000)),((767461/1000000),(879759/1000000)),((252821/500000),(10993/12500)),((77141/500000),(99871/200000)),((21863/200000),(1161/6250)),((384493/1000000),(45687/62500)),((133411/500000),(74947/125000)),((1623/6250),(582567/1000000)),((227003/500000),(19669/25000)),((356243/500000),1),((105749/1000000),(1161/6250)),((10571/100000),(15271/62500)),((901161/1000000),1)]

def cutsRootppmmmmpp : List Cut := [
   ⟨37,2,true,(767461/1000000)⟩,
   ⟨35,6,true,(178463/500000)⟩,
   ⟨26,8,false,(156911/250000)⟩,
   ⟨17,8,false,(590287/1000000)⟩,
   ⟨23,6,true,(95447/250000)⟩,
   ⟨29,6,false,(183333/250000)⟩,
   ⟨10,9,true,(450719/1000000)⟩,
   ⟨46,4,true,(1821/12500)⟩,
   ⟨47,4,true,(152883/1000000)⟩,
   ⟨48,5,true,(109167/1000000)⟩,
   ⟨50,7,true,(11663/50000)⟩,
   ⟨39,7,false,(74947/125000)⟩,
   ⟨12,7,true,(264083/1000000)⟩,
   ⟨28,12,false,(49/200)⟩,
   ⟨27,8,false,(582701/1000000)⟩,
   ⟨54,0,true,(767461/1000000)⟩,
   ⟨40,3,true,(252821/500000)⟩,
   ⟨40,13,true,(901161/1000000)⟩,
   ⟨23,6,true,(19141/50000)⟩,
   ⟨19,8,true,(129523/500000)⟩,
   ⟨29,6,false,(731047/1000000)⟩,
   ⟨10,9,true,(227003/500000)⟩,
   ⟨47,4,true,(3083/20000)⟩,
   ⟨48,5,true,(109301/1000000)⟩,
   ⟨12,7,true,(133411/500000)⟩,
   ⟨28,12,false,(244399/1000000)⟩,
   ⟨27,8,false,(582579/1000000)⟩,
   ⟨52,1,true,(252821/500000)⟩,
   ⟨23,6,true,(384493/1000000)⟩,
   ⟨19,8,true,(1623/6250)⟩,
   ⟨29,6,false,(45687/62500)⟩,
   ⟨47,4,true,(77141/500000)⟩,
   ⟨48,5,true,(21863/200000)⟩,
   ⟨28,12,false,(15271/62500)⟩,
   ⟨27,8,false,(582567/1000000)⟩]

theorem midRootppmmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmpp) : midRootppmmmmpp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppmmmmpp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppmmmmpp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmpp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmpp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmpp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmpp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmpp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmpp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmpp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmpp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmpp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmpp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmpp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmpp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmpp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmpp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmpp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmpp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmpp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmpp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmpp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmpp) (by decide +kernel) hp))
  exact b20

theorem boxRootppmmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmpp) : boxRootppmmmmpp.Holds x := by
  have hb := midRootppmmmmpp_sound S hp
  have hf := factorsRootppmmmmpp_sound S hp
  have b0 : Box.Holds [((767461/1000000),(10997/12500)),((252821/500000),(879439/1000000)),((767461/1000000),(879759/1000000)),((252821/500000),(10993/12500)),((77141/500000),(99871/200000)),((109301/1000000),(1161/6250)),((384493/1000000),(45687/62500)),((133411/500000),(74947/125000)),((1623/6250),(582579/1000000)),((227003/500000),(19669/25000)),((356243/500000),1),((105749/1000000),(1161/6250)),((10571/100000),(244399/1000000)),((901161/1000000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppmmmmpp.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((767461/1000000),(10997/12500)),((252821/500000),(879439/1000000)),((767461/1000000),(879759/1000000)),((252821/500000),(10993/12500)),((77141/500000),(99871/200000)),((21863/200000),(1161/6250)),((384493/1000000),(45687/62500)),((133411/500000),(74947/125000)),((1623/6250),(582567/1000000)),((227003/500000),(19669/25000)),((356243/500000),1),((105749/1000000),(1161/6250)),((10571/100000),(15271/62500)),((901161/1000000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootppmmmmpp.drop 32).take 3) (by decide +kernel)
  exact b1

def combinationRootppmmmmpp : Combination := ⟨[.coordinate 5 true,.coordinate 10 false,.physical 52,.coordinate 3 false,.coordinate 11 false,.coordinate 12 false,.coordinate 0 true,.coordinate 8 true,.coordinate 13 false,.coordinate 4 false,.coordinate 7 false,.coordinate 6 false,.physical 53,.coordinate 8 false,.coordinate 1 true,.coordinate 6 true,.physical 54,.coordinate 0 false,.coordinate 2 false,.coordinate 5 false,.coordinate 9 false,.coordinate 2 true,.coordinate 12 true,.coordinate 1 false,.coordinate 3 true,.coordinate 10 true,.coordinate 4 true,.coordinate 7 true,.coordinate 13 true,.coordinate 9 true,.coordinate 11 true,.physical 44,.physical 33,.physical 18,.physical 37,.physical 25,.physical 6,.physical 9,.physical 40,.physical 45,.physical 20,.physical 34,.physical 5,.physical 24,.physical 41,.physical 13,.physical 23,.physical 19,.physical 29,.physical 36,.physical 43,.physical 32,.physical 8,.physical 42,.physical 22,.physical 47,.physical 48,.physical 49,.physical 38,.physical 11,.physical 21,.physical 28,.physical 31,.physical 51,.physical 14,.physical 27,.physical 7,.physical 30,.physical 55,.physical 56,.physical 0,.physical 1,.physical 63,.physical 64,.physical 65,.physical 57,.physical 58,.physical 59,.physical 66,.physical 67,.physical 60,.physical 2,.physical 61,.physical 62,.physical 3,.physical 68,.physical 4,.physical 69,.physical 15,.physical 16],
   [(3,[0,1]),
    (1,[0,2]),
    (1,[1,3]),
    (1,[1,4]),
    (1,[1,5]),
    (53,[6,7,8]),
    (2,[6,9,10]),
    (10,[1,6,11]),
    (2,[6,11,12]),
    (2,[1,6,13]),
    (1,[0,12,14]),
    (1,[8,14,15]),
    (44,[14,15,16]),
    (10,[11,14,17]),
    (1,[8,14,17]),
    (2,[2,14,18]),
    (1,[14,16,19]),
    (8,[13,14,16]),
    (9,[14,16,20]),
    (1,[9,21,22]),
    (2,[19,21,22]),
    (3,[1,21,23]),
    (5,[3,11,21]),
    (3,[1,3,21]),
    (1,[8,15,24]),
    (4,[8,24,25]),
    (45,[8,17,24]),
    (12,[8,18,24]),
    (2,[16,26,26]),
    (4,[0,1,26]),
    (7,[0,16,26]),
    (1,[16,26,27]),
    (17,[7,16,26]),
    (11,[16,26,28]),
    (2,[9,10,26]),
    (7,[8,19,26]),
    (8,[8,10,26]),
    (19,[4,8,26]),
    (4,[4,16,26]),
    (7,[0,0,5]),
    (7,[0,7,16]),
    (19,[0,1,29]),
    (23,[0,1,28]),
    (3,[0,1,17]),
    (1,[0,2,23]),
    (1,[0,1,3]),
    (4,[0,9,12]),
    (4,[0,1,19]),
    (6,[0,11,16]),
    (10,[0,1,10]),
    (8,[0,1,4]),
    (3,[1,15,29]),
    (1,[15,17,22]),
    (51,[8,15,17]),
    (3,[8,15,18]),
    (12,[9,15,20]),
    (7,[15,16,20]),
    (2,[2,4,15]),
    (49,[5,15,16]),
    (1,[1,7,27]),
    (4,[17,22,27]),
    (4,[20,23,27]),
    (3,[8,9,27]),
    (3,[7,16,25]),
    (2,[7,8,30]),
    (4,[7,19,22]),
    (25,[3,7,8]),
    (4,[7,8,9]),
    (40,[5,7,16]),
    (1,[7,8,16]),
    (50,[2,28,29]),
    (7,[9,10,29]),
    (2,[2,4,29]),
    (4,[16,25,30]),
    (1,[8,9,25]),
    (3,[2,10,25]),
    (2,[8,20,25]),
    (1,[9,22,30]),
    (3,[17,23,30]),
    (3,[18,23,30]),
    (2,[3,23,30]),
    (1,[3,11,30]),
    (1,[9,17,22]),
    (29,[13,17,22]),
    (9,[17,20,22]),
    (4,[4,19,22]),
    (5,[4,20,22]),
    (4,[2,16,22]),
    (4,[2,4,28]),
    (27,[13,17,23]),
    (2,[9,9,17]),
    (3,[9,17,19]),
    (7,[9,11,17]),
    (4,[9,17,20]),
    (1,[4,9,17]),
    (5,[11,13,17]),
    (1,[12,13,17]),
    (23,[2,4,17]),
    (11,[19,19,23]),
    (4,[19,20,23]),
    (2,[2,10,23]),
    (1,[4,20,23]),
    (4,[2,4,23]),
    (1,[5,16,23]),
    (3,[9,11,18]),
    (15,[9,18,20]),
    (10,[8,9,18]),
    (12,[11,13,18]),
    (20,[2,13,18]),
    (3,[1,5,18]),
    (4,[2,4,18]),
    (1,[3,4,9]),
    (1,[3,12,19]),
    (4,[3,11,20]),
    (2,[9,11,19]),
    (4,[4,9,19]),
    (8,[4,4,9]),
    (59,[2,9,16]),
    (12,[11,13,19]),
    (10,[4,11,19]),
    (11,[8,11,19]),
    (7,[10,13,19]),
    (7,[5,16,19]),
    (11,[11,12,20]),
    (10,[1,10,13]),
    (11,[2,10,13]),
    (2,[2,4,10]),
    (7,[2,8,10]),
    (4,[4,8,13]),
    (5,[2,4,13]),
    (19,[2,13,16]),
    (58,[26,31]),
    (6,[16,31]),
    (45,[1,32]),
    (1,[16,33]),
    (44,[14,34]),
    (25,[24,34]),
    (4,[30,34]),
    (76,[9,34]),
    (18,[7,35]),
    (49,[11,35]),
    (4,[4,35]),
    (4,[1,36]),
    (23,[1,37]),
    (11,[11,38]),
    (61,[1,39]),
    (1,[16,39]),
    (88,[40]),
    (4,[26,40]),
    (15,[29,40]),
    (9,[28,40]),
    (11,[19,40]),
    (19,[10,40]),
    (2,[12,40]),
    (11,[4,41]),
    (2,[2,42]),
    (33,[22,43]),
    (4,[9,43]),
    (97,[44]),
    (27,[21,44]),
    (33,[24,44]),
    (4,[27,44]),
    (4,[9,44]),
    (19,[19,44]),
    (2,[1,45]),
    (4,[20,46]),
    (5,[30,47]),
    (52,[48]),
    (2,[26,48]),
    (21,[7,48]),
    (41,[29,48]),
    (18,[28,48]),
    (28,[17,48]),
    (4,[23,48]),
    (57,[15,49]),
    (11,[23,49]),
    (100,[5,49]),
    (1,[24,50]),
    (9,[0,50]),
    (13,[7,50]),
    (1,[22,51]),
    (60,[11,51]),
    (2,[4,51]),
    (6,[1,52]),
    (50,[8,52]),
    (34,[53]),
    (45,[14,53]),
    (27,[21,53]),
    (35,[24,53]),
    (10,[25,53]),
    (93,[28,53]),
    (1,[17,53]),
    (21,[9,53]),
    (22,[19,53]),
    (60,[11,53]),
    (64,[54]),
    (8,[25,54]),
    (16,[30,54]),
    (19,[19,54]),
    (2,[16,55]),
    (24,[56]),
    (4,[6,56]),
    (64,[14,56]),
    (7,[0,56]),
    (4,[29,56]),
    (15,[28,56]),
    (8,[4,56]),
    (1,[5,56]),
    (16,[16,57]),
    (73,[15,58]),
    (28,[27,58]),
    (12,[25,58]),
    (26,[23,58]),
    (4,[5,58]),
    (64,[1,59]),
    (7,[8,60]),
    (4,[61]),
    (27,[6,61]),
    (7,[0,61]),
    (1,[25,61]),
    (19,[20,61]),
    (4,[4,61]),
    (23,[2,62]),
    (19,[4,63]),
    (4,[12,63]),
    (6,[16,64]),
    (4,[22,65]),
    (9,[11,65]),
    (34,[10,65]),
    (20,[8,66]),
    (30,[2,67]),
    (46,[8,68]),
    (2,[8,69]),
    (16,[1,70]),
    (88,[8,70]),
    (4,[1,71]),
    (7,[2,72]),
    (2,[2,73]),
    (7,[2,74]),
    (9,[16,75]),
    (1,[8,76]),
    (59,[9,77]),
    (20,[13,77]),
    (56,[8,78]),
    (16,[8,79]),
    (13,[13,80]),
    (52,[2,81]),
    (1,[2,82]),
    (60,[15,83]),
    (76,[13,83]),
    (8,[2,84]),
    (2,[8,85]),
    (4,[1,86]),
    (1,[1,87]),
    (33,[26,88]),
    (13,[15,88]),
    (34,[5,88]),
    (1,[0,89]),
    (23,[4,89])]⟩

theorem terminalRootppmmmmpp_checked : combinationRootppmmmmpp.check polynomialsRootppmmmmpp boxRootppmmmmpp = true := by decide +kernel

theorem caseRootppmmmmpp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppmmmmpp) : False :=
  Combination.false_of_check (boxRootppmmmmpp_sound S hp) (factorsRootppmmmmpp_sound S hp) terminalRootppmmmmpp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
