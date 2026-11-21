module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmpm

/-! Exact signed and affine deductions for rootpmmpmpmp. -/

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

def pathRootpmmpmpmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) false,Bracket.fact (5,7,9) true,Bracket.fact (2,4,6) false,Bracket.fact (4,5,7) true]

def inputRootpmmpmpmp : Box := [((347/500),(850871/1000000)),((347/500),(850871/1000000)),((465297/1000000),(850871/1000000)),((20661/50000),(146581/200000)),((47551/200000),(1643/3125)),((109299/1000000),(177177/500000)),((143551/250000),(171459/200000)),((37733/200000),(757871/1000000)),((234771/1000000),(123907/200000)),((327899/1000000),(850871/1000000)),((842607/1000000),1),((109299/1000000),(10939/20000)),((109299/1000000),(53623/125000)),((21663/25000),1)]

theorem inputRootpmmpmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpmp) : inputRootpmmpmpmp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmpmpm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmpmp) (by decide +kernel) hp))) (boxRootpmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmpm) (later := pathRootpmmpmpmp) (by decide +kernel) hp))
  exact b₀

def traceRootpmmpmpmp : List SignStep := [
   .box (0,4,5) false (2195281837/100000000000),
   .box (0,4,6) false (-3751310949/200000000000),
   .box (0,5,9) true (-6750908283/125000000000),
   .box (0,6,9) true (-21555589627/125000000000),
   .box (0,7,8) false (62564675557/1000000000000),
   .box (1,3,5) false (-685634721/3125000000),
   .box (1,4,5) false (-5327538753/25000000000),
   .box (1,5,6) true (8832354727/125000000000),
   .box (1,5,8) true (10612150319/500000000000),
   .box (2,3,5) true (-698294133/6250000000),
   .box (2,4,5) true (-1718612097/25000000000),
   .box (2,5,6) false (36700991303/1000000000000),
   .box (2,5,9) false (30703906677/500000000000),
   .box (3,5,9) false (-31703277951/125000000000),
   .box (4,5,6) true (5699957981/62500000000),
   .box (4,5,8) true (-82337849871/500000000000),
   .box (5,6,9) true (1767665477/40000000000),
   .box (5,8,9) true (-60222410247/1000000000000),
   .extreme 3 4 true ⟨(0,5,7),[],4,Bracket.fact (7,0,4) false⟩,
   .extreme 4 9 true ⟨(0,5,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 8 3 true ⟨(1,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩,
   .extreme 2 8 true ⟨(4,7,9),[],8,Bracket.fact (4,7,8) true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .plucker ⟨2,0,4,6,7⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨4,0,2,6,7⟩ (Bracket.fact (4,6,7) false),
   .plucker ⟨7,0,2,5,6⟩ (Bracket.fact (7,5,6) true),
   .plucker ⟨7,0,2,5,8⟩ (Bracket.fact (7,5,8) true),
   .plucker ⟨7,0,2,6,9⟩ (Bracket.fact (7,6,9) true)]

def tableRootpmmpmpmp : List SFact := conclusions (initial ++ pathRootpmmpmpmp) traceRootpmmpmpmp

theorem signsRootpmmpmpmp_checked :
    replaySigns inputRootpmmpmpmp (initial ++ pathRootpmmpmpmp) traceRootpmmpmpmp = some tableRootpmmpmpmp := by decide +kernel

theorem signsRootpmmpmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpmp) : AllHold (SFact.Holds V) tableRootpmmpmpmp :=
  S.stage_signs hp (inputRootpmmpmpmp_sound S hp) signsRootpmmpmpmp_checked

def seedsRootpmmpmpmp : List (Seed × ℚ) := [
   (.floor (0,1,2) false,(120409/250000)),
   (.floor (0,1,3) false,(347/500)),
   (.floor (0,1,4) false,(7169367/25000000)),
   (.floor (0,1,5) false,(16500197/100000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,3) true,(161458059/500000000)),
   (.cost (0,2,4) true [5,7],(347/500)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,7) true [5],(279/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,2,9) true [5,7],(347/500)),
   (.floor (0,3,4) true,(75278477949/200000000000)),
   (.cost (0,3,5) false [],(93/1000)),
   (.floor (0,4,8) false,(1766978441/4000000000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.floor (0,8,9) true,(12387575471/25000000000)),
   (.floor (1,2,3) true,(499403249687/1000000000000)),
   (.floor (1,2,4) true,(22754622031/50000000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,7) true [],(93/1000)),
   (.cost (1,2,9) true [7],(279/1000)),
   (.floor (1,3,4) true,(149129/1000000)),
   (.floor (1,4,5) false,(5327538753/25000000000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.cost (1,6,9) true [],(93/1000)),
   (.cost (2,3,4) true [6],(279/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.floor (2,3,9) true,(325526016519/1000000000000)),
   (.cost (2,4,6) false [],(93/1000)),
   (.cost (2,5,7) false [],(93/1000)),
   (.cost (2,5,9) false [7],(279/1000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (4,5,7) true [],(93/1000)),
   (.cost (4,5,9) false [],(93/1000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (4,8,9) false [],(93/1000)),
   (.cost (5,6,7) true [],(93/1000)),
   (.cost (6,7,9) false [],(93/1000)),
   (.cap (0,2,3) true .box,(723981458641/1000000000000)),
   (.cap (0,2,4) true .box,(850871/1000000)),
   (.cap (0,2,9) true .box,(850871/1000000)),
   (.cap (0,8,9) true .box,(988053728599/1000000000000)),
   (.cap (1,2,3) true .box,(850871/1000000)),
   (.cap (1,2,9) true .box,(279040711/500000000)),
   (.cap (1,3,4) true .box,(94723514443/200000000000)),
   (.cap (1,5,9) true .box,(51463741723/125000000000)),
   (.cap (2,3,4) true .box,(27245377969/50000000000)),
   (.cap (2,3,8) false .box,(28365129/125000000)),
   (.cap (2,4,5) true .box,(300111217083/500000000000)),
   (.cap (2,4,8) false .box,(459572621/1000000000)),
   (.cap (2,5,9) false .box,(567004172787/1000000000000)),
   (.cap (4,7,9) false .box,(209563108103/500000000000)),
   (.cap (5,6,9) true .box,(158784465593/250000000000))]

def ancestorsRootpmmpmpmp : Array Endpoint := #[
   ]

theorem seedsRootpmmpmpmp_checked :
    (seedsRootpmmpmpmp.all (fun (b,v) => b.check inputRootpmmpmpmp tableRootpmmpmpmp ancestorsRootpmmpmpmp v)) = true := by decide +kernel

def stepsRootpmmpmpmp : List AreaStep := [
   ⟨.ordinary (.relation (.plucker ⟨0,2,3,4,5⟩)) [6,12,7,11,45],⟨45,true,(68749/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,8⟩)) [29,0,17,9,45],⟨128,true,(6301/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,5,9⟩)) [30,7,33,5,47],⟨235,true,(141463/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,4,8⟩)) [29,22,36,17,53],⟨138,true,(22137/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,9⟩)) [27,24,37,18,51],⟨249,true,(144147/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,4⟩)) [64,4,24,10,50],⟨49,true,(13967/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 0 4 5 7)) [60,34,38,10,14,64,57],⟨47,true,(6401/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 0 1 2 4)) [0,38,18,14,2,32,46],⟨157,true,(4179/31250)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 0 2 4 9)) [64,14,65,32,10,38,46],⟨579,true,(171/1600)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [62,7,12],⟨23,true,(327463/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,5,7,9))) [34,32,68],⟨259,true,(2343/8000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [27],⟨124,false,(721/1000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,5,9⟩)) [30,7,70,69,47],⟨235,true,(74147/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,4,7,9⟩)) [64,8,34,6,47],⟨247,true,(123119/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,2,9⟩)) [64,2,24,6,71],⟨49,true,(146851/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 7 9)) [20,74,34,2,21,66,46],⟨179,true,(99867/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 0 2 4 9)) [64,14,74,32,10,38,46],⟨579,true,(5383/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [72,7,12],⟨23,true,(167147/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,7))) [73,46,8],⟨47,false,(28047/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,7))) [73,46,66],⟨27,false,(567727/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [34,20,75],⟨129,true,(285867/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,5,7))) [73,32,38],⟨245,true,(309119/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,5,7,9))) [34,32,76],⟨259,true,(14683/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (5,6,7,9))) [76,43,44],⟨569,true,(14683/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (5,6,7,9))) [76,43,59],⟨679,false,(217239/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,4,5,7⟩)) [6,14,7,66,79],⟨45,true,(69949/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,5⟩)) [27,7,81,77,46],⟨235,true,(75971/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 7 9)) [20,74,34,2,80,66,46],⟨179,true,(50579/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 3 5)) [1,81,12,18,3,27,46],⟨135,true,(355973/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 0 4 5 7)) [85,34,38,10,14,64,57],⟨47,true,(80209/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [86,7,12],⟨23,true,(168971/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,7))) [73,46,89],⟨27,false,(283667/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [34,20,87],⟨129,true,(143579/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,4,5,7⟩)) [6,14,7,89,91],⟨45,true,(7003/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,5⟩)) [27,7,81,90,46],⟨235,true,(153267/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 7 9)) [20,74,34,2,92,89,46],⟨179,true,(50767/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 2 3 4 6)) [35,19,31,88,28,23,53],⟨156,true,(112997/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 0 4 5 7)) [93,34,38,10,14,64,57],⟨47,true,(32089/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [94,7,12],⟨23,true,(339267/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,7))) [73,46,97],⟨27,false,(567307/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [34,20,95],⟨129,true,(143767/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,4,5,7⟩)) [6,14,7,97,99],⟨45,true,(140071/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,5⟩)) [27,7,81,98,46],⟨235,true,(153749/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 7 9)) [20,74,34,2,100,97,46],⟨179,true,(50807/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 0 4 5 7)) [101,34,38,10,14,64,57],⟨47,true,(160447/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [102,7,12],⟨23,true,(339749/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,7))) [73,46,104],⟨27,false,(113461/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,6,7))) [40,104,15],⟨46,true,(346447/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [34,20,103],⟨129,true,(143807/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,4,7,9⟩)) [8,74,10,104,46],⟨79,true,(89509/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,5⟩)) [27,7,81,105,46],⟨235,true,(38481/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 7 9)) [20,74,34,2,108,104,46],⟨179,true,(101629/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 4 0 2 7 9)) [8,37,34,11,109,27,47],⟨347,true,(65167/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [110,7,12],⟨23,true,(84981/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [34,20,111],⟨129,true,(287629/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,5⟩)) [27,7,81,113,46],⟨235,true,(38497/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 7 9)) [20,74,34,2,114,104,46],⟨179,true,(1588/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [115,7,12],⟨23,true,(84997/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [34,20,116],⟨129,true,(17977/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,5⟩)) [27,7,81,117,46],⟨235,true,(154011/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 7 9)) [20,74,34,2,118,104,46],⟨179,true,(101633/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [119,7,12],⟨23,true,(340011/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [34,20,120],⟨129,true,(287633/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,5⟩)) [27,7,81,121,46],⟨235,true,(154019/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [123,7,12],⟨23,true,(340019/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,5⟩)) [27,7,81,124,46],⟨235,true,(77011/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [125,7,12],⟨23,true,(170011/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,5⟩)) [27,7,81,126,46],⟨235,true,(154023/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,7,9⟩)) [30,8,34,126,47],⟨237,true,(4497/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [127,7,12],⟨23,true,(340023/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,5⟩)) [27,7,81,129,46],⟨235,true,(19253/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [130,7,12],⟨23,true,(42503/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,6⟩)) [28,6,31,131,53],⟨26,true,(88239/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 2 3 4)) [131,41,27,109,11,34,46],⟨379,true,(34251/250000)⟩⟩]

def recordsRootpmmpmpmp : Array Endpoint := recordsThrough seedsRootpmmpmpmp stepsRootpmmpmpmp 74

theorem recordsRootpmmpmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpmp) : RecordsHold A recordsRootpmmpmpmp := by
  have hsigns := signsRootpmmpmpmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmpmpmp_sound S hp) records_empty seedsRootpmmpmpmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmpmpmp stepsRootpmmpmpmp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpmmpmpmp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpmmpmpmp stepsRootpmmpmpmp 48) :=
    S.run_area hsigns h0 (ss := (stepsRootpmmpmpmp.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootpmmpmpmp stepsRootpmmpmpmp 72) :=
    S.run_area hsigns h1 (ss := (stepsRootpmmpmpmp.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootpmmpmpmp stepsRootpmmpmpmp 74) :=
    S.run_area hsigns h2 (ss := (stepsRootpmmpmpmp.drop 72).take 2) (by decide +kernel)
  exact h3

def factorsRootpmmpmpmp : List PhysicalFactor := [
   ⟨.quadArea (1,2,4,9) false (.original (.scalar 71)) [7] 18 122 24 64,[((-13405671/1000000000),[]),((-8645377969/50000000000),[0,1]),((-27404622031/50000000000),[0,3]),((721/1000),[0,12]),((8645377969/50000000000),[1,13]),((27404622031/50000000000),[3,13]),((-27404622031/50000000000),[12])]⟩,
   ⟨.quadArea (3,4,7,2) true (.original (.scalar 53)) [6] 112 27 128 73,[((19547560701/250000000000),[]),((449/1000),[1]),((-449/1000),[1,9]),((-4795377969/50000000000),[2,3]),((4795377969/50000000000),[2,8]),((27245377969/50000000000),[3,9]),((-27245377969/50000000000),[8]),((-4795377969/50000000000),[9])]⟩,
   ⟨.endpoint (2,4,5) true 55,[((300111217083/500000000000),[]),((-1),[1]),(1,[1,5]),((-1),[3,5]),(1,[4])]⟩,
   ⟨.endpoint (4,7,9) false 58,[((209563108103/500000000000),[]),(1,[3,9]),((-1),[3,13]),((-1),[8]),(1,[8,13]),((-1),[9,12]),(1,[12])]⟩,
   ⟨.endpoint (1,2,4) true 71,[((721/1000),[]),(1,[0,1]),((-1),[0,3]),((-1),[1])]⟩,
   ⟨.endpoint (0,2,7) true 106,[((113461/200000),[]),((-1),[1,9])]⟩,
   ⟨.endpoint (0,4,7) false 78,[((28047/62500),[]),(1,[3,9]),((-1),[8])]⟩,
   ⟨.endpoint (6,7,9) false 84,[((217239/500000),[]),(1,[6,9]),((-1),[6,13]),((-1),[7,8]),(1,[7,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.relation (.contact 1) true,[(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.endpoint (2,3,6) true 28,[((-93/1000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (2,7,9) false 34,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (2,5,9) false 82,[((-14683/50000),[]),((-1),[1,5]),(1,[1,13]),((-1),[4,13]),(1,[5,12])]⟩,
   ⟨.endpoint (3,7,9) false 133,[((-34251/250000),[]),(1,[2,8]),((-1),[2,12]),((-1),[8,13]),((-1),[9]),(1,[9,12]),(1,[13])]⟩,
   ⟨.endpoint (4,5,7) true 38,[((-93/1000),[]),(1,[3,5]),((-1),[3,9]),((-1),[4]),(1,[4,9]),((-1),[5,8]),(1,[8])]⟩,
   ⟨.endpoint (1,2,4) true 18,[((-22754622031/50000000000),[]),((-1),[0,1]),(1,[0,3]),(1,[1])]⟩,
   ⟨.endpoint (1,2,7) true 20,[((-93/1000),[]),((-1),[0,1]),(1,[0,8]),(1,[1,9])]⟩,
   ⟨.endpoint (1,2,9) true 122,[((-287633/1000000),[]),((-1),[0,1]),(1,[0,12]),(1,[1,13])]⟩,
   ⟨.endpoint (1,4,9) true 24,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,4,5) false 23,[((-5327538753/25000000000),[]),(1,[0,3]),((-1),[0,4]),((-1),[3,5]),(1,[4])]⟩,
   ⟨.endpoint (1,5,7) true 67,[((-4179/31250),[]),((-1),[0,4]),(1,[0,8]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.endpoint (0,2,5) true 7,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,2,6) true 132,[((-88239/500000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,3,5) false 12,[((-93/1000),[]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (0,4,6) false 107,[((-346447/1000000),[]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (0,5,7) true 14,[((-93/1000),[]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.endpoint (5,7,9) true 76,[((-5383/50000),[]),(1,[4,9]),((-1),[4,13]),((-1),[5,8]),(1,[5,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (5,6,7) true 43,[((-93/1000),[]),(1,[4,7]),((-1),[4,9]),((-1),[5,6]),(1,[5,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.pentagon (8,3,4,0,2) true false (.original (.scalar 54)),[((1023/1000),[1,2]),((-99509871/125000000),[1,11])]⟩,
   ⟨.pentagon (4,9,0,2,8) true true (.original (.scalar 56)),[((1023/1000),[1]),((-1023/1000),[1,13]),((563427379/1000000000),[3,11]),((459572621/1000000000),[3,13]),((-563427379/1000000000),[10]),((563427379/1000000000),[10,13]),((-563427379/1000000000),[11,12]),((-459572621/1000000000),[12])]⟩,
   ⟨.relation (.quad (0,2,9,1) [5,7] false) true,[((-93/125),[]),(1,[0,12]),(1,[1,13])]⟩,
   ⟨.relation (.quad (0,2,8,4) [5,7] false) true,[((-93/125),[]),(1,[1,11]),((-1),[3,11]),(1,[10])]⟩,
   ⟨.relation (.quad (0,2,4,9) [5,7] false) true,[((-93/125),[]),(1,[1]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.relation (.quad (0,2,6,7) [5] false) true,[((-449/1000),[]),(1,[1,7]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.relation (.quad (1,5,2,4) [7] false) true,[((-449/1000),[]),(1,[0,3]),((-1),[0,4]),(1,[1]),((-1),[1,5])]⟩,
   ⟨.relation (.quad (2,8,3,4) [6] false) true,[((551/1000),[]),((-1),[1]),(1,[1,11]),((-1),[2,3]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (2,3,4,9) [6] false) true,[((551/1000),[]),(1,[1,2]),((-1),[1,13]),((-1),[2,3]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.relation (.quad (4,9,5,8) [7] false) true,[((-449/1000),[]),((-1),[3,11]),(1,[3,13]),(1,[4,11]),((-1),[4,13]),((-1),[5,10]),(1,[5,12]),(1,[10]),((-1),[12])]⟩,
   ⟨.quadSupport (9,0,8,4) false (.original (.scalar 48)) [7] (.opposite [] [7] (149/20)),[((-13857/20000),[3,11]),((988053728599/1000000000000),[3,13]),((13857/20000),[10]),((-13857/20000),[10,13]),((13857/20000),[11,12]),((-988053728599/1000000000000),[12])]⟩,
   ⟨.quadSupport (1,2,8,3) true (.original (.scalar 49)) [6] (.standard 0),[((-311471/1000000),[0,1]),((311471/1000000),[0,10]),((-2697/5000),[1,2]),((850871/1000000),[1,11]),((2697/5000),[2,10]),((-2697/5000),[11])]⟩,
   ⟨.quadSupport (1,2,4,9) false (.original (.scalar 71)) [7] (.standard 0),[((-227/1250),[0,1]),((-2697/5000),[0,3]),((721/1000),[0,12]),((227/1250),[1,13]),((2697/5000),[3,13]),((-2697/5000),[12])]⟩,
   ⟨.quadSupport (9,1,5,6) false (.original (.scalar 52)) [7] (.opposite [7] [] (149/20)),[((35142508277/125000000000),[0,6]),((-35142508277/125000000000),[0,12]),((13857/20000),[4,7]),((-13857/20000),[4,13]),((-13857/20000),[5,6]),((13857/20000),[5,12]),((51463741723/125000000000),[6,13]),((-51463741723/125000000000),[7,12])]⟩,
   ⟨.quadSupport (5,2,4,9) false (.original (.scalar 55)) [7] (.standard 0),[((-30411217083/500000000000),[1,5]),((30411217083/500000000000),[1,13]),((-2697/5000),[3,5]),((2697/5000),[3,13]),((2697/5000),[4]),((-300111217083/500000000000),[4,13]),((300111217083/500000000000),[5,12]),((-2697/5000),[12])]⟩]

def polynomialsRootpmmpmpmp : List Polynomial := factorsRootpmmpmpmp.map PhysicalFactor.polynomial

theorem factorsRootpmmpmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpmp) : ∀ p ∈ polynomialsRootpmmpmpmp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmpmpmp_sound S hp) (signsRootpmmpmpmp_sound S hp) (recordsRootpmmpmpmp_sound S hp)
  decide +kernel

def midRootpmmpmpmp : Box := [((347/500),(850871/1000000)),((347/500),(850871/1000000)),((465297/1000000),(850871/1000000)),((20661/50000),(146581/200000)),((47551/200000),(1643/3125)),((109299/1000000),(177177/500000)),((143551/250000),(171459/200000)),((37733/200000),(757871/1000000)),((234771/1000000),(123907/200000)),((327899/1000000),(850871/1000000)),((842607/1000000),1),((109299/1000000),(10939/20000)),((109299/1000000),(53623/125000)),((21663/25000),1)]

def boxRootpmmpmpmp : Box := [((347/500),(850871/1000000)),((347/500),(850871/1000000)),((465297/1000000),(850871/1000000)),((20661/50000),(146581/200000)),((47551/200000),(5111/10000)),((109299/1000000),(341881/1000000)),((143551/250000),(171459/200000)),((12963/62500),(757871/1000000)),((368547/1000000),(123907/200000)),((327899/1000000),(102083/125000)),((842607/1000000),1),((109299/1000000),(10939/20000)),((109299/1000000),(53623/125000)),((21663/25000),1)]

def cutsRootpmmpmpmp : List Cut := [
   ⟨21,7,true,(12963/62500)⟩,
   ⟨5,9,false,(817443/1000000)⟩,
   ⟨25,8,true,(128249/500000)⟩,
   ⟨13,8,true,(90377/250000)⟩,
   ⟨11,4,false,(5111/10000)⟩,
   ⟨22,5,false,(341881/1000000)⟩,
   ⟨13,8,true,(368547/1000000)⟩,
   ⟨12,9,false,(102083/125000)⟩]

theorem midRootpmmpmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpmp) : midRootpmmpmpmp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmpmpmp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmpmpmp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmp) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmpmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpmp) : boxRootpmmpmpmp.Holds x := by
  have hb := midRootpmmpmpmp_sound S hp
  have hf := factorsRootpmmpmpmp_sound S hp
  have b0 : Box.Holds [((347/500),(850871/1000000)),((347/500),(850871/1000000)),((465297/1000000),(850871/1000000)),((20661/50000),(146581/200000)),((47551/200000),(5111/10000)),((109299/1000000),(341881/1000000)),((143551/250000),(171459/200000)),((12963/62500),(757871/1000000)),((368547/1000000),(123907/200000)),((327899/1000000),(102083/125000)),((842607/1000000),1),((109299/1000000),(10939/20000)),((109299/1000000),(53623/125000)),((21663/25000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmpmpmp.drop 0).take 8) (by decide +kernel)
  exact b0

def combinationRootpmmpmpmp : Combination := ⟨[.coordinate 0 true,.coordinate 13 false,.coordinate 0 false,.coordinate 10 false,.coordinate 1 false,.coordinate 12 false,.coordinate 1 true,.coordinate 3 true,.coordinate 4 true,.coordinate 9 true,.coordinate 12 true,.coordinate 3 false,.coordinate 6 false,.coordinate 8 false,.physical 28,.coordinate 5 false,.physical 29,.coordinate 11 false,.coordinate 2 true,.coordinate 5 true,.coordinate 8 true,.coordinate 13 true,.coordinate 9 false,.physical 27,.coordinate 7 true,.coordinate 10 true,.coordinate 11 true,.coordinate 2 false,.coordinate 6 true,.coordinate 4 false,.coordinate 7 false,.physical 14,.physical 4,.physical 16,.physical 17,.physical 20,.physical 9,.physical 3,.physical 15,.physical 10,.physical 24,.physical 13,.physical 23,.physical 18,.physical 2,.physical 11,.physical 6,.physical 19,.physical 26,.physical 7,.physical 32,.physical 33,.physical 34,.physical 35,.physical 40,.physical 41,.physical 36,.physical 42,.physical 0,.physical 43,.physical 1,.physical 37,.physical 38,.physical 44,.physical 39,.physical 8,.physical 30,.physical 31],
   [(9,[0,1]),
    (1,[2,3]),
    (2,[3,4]),
    (59,[0,0,5]),
    (23,[0,5,6]),
    (6,[0,1,7]),
    (5,[0,4,8]),
    (5,[0,1,8]),
    (45,[0,5,9]),
    (39,[0,1,10]),
    (22,[0,4,11]),
    (3,[0,12,13]),
    (1,[0,12,14]),
    (2,[1,6,6]),
    (24,[1,6,7]),
    (34,[1,6,8]),
    (2,[4,6,9]),
    (11,[2,6,10]),
    (11,[1,6,15]),
    (2,[6,14,15]),
    (1,[6,12,16]),
    (2,[6,14,17]),
    (1,[3,8,18]),
    (9,[2,3,18]),
    (3,[3,4,18]),
    (1,[7,11,19]),
    (3,[1,7,20]),
    (33,[1,7,21]),
    (54,[8,8,22]),
    (20,[8,11,19]),
    (19,[8,19,23]),
    (1,[4,8,24]),
    (3,[8,16,25]),
    (1,[2,8,26]),
    (2,[4,8,26]),
    (8,[2,8,13]),
    (1,[2,8,22]),
    (36,[4,8,22]),
    (3,[4,8,16]),
    (3,[8,11,27]),
    (1,[8,22,27]),
    (1,[4,19,28]),
    (3,[11,19,28]),
    (1,[2,19,20]),
    (28,[5,19,20]),
    (1,[11,19,25]),
    (1,[19,23,25]),
    (11,[11,19,21]),
    (15,[4,5,19]),
    (1,[13,14,24]),
    (1,[2,12,20]),
    (2,[1,4,20]),
    (28,[1,20,29]),
    (20,[1,9,10]),
    (1,[4,9,12]),
    (2,[1,4,9]),
    (2,[9,12,27]),
    (1,[9,11,12]),
    (15,[9,29,29]),
    (2,[2,14,25]),
    (13,[2,4,26]),
    (2,[1,4,21]),
    (20,[1,13,21]),
    (1,[13,14,21]),
    (2,[2,2,4]),
    (9,[2,4,4]),
    (3,[2,4,27]),
    (1,[2,4,12]),
    (10,[2,11,16]),
    (3,[2,3,29]),
    (2,[4,11,30]),
    (3,[4,11,16]),
    (1,[4,14,30]),
    (2,[4,16,22]),
    (3,[12,27,29]),
    (1,[14,17,23]),
    (1,[1,31]),
    (7,[19,32]),
    (10,[2,33]),
    (17,[34]),
    (43,[0,34]),
    (58,[6,34]),
    (3,[20,34]),
    (48,[9,34]),
    (100,[21,34]),
    (12,[15,34]),
    (5,[2,35]),
    (2,[4,35]),
    (3,[11,35]),
    (19,[29,35]),
    (1,[12,35]),
    (14,[17,35]),
    (9,[5,35]),
    (1,[36]),
    (3,[6,36]),
    (2,[9,36]),
    (3,[29,36]),
    (2,[14,37]),
    (3,[7,38]),
    (2,[24,38]),
    (8,[29,38]),
    (4,[12,38]),
    (3,[5,38]),
    (15,[39]),
    (28,[8,39]),
    (20,[21,39]),
    (17,[15,39]),
    (27,[40]),
    (38,[7,40]),
    (1,[2,40]),
    (2,[12,40]),
    (4,[30,40]),
    (1,[13,40]),
    (28,[5,40]),
    (24,[41]),
    (1,[7,41]),
    (39,[8,41]),
    (3,[28,41]),
    (4,[24,41]),
    (19,[21,41]),
    (2,[2,41]),
    (4,[19,42]),
    (4,[1,43]),
    (3,[3,44]),
    (17,[9,45]),
    (30,[1,46]),
    (2,[1,47]),
    (5,[48]),
    (2,[2,48]),
    (1,[13,48]),
    (1,[14,49]),
    (9,[1,50]),
    (1,[14,51]),
    (27,[1,52]),
    (1,[0,53]),
    (4,[6,53]),
    (2,[7,53]),
    (1,[20,53]),
    (1,[29,53]),
    (6,[14,54]),
    (6,[14,55]),
    (6,[1,56]),
    (37,[14,57]),
    (72,[1,58]),
    (2,[14,59]),
    (3,[14,60]),
    (3,[8,61]),
    (12,[2,61]),
    (2,[14,62]),
    (5,[14,63]),
    (1,[14,64]),
    (2,[12,65]),
    (3,[14,66]),
    (7,[14,67])]⟩

theorem terminalRootpmmpmpmp_checked : combinationRootpmmpmpmp.check polynomialsRootpmmpmpmp boxRootpmmpmpmp = true := by decide +kernel

theorem caseRootpmmpmpmp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmmpmpmp) : False :=
  Combination.false_of_check (boxRootpmmpmpmp_sound S hp) (factorsRootpmmpmpmp_sound S hp) terminalRootpmmpmpmp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
