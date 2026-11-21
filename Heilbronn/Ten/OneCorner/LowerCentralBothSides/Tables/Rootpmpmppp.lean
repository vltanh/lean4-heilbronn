module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1

/-! Exact signed and affine deductions for rootpmpmppp. -/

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

def pathRootpmpmppp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) true,Bracket.fact (1,7,8) false,Bracket.fact (0,5,7) true,Bracket.fact (2,4,6) true,Bracket.fact (0,3,5) true]

def inputRootpmpmppp : Box := [((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

theorem inputRootpmpmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmppp) : inputRootpmpmppp.Holds x := by
  exact containsBox_sound (inner := boundsList) (by decide +kernel) S.base_box


def traceRootpmpmppp : List SignStep := [
   .extreme 8 3 true ⟨(0,1,6),[],3,Bracket.fact (6,0,3) true⟩,
   .extreme 2 8 true ⟨(0,1,7),[],8,Bracket.fact (7,0,8) true⟩,
   .extreme 8 3 true ⟨(0,2,5),[],3,Bracket.fact (2,5,3) false⟩,
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 4 9 true ⟨(2,3,5),[],9,Bracket.fact (3,5,9) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 3 4 true ⟨(2,6,8),[],4,Bracket.fact (6,8,4) true⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .extreme 9 1 true ⟨(3,4,5),[],1,Bracket.fact (4,5,1) false⟩,
   .extreme 0 2 true ⟨(3,5,8),[],0,Bracket.fact (5,8,0) false⟩,
   .extreme 0 2 true ⟨(3,6,8),[],0,Bracket.fact (6,8,0) false⟩,
   .extreme 9 1 true ⟨(3,6,8),[],1,Bracket.fact (6,8,1) false⟩,
   .extreme 0 2 true ⟨(4,5,9),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(4,5,9),[],8,Bracket.fact (4,5,8) true⟩,
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩,
   .extreme 2 8 true ⟨(4,7,9),[],8,Bracket.fact (4,7,8) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,6,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .capacity ⟨(1,3,4),[6],7,Bracket.fact (1,3,7) false⟩ true (157/250) .box,
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) false),
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨5,0,1,3,7⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨7,0,1,5,6⟩ (Bracket.fact (7,5,6) true)]

def tableRootpmpmppp : List SFact := conclusions (initial ++ pathRootpmpmppp) traceRootpmpmppp

theorem signsRootpmpmppp_checked :
    replaySigns inputRootpmpmppp (initial ++ pathRootpmpmppp) traceRootpmpmppp = some tableRootpmpmppp := by decide +kernel

theorem signsRootpmpmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmppp) : AllHold (SFact.Holds V) tableRootpmpmppp :=
  S.stage_signs hp (inputRootpmpmppp_sound S hp) signsRootpmpmppp_checked

def seedsRootpmpmppp : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.cost (0,1,3) false [5,7],(347/500)),
   (.cost (0,1,7) false [],(93/1000)),
   (.cost (0,1,8) false [5],(279/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,3) true,(8649/62500)),
   (.floor (0,2,4) true,(93/250)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,7) true [5],(279/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,3,5) true [],(93/1000)),
   (.cost (0,3,7) true [5],(279/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.cost (0,7,8) false [5],(279/1000)),
   (.floor (1,2,3) true,(93/250)),
   (.cost (1,2,4) true [6,7],(347/500)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,7) true [],(93/1000)),
   (.cost (1,3,4) true [6],(279/1000)),
   (.cost (1,3,5) false [7],(279/1000)),
   (.cost (1,3,6) true [],(93/1000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.cost (1,4,6) false [],(93/1000)),
   (.cost (1,4,8) false [6,7],(347/500)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,6) true [7],(279/1000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.cost (1,6,8) false [7],(279/1000)),
   (.cost (1,7,8) false [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,4,6) true [],(93/1000)),
   (.cost (2,4,8) false [],(93/1000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (4,6,8) true [],(93/1000)),
   (.cap (0,1,3) false .box,(897/1000)),
   (.cap (0,2,4) true .box,(897/1000)),
   (.cap (1,3,4) true .box,(157/250)),
   (.cap (1,3,8) false .box,(237203/299000)),
   (.cap (1,4,8) false .box,(217171/250000))]

def ancestorsRootpmpmppp : Array Endpoint := #[
   ]

theorem seedsRootpmpmppp_checked :
    (seedsRootpmpmppp.all (fun (b,v) => b.check inputRootpmpmppp tableRootpmpmppp ancestorsRootpmpmppp v)) = true := by decide +kernel

def stepsRootpmpmppp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,3) 7)) [37,22,2],⟨37,false,(711/1000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 7)) [37,22,11],⟨17,false,(21/40)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,4) 6)) [39,34,21],⟨146,false,(221/500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [10,2,1,12,42],⟨15,true,(5147/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,7,8⟩)) [22,3,29,1,40],⟨17,true,(114063/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,4,8⟩)) [32,0,16,9,38],⟨128,true,(100879/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,8⟩)) [32,19,35,16,41],⟨234,true,(104167/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,3,8⟩)) [22,14,29,11,43],⟨378,true,(19769/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,1,2,3,4⟩)) [30,24,35,47,40],⟨248,true,(46591/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [17,7,45],⟨12,true,(14447/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,7))) [22,37,46],⟨37,false,(689937/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [49,22,29],⟨138,true,(56969/200000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [19],⟨123,false,(721/1000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [16],⟨234,false,(153/500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [10,46,1,12,52],⟨15,true,(54461/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [18,1,22,51,54],⟨17,true,(63393/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,7⟩)) [16,22,18,19,54],⟨147,true,(1961/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,4,8⟩)) [50,51,16,9,38],⟨128,true,(6373/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [48,59,30,16,54],⟨248,true,(104249/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [30,1,53,5,54],⟨38,true,(36047/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,7,8⟩)) [22,61,53,11,37],⟨378,true,(51773/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,8⟩)) [60,19,35,16,41],⟨234,true,(5389/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [17,7,56],⟨12,true,(147461/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,7))) [22,37,57],⟨37,false,(338607/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [62,22,29],⟨138,true,(144773/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [10,57,1,12,65],⟨15,true,(28179/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [18,1,22,64,54],⟨17,true,(63779/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,4,8⟩)) [60,64,16,9,38],⟨128,true,(26557/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [63,69,30,16,54],⟨248,true,(105397/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [30,1,66,5,54],⟨38,true,(14509/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,7,8⟩)) [22,71,66,11,37],⟨378,true,(52551/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,8⟩)) [70,19,35,16,41],⟨234,true,(108149/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [17,7,67],⟨12,true,(74679/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,7))) [22,37,68],⟨37,false,(338221/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [72,22,29],⟨138,true,(145551/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [10,68,1,12,75],⟨15,true,(112951/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [18,1,22,74,54],⟨17,true,(128047/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,4,8⟩)) [70,74,16,9,38],⟨128,true,(26763/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [73,79,30,16,54],⟨248,true,(52787/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [30,1,76,5,54],⟨38,true,(145389/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,7,8⟩)) [22,81,76,11,37],⟨378,true,(105617/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,8⟩)) [80,19,35,16,41],⟨234,true,(54103/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [17,7,77],⟨12,true,(298951/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,7))) [22,37,78],⟨37,false,(675953/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [82,22,29],⟨138,true,(291617/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [10,78,1,12,85],⟨15,true,(1131/10000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,4,8⟩)) [80,84,16,9,38],⟨128,true,(53569/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [83,88,30,16,54],⟨248,true,(26399/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [30,1,86,5,54],⟨38,true,(9093/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,7,8⟩)) [22,90,86,11,37],⟨378,true,(105787/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,8⟩)) [89,19,35,16,41],⟨234,true,(108213/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [17,7,87],⟨12,true,(2991/10000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [91,22,29],⟨138,true,(291787/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [18,1,22,93,54],⟨17,true,(128097/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,4,8⟩)) [89,93,16,9,38],⟨128,true,(107163/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [92,96,30,16,54],⟨248,true,(105601/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [30,1,94,5,54],⟨38,true,(145521/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,7,8⟩)) [22,98,94,11,37],⟨378,true,(105843/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,8⟩)) [97,19,35,16,41],⟨234,true,(21643/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,7))) [22,37,95],⟨37,false,(675903/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [99,22,29],⟨138,true,(291843/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [100],⟨124,false,(178357/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [10,95,1,12,101],⟨15,true,(22623/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [30,1,102,5,54],⟨38,true,(145531/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,7,8⟩)) [22,105,102,11,37],⟨378,true,(52931/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [17,7,104],⟨12,true,(59823/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [106,22,29],⟨138,true,(145931/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [18,1,22,107,54],⟨17,true,(128099/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,4,8⟩)) [97,107,16,9,38],⟨128,true,(107167/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [100,110,30,16,54],⟨248,true,(52801/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [30,1,108,5,54],⟨38,true,(29107/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,7,8⟩)) [22,112,108,11,37],⟨378,true,(26467/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 2 1 4 6 8)) [23,9,36,107,28,6,41],⟨26,true,(10091/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [27,109,13],⟨16,true,(314099/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [113,22,29],⟨138,true,(72967/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [30,1,116,5,54],⟨38,true,(2274/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,7,8⟩)) [22,117,116,11,37],⟨378,true,(10587/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [118,22,29],⟨138,true,(29187/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,7,8⟩)) [22,117,119,11,37],⟨378,true,(105871/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [120,22,29],⟨138,true,(291871/1000000)⟩⟩]

def recordsRootpmpmppp : Array Endpoint := recordsThrough seedsRootpmpmppp stepsRootpmpmppp 80

theorem recordsRootpmpmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmppp) : RecordsHold A recordsRootpmpmppp := by
  have hsigns := signsRootpmpmppp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmpmppp_sound S hp) records_empty seedsRootpmpmppp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmpmppp stepsRootpmpmppp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpmpmppp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpmpmppp stepsRootpmpmppp 48) :=
    S.run_area hsigns h0 (ss := (stepsRootpmpmppp.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootpmpmppp stepsRootpmpmppp 72) :=
    S.run_area hsigns h1 (ss := (stepsRootpmpmppp.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootpmpmppp stepsRootpmpmppp 80) :=
    S.run_area hsigns h2 (ss := (stepsRootpmpmppp.drop 72).take 8) (by decide +kernel)
  exact h3

def factorsRootpmpmppp : List PhysicalFactor := [
   ⟨.quadArea (1,2,8,3) true (.original (.scalar 54)) [7] 110 15 121 30,[((-27144003/1000000000),[]),((-32/125),[0,1]),((32/125),[0,10]),((-93/200),[1,2]),((721/1000),[1,11]),((93/200),[2,10]),((-93/200),[11])]⟩,
   ⟨.quadArea (1,2,8,4) true (.original (.scalar 103)) [6,7] 110 16 24 111,[((-18321947/250000000),[]),((-45309/500000),[0,1]),((45309/500000),[0,10]),((-801167/1000000),[1]),((178357/200000),[1,11]),((-801167/1000000),[3,11]),((801167/1000000),[10])]⟩,
   ⟨.endpoint (2,3,4) true 55,[((-347/500),[]),(1,[1]),((-1),[1,2]),(1,[2,3])]⟩,
   ⟨.endpoint (1,2,3) true 54,[((721/1000),[]),((-1),[0]),(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.endpoint (1,4,6) false 44,[((221/500),[]),((-1),[0,3]),(1,[0,6]),(1,[3,7]),((-1),[6])]⟩,
   ⟨.endpoint (0,1,7) false 43,[((21/40),[]),((-1),[0,8])]⟩,
   ⟨.endpoint (2,3,8) false 30,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,4,6) true 31,[((-93/1000),[]),(1,[1]),((-1),[1,7]),(1,[3,7]),((-1),[6])]⟩,
   ⟨.endpoint (2,7,9) false 33,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (1,2,4) true 16,[((-347/500),[]),((-1),[0,1]),(1,[0,3]),(1,[1])]⟩,
   ⟨.endpoint (1,2,5) false 17,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,3,4) true 19,[((721/1000),[]),((-1),[0]),(1,[0,3]),((-1),[2,3])]⟩,
   ⟨.endpoint (1,3,7) false 22,[((-93/1000),[]),(1,[0]),((-1),[0,8]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.endpoint (1,3,8) false 121,[((-291871/1000000),[]),(1,[0]),((-1),[0,10]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (1,3,5) false 20,[((-279/1000),[]),(1,[0]),((-1),[0,4]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (1,3,6) true 21,[((-93/1000),[]),((-1),[0]),(1,[0,6]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (1,4,7) false 58,[((-1961/15625),[]),(1,[0,3]),((-1),[0,8]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (1,4,8) false 24,[((-347/500),[]),(1,[0,3]),((-1),[0,10]),((-1),[3,11]),(1,[10])]⟩,
   ⟨.endpoint (1,4,9) true 25,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,8) false 29,[((-93/1000),[]),(1,[0,8]),((-1),[0,10]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (1,5,6) true 26,[((-279/1000),[]),((-1),[0,4]),(1,[0,6]),(1,[4,7]),((-1),[5,6])]⟩,
   ⟨.endpoint (1,6,7) false 27,[((-93/1000),[]),(1,[0,6]),((-1),[0,8]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (0,2,7) true 8,[((-279/1000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 9,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 7,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,2,6) true 114,[((-10091/62500),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,3,7) true 11,[((-279/1000),[]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (0,3,5) true 10,[((-93/1000),[]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (0,1,3) false 1,[((-347/500),[]),(1,[0])]⟩,
   ⟨.endpoint (0,1,9) false 4,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 104,[((-22623/200000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,1,6) false 115,[((-314099/1000000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,5,7) true 12,[((-93/1000),[]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.relation (.quad (1,8,3,6) [7] false) true,[((-449/1000),[]),(1,[0,6]),((-1),[0,10]),((-1),[2,6]),(1,[2,10]),(1,[7]),((-1),[11])]⟩,
   ⟨.relation (.quad (1,5,6,9) [7] false) true,[((-449/1000),[]),((-1),[0,4]),(1,[0,12]),(1,[4,7]),((-1),[5,6]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.quadSupport (1,2,8,3) true (.original (.scalar 54)) [7] (.opposite [7] [] (149/20)),[((-563/20000),[0,1]),((563/20000),[0,10]),((-13857/20000),[1,2]),((721/1000),[1,11]),((13857/20000),[2,10]),((-13857/20000),[11])]⟩,
   ⟨.quadSupport (4,1,2,8) false (.original (.contact 1)) [6,7] (.standard 1),[(1,[0,1,3]),((-1),[0,1,10]),((-53103/62500),[0,3]),((53103/62500),[0,10]),((-53103/62500),[1]),((-1),[1,3,11]),(1,[1,10]),((53103/62500),[1,11])]⟩]

def polynomialsRootpmpmppp : List Polynomial := factorsRootpmpmppp.map PhysicalFactor.polynomial

theorem factorsRootpmpmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmppp) : ∀ p ∈ polynomialsRootpmpmppp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmpmppp_sound S hp) (signsRootpmpmppp_sound S hp) (recordsRootpmpmppp_sound S hp)
  decide +kernel

def midRootpmpmppp : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((31/299),(621837/1000000)),((31/299),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((31/299),(157181/250000)),((31/299),(65087/125000)),((32071/40000),1)]

def boxRootpmpmppp : Box := [((347/500),(875177/1000000)),((663523/1000000),(53207/62500)),((96409/250000),(7347/10000)),((663523/1000000),(53207/62500)),((160019/1000000),(297279/500000)),((154709/1000000),(31563/62500)),((393777/1000000),(94789/125000)),((553163/1000000),(864527/1000000)),((174723/1000000),(639409/1000000)),((179821/500000),(750083/1000000)),((105017/125000),1),((109243/1000000),(238233/1000000)),((53131/500000),(65087/125000)),((420719/500000),1)]

def cutsRootpmpmppp : List Cut := [
   ⟨23,11,true,(105749/1000000)⟩,
   ⟨28,0,true,(347/500)⟩,
   ⟨29,12,true,(10571/100000)⟩,
   ⟨2,3,true,(380947/1000000)⟩,
   ⟨3,2,false,(758873/1000000)⟩,
   ⟨9,3,true,(122447/200000)⟩,
   ⟨13,11,false,(505027/1000000)⟩,
   ⟨17,3,true,(329791/500000)⟩,
   ⟨17,11,false,(252811/1000000)⟩,
   ⟨11,2,false,(91867/125000)⟩,
   ⟨18,13,true,(83653/100000)⟩,
   ⟨24,5,true,(105749/1000000)⟩,
   ⟨30,4,true,(64287/500000)⟩,
   ⟨25,7,true,(183589/1000000)⟩,
   ⟨31,6,true,(89257/250000)⟩,
   ⟨4,7,true,(94757/500000)⟩,
   ⟨22,9,true,(317247/1000000)⟩,
   ⟨5,8,false,(151297/200000)⟩,
   ⟨16,9,false,(854679/1000000)⟩,
   ⟨8,8,false,(672629/1000000)⟩,
   ⟨15,7,true,(508267/1000000)⟩,
   ⟨32,4,true,(130431/1000000)⟩,
   ⟨7,6,false,(19661/25000)⟩,
   ⟨27,5,true,(1769/12500)⟩,
   ⟨14,5,false,(581871/1000000)⟩,
   ⟨20,5,false,(522471/1000000)⟩,
   ⟨12,9,false,(47591/62500)⟩,
   ⟨26,9,true,(85999/250000)⟩,
   ⟨21,9,false,(379061/500000)⟩,
   ⟨33,1,true,(329791/500000)⟩,
   ⟨36,10,true,(140523/200000)⟩,
   ⟨0,10,true,(702749/1000000)⟩,
   ⟨1,10,true,(1161/1600)⟩,
   ⟨37,10,true,(6183/8000)⟩,
   ⟨34,7,true,(132107/250000)⟩,
   ⟨35,6,true,(363301/1000000)⟩,
   ⟨6,1,false,(852191/1000000)⟩,
   ⟨6,2,true,(189471/500000)⟩,
   ⟨6,10,true,(167021/200000)⟩,
   ⟨10,4,false,(152349/250000)⟩,
   ⟨8,8,false,(645159/1000000)⟩,
   ⟨15,7,true,(21569/40000)⟩,
   ⟨19,9,true,(35091/100000)⟩,
   ⟨32,4,true,(155287/1000000)⟩,
   ⟨7,6,false,(782749/1000000)⟩,
   ⟨27,5,true,(37961/250000)⟩,
   ⟨20,5,false,(260151/500000)⟩,
   ⟨21,9,false,(189387/250000)⟩,
   ⟨33,3,false,(852191/1000000)⟩,
   ⟨35,6,true,(382671/1000000)⟩,
   ⟨23,11,true,(10913/100000)⟩,
   ⟨6,1,false,(13303/15625)⟩,
   ⟨6,2,true,(382323/1000000)⟩,
   ⟨6,10,true,(13073/15625)⟩,
   ⟨17,3,true,(132679/200000)⟩,
   ⟨17,11,false,(14919/62500)⟩,
   ⟨11,2,false,(7347/10000)⟩,
   ⟨18,0,false,(109427/125000)⟩,
   ⟨18,13,true,(13142/15625)⟩,
   ⟨10,4,false,(14937/25000)⟩,
   ⟨8,8,false,(160587/250000)⟩,
   ⟨15,7,true,(108607/200000)⟩,
   ⟨19,9,true,(2849/8000)⟩,
   ⟨32,4,true,(78893/500000)⟩,
   ⟨7,6,false,(759083/1000000)⟩,
   ⟨27,5,true,(6133/40000)⟩,
   ⟨20,5,false,(126401/250000)⟩,
   ⟨21,9,false,(375197/500000)⟩,
   ⟨33,1,true,(132679/200000)⟩,
   ⟨33,3,false,(13303/15625)⟩,
   ⟨35,6,true,(387841/1000000)⟩,
   ⟨23,11,true,(6827/62500)⟩,
   ⟨29,12,true,(21247/200000)⟩,
   ⟨6,1,false,(53207/62500)⟩,
   ⟨6,2,true,(4819/12500)⟩,
   ⟨6,10,true,(420011/500000)⟩,
   ⟨17,3,true,(66351/100000)⟩,
   ⟨17,11,false,(59569/250000)⟩,
   ⟨18,0,false,(175039/200000)⟩,
   ⟨18,13,true,(420707/500000)⟩,
   ⟨10,4,false,(59591/100000)⟩,
   ⟨8,8,false,(160143/250000)⟩,
   ⟨15,7,true,(276419/500000)⟩,
   ⟨19,9,true,(358787/1000000)⟩,
   ⟨32,4,true,(31927/200000)⟩,
   ⟨7,6,false,(379191/500000)⟩,
   ⟨27,5,true,(77271/500000)⟩,
   ⟨20,5,false,(505061/1000000)⟩,
   ⟨21,9,false,(187527/250000)⟩,
   ⟨33,1,true,(66351/100000)⟩,
   ⟨33,3,false,(53207/62500)⟩,
   ⟨35,6,true,(393407/1000000)⟩,
   ⟨23,11,true,(109243/1000000)⟩,
   ⟨29,12,true,(53131/500000)⟩,
   ⟨6,2,true,(617/1600)⟩,
   ⟨6,10,true,(6721/8000)⟩,
   ⟨17,3,true,(663523/1000000)⟩,
   ⟨17,11,false,(238233/1000000)⟩,
   ⟨18,0,false,(875177/1000000)⟩,
   ⟨18,13,true,(420719/500000)⟩,
   ⟨10,4,false,(3717/6250)⟩,
   ⟨8,8,false,(159923/250000)⟩,
   ⟨15,7,true,(553133/1000000)⟩,
   ⟨19,9,true,(359449/1000000)⟩,
   ⟨32,4,true,(159979/1000000)⟩,
   ⟨7,6,false,(94789/125000)⟩,
   ⟨27,5,true,(154691/1000000)⟩,
   ⟨20,5,false,(31563/62500)⟩,
   ⟨21,9,false,(750083/1000000)⟩,
   ⟨33,1,true,(663523/1000000)⟩,
   ⟨35,6,true,(393741/1000000)⟩,
   ⟨6,2,true,(96409/250000)⟩,
   ⟨6,10,true,(105017/125000)⟩,
   ⟨10,4,false,(37161/62500)⟩,
   ⟨8,8,false,(639473/1000000)⟩,
   ⟨15,7,true,(553163/1000000)⟩,
   ⟨19,9,true,(179803/500000)⟩,
   ⟨32,4,true,(160019/1000000)⟩,
   ⟨27,5,true,(154709/1000000)⟩,
   ⟨35,6,true,(393777/1000000)⟩,
   ⟨10,4,false,(297279/500000)⟩,
   ⟨8,8,false,(639421/1000000)⟩,
   ⟨19,9,true,(179821/500000)⟩,
   ⟨8,8,false,(639409/1000000)⟩]

theorem midRootpmpmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmppp) : midRootpmpmppp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmpmppp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmpmppp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppp) (by decide +kernel) hp))
  exact b20

theorem boxRootpmpmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmppp) : boxRootpmpmppp.Holds x := by
  have hb := midRootpmpmppp_sound S hp
  have hf := factorsRootpmpmppp_sound S hp
  have b0 : Box.Holds [((347/500),(10997/12500)),((329791/500000),(879439/1000000)),((93/250),(91867/125000)),((329791/500000),(10993/12500)),((130431/1000000),(621837/1000000)),((1769/12500),(522471/1000000)),((89257/250000),(19661/25000)),((508267/1000000),(864527/1000000)),((174723/1000000),(672629/1000000)),((85999/250000),(379061/500000)),((702749/1000000),1),((105749/1000000),(252811/1000000)),((10571/100000),(65087/125000)),((83653/100000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmpmppp.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((347/500),(109427/125000)),((329791/500000),(13303/15625)),((382323/1000000),(7347/10000)),((132679/200000),(852191/1000000)),((78893/500000),(14937/25000)),((37961/250000),(260151/500000)),((382671/1000000),(782749/1000000)),((108607/200000),(864527/1000000)),((174723/1000000),(160587/250000)),((2849/8000),(189387/250000)),((13073/15625),1),((10913/100000),(14919/62500)),((10571/100000),(65087/125000)),((13142/15625),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpmpmppp.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((347/500),(175039/200000)),((66351/100000),(53207/62500)),((617/1600),(7347/10000)),((66351/100000),(53207/62500)),((31927/200000),(59591/100000)),((77271/500000),(505061/1000000)),((393407/1000000),(379191/500000)),((276419/500000),(864527/1000000)),((174723/1000000),(160143/250000)),((358787/1000000),(187527/250000)),((6721/8000),1),((109243/1000000),(59569/250000)),((53131/500000),(65087/125000)),((420707/500000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootpmpmppp.drop 64).take 32) (by decide +kernel)
  have b3 : Box.Holds [((347/500),(875177/1000000)),((663523/1000000),(53207/62500)),((96409/250000),(7347/10000)),((663523/1000000),(53207/62500)),((160019/1000000),(297279/500000)),((154709/1000000),(31563/62500)),((393777/1000000),(94789/125000)),((553163/1000000),(864527/1000000)),((174723/1000000),(639409/1000000)),((179821/500000),(750083/1000000)),((105017/125000),1),((109243/1000000),(238233/1000000)),((53131/500000),(65087/125000)),((420719/500000),1)] x :=
    refineBox_sound b2 hf (cs := (cutsRootpmpmppp.drop 96).take 28) (by decide +kernel)
  exact b3

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
