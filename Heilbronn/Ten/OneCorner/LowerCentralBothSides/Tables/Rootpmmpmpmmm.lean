module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmpmm

/-! Exact signed and affine deductions for rootpmmpmpmmm. -/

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

def pathRootpmmpmpmmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) false,Bracket.fact (5,7,9) true,Bracket.fact (2,4,6) false,Bracket.fact (4,5,7) false,Bracket.fact (1,6,7) false]

def inputRootpmmpmpmmm : Box := [((347/500),(850871/1000000)),((347/500),(850871/1000000)),((465297/1000000),(850871/1000000)),((20661/50000),(146581/200000)),((47551/200000),(262371/500000)),((109299/1000000),(22093/62500)),((143551/250000),(171459/200000)),((205333/1000000),(757871/1000000)),((234771/1000000),(593641/1000000)),((327899/1000000),(850871/1000000)),((842607/1000000),1),((109299/1000000),(10939/20000)),((109299/1000000),(419669/1000000)),((21663/25000),1)]

theorem inputRootpmmpmpmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpmmm) : inputRootpmmpmpmmm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmpmpmm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmpmmm) (by decide +kernel) hp))) (boxRootpmmpmpmm_sound S (scope_sound (earlier := pathRootpmmpmpmm) (later := pathRootpmmpmpmmm) (by decide +kernel) hp))
  exact b₀

def traceRootpmmpmpmmm : List SignStep := [
   .box (0,4,5) false (266476533/12500000000),
   .box (0,4,6) false (-3751310949/200000000000),
   .box (0,5,9) true (-7208938391/125000000000),
   .box (0,6,9) true (-179504285381/1000000000000),
   .box (0,7,8) false (48401952257/1000000000000),
   .box (1,3,5) false (-110250965187/500000000000),
   .box (1,4,5) false (-2668242483/12500000000),
   .box (1,5,6) true (30450373233/500000000000),
   .box (1,5,8) true (9949688679/500000000000),
   .box (2,3,5) true (-56100366813/500000000000),
   .box (2,4,5) true (-218767623/3125000000),
   .box (2,5,6) false (30833418539/1000000000000),
   .box (2,5,9) false (1875604529/31250000000),
   .box (3,5,9) false (-255570669313/1000000000000),
   .box (4,5,6) true (45476420187/500000000000),
   .box (4,5,8) true (-82615953287/500000000000),
   .box (5,6,9) true (36174368881/1000000000000),
   .box (5,7,8) false (88355504637/1000000000000),
   .box (5,8,9) true (-61628305953/1000000000000),
   .extreme 4 9 true ⟨(0,5,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 8 3 true ⟨(1,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩,
   .extreme 2 8 true ⟨(4,7,9),[],8,Bracket.fact (4,7,8) true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,3,7) false),
   .plucker ⟨2,0,4,6,7⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨4,1,2,6,7⟩ (Bracket.fact (4,6,7) false),
   .plucker ⟨5,0,3,4,7⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨5,1,4,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false)]

def tableRootpmmpmpmmm : List SFact := conclusions (initial ++ pathRootpmmpmpmmm) traceRootpmmpmpmmm

theorem signsRootpmmpmpmmm_checked :
    replaySigns inputRootpmmpmpmmm (initial ++ pathRootpmmpmpmmm) traceRootpmmpmpmmm = some tableRootpmmpmpmmm := by decide +kernel

theorem signsRootpmmpmpmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpmmm) : AllHold (SFact.Holds V) tableRootpmmpmpmmm :=
  S.stage_signs hp (inputRootpmmpmpmmm_sound S hp) signsRootpmmpmpmmm_checked

def seedsRootpmmpmpmmm : List (Seed × ℚ) := [
   (.floor (0,1,2) false,(120409/250000)),
   (.floor (0,1,3) false,(347/500)),
   (.floor (0,1,5) false,(16500197/100000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.ancestor ⟨23,true,(164841/500000)⟩ 0,(164841/500000)),
   (.floor (0,2,4) true,(347/500)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,9) true [5,7],(347/500)),
   (.floor (0,3,4) true,(75278477949/200000000000)),
   (.cost (0,3,5) false [],(93/1000)),
   (.floor (0,3,9) true,(509435818301/1000000000000)),
   (.ancestor ⟨45,true,(68749/500000)⟩ 1,(68749/500000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.floor (1,2,4) true,(22754622031/50000000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,6) true [7],(279/1000)),
   (.cost (1,2,7) true [],(93/1000)),
   (.cost (1,2,9) true [7],(279/1000)),
   (.floor (1,3,4) true,(149129/1000000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (2,3,4) true [6],(279/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.floor (2,3,9) true,(164930129037/500000000000)),
   (.cost (2,4,6) false [],(93/1000)),
   (.ancestor ⟨249,true,(163291/1000000)⟩ 2,(163291/1000000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,5,7) false [],(93/1000)),
   (.cost (2,5,9) false [7],(279/1000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.floor (3,4,5) true,(203723262667/1000000000000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.ancestor ⟨347,true,(118603/1000000)⟩ 3,(118603/1000000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,6,9) false [],(93/1000)),
   (.cost (4,5,7) false [],(93/1000)),
   (.cost (4,5,9) false [7],(279/1000)),
   (.cost (5,6,7) true [],(93/1000)),
   (.cost (5,7,9) true [],(93/1000)),
   (.cap (0,1,4) false .box,(124721522051/200000000000)),
   (.cap (0,2,3) true .box,(723981458641/1000000000000)),
   (.cap (0,2,4) true .box,(850871/1000000)),
   (.cap (0,2,9) true .box,(850871/1000000)),
   (.cap (0,3,9) true .box,(949143503197/1000000000000)),
   (.ancestor ⟨59,false,(478871/1000000)⟩ 4,(478871/1000000)),
   (.cap (1,2,3) true .box,(850871/1000000)),
   (.ancestor ⟨124,false,(721/1000)⟩ 5,(721/1000)),
   (.cap (1,5,6) true .box,(30681737637/50000000000)),
   (.cap (2,3,4) true .box,(27245377969/50000000000)),
   (.ancestor ⟨235,false,(268991/500000)⟩ 6,(268991/500000)),
   (.cap (2,3,9) true .box,(803505124571/1000000000000)),
   (.cap (3,5,9) false .box,(774191756577/1000000000000)),
   (.cap (4,5,9) false .box,(277723243903/500000000000))]

def ancestorsRootpmmpmpmmm : Array Endpoint := #[
   recordAt recordsRootpmmpmpmm 75,
   recordAt recordsRootpmmpmpmm 40,
   recordAt recordsRootpmmpmpmm 59,
   recordAt recordsRootpmmpmpmm 55,
   recordAt recordsRootpmmpmpmm 38,
   recordAt recordsRootpmmpmpmm 50,
   recordAt recordsRootpmmpmpmm 37]

theorem seedsRootpmmpmpmmm_checked :
    (seedsRootpmmpmpmmm.all (fun (b,v) => b.check inputRootpmmpmpmmm tableRootpmmpmpmmm ancestorsRootpmmpmpmmm v)) = true := by decide +kernel

theorem ancestorsRootpmmpmpmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpmmm) : RecordsHold A ancestorsRootpmmpmpmmm := by
  intro i hi
  have h : i < 7 := hi
  interval_cases i
  · exact S.area_record (recordsRootpmmpmpmm_sound S (scope_sound (earlier := pathRootpmmpmpmm) (later := pathRootpmmpmpmmm) (by decide +kernel) hp)) 75
  · exact S.area_record (recordsRootpmmpmpmm_sound S (scope_sound (earlier := pathRootpmmpmpmm) (later := pathRootpmmpmpmmm) (by decide +kernel) hp)) 40
  · exact S.area_record (recordsRootpmmpmpmm_sound S (scope_sound (earlier := pathRootpmmpmpmm) (later := pathRootpmmpmpmmm) (by decide +kernel) hp)) 59
  · exact S.area_record (recordsRootpmmpmpmm_sound S (scope_sound (earlier := pathRootpmmpmpmm) (later := pathRootpmmpmpmmm) (by decide +kernel) hp)) 55
  · exact S.area_record (recordsRootpmmpmpmm_sound S (scope_sound (earlier := pathRootpmmpmpmm) (later := pathRootpmmpmpmmm) (by decide +kernel) hp)) 38
  · exact S.area_record (recordsRootpmmpmpmm_sound S (scope_sound (earlier := pathRootpmmpmpmm) (later := pathRootpmmpmpmmm) (by decide +kernel) hp)) 50
  · exact S.area_record (recordsRootpmmpmpmm_sound S (scope_sound (earlier := pathRootpmmpmpmm) (later := pathRootpmmpmpmmm) (by decide +kernel) hp)) 37

def stepsRootpmmpmpmmm : List AreaStep := [
   ⟨.ordinary (.relation (.plucker ⟨0,2,3,5,9⟩)) [7,9,6,10,44],⟨59,true,(38647/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [13,22,18,19,50],⟨139,true,(18403/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,5,9⟩)) [27,6,32,4,46],⟨235,true,(36039/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 3 4 5 7)) [34,17,39,13,36,15,50],⟨357,true,(131093/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 0 1 3 9)) [1,42,58,12,3,60,47],⟨157,true,(9527/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 1 2 3 4)) [13,39,25,61,19,31,50],⟨357,true,(145619/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [59,6,9],⟨23,true,(82539/250000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [13],⟨134,false,(153/500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,1,9,true⟩) [44,59,9,6,3,18,58],⟨159,true,(61929/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,2,4,true⟩) [44,59,9,6,45,25],⟨245,false,(596433/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,1,4,false⟩) [46,32,57,6,43,50,22],⟨145,false,(18753/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,3,false⟩) [46,32,57,6,63,27],⟨235,true,(144311/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [49,26,20,16,22,29,37],⟨469,true,(50341/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,6,false⟩) [67,39,61,21,16,28,30],⟨267,true,(4873/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,4,9,false⟩) [51,41,23,61,22,40,69],⟨479,true,(61191/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,1,9,true⟩) [52,35,28,26,18,58,22],⟨169,true,(133999/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,5,7,true⟩) [52,35,28,26,31,62,39],⟨567,true,(5099/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,5),7,0,2,false⟩) [56,42,71,39,5,6,7],⟨27,true,(147127/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 5)) [68,6,9],⟨23,true,(330311/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,6) 7)) [70,17,23],⟨126,true,(12313/40000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [71,39,42],⟨459,true,(154191/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,5,9⟩)) [27,6,32,75,46],⟨235,true,(72181/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,9⟩)) [25,22,37,14,64],⟨249,true,(111553/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 1 3 4 9)) [37,76,22,26,58,28,64],⟨269,true,(166563/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 0 1 3 9)) [1,42,58,12,3,62,47],⟨157,true,(96693/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 1 2 3 4)) [13,39,25,81,19,31,50],⟨357,true,(146169/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [78,6,9],⟨23,true,(165181/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [26,80,38],⟨239,true,(352563/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,3,false⟩) [46,32,57,6,83,84],⟨235,true,(7343/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [49,26,20,76,22,79,37],⟨469,true,(5361/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,6,false⟩) [67,39,81,21,76,28,30],⟨267,true,(31573/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,4,9,false⟩) [51,73,23,81,22,77,86],⟨479,true,(127883/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,5,7,true⟩) [52,35,28,26,31,82,39],⟨567,true,(51037/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 5)) [85,6,9],⟨23,true,(16643/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,6) 7)) [87,17,23],⟨126,true,(78073/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [88,39,42],⟨459,true,(313883/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,5,9⟩)) [84,6,32,90,46],⟨235,true,(147679/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 1 3 4 9)) [37,91,22,26,58,28,64],⟨269,true,(167921/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 1 2 3 9)) [13,86,58,28,18,35,54],⟨146,true,(141939/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 0 1 3 9)) [1,42,58,12,3,82,47],⟨157,true,(96747/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 1 2 3 4)) [13,39,25,96,19,31,50],⟨357,true,(14619/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [93,6,9],⟨23,true,(333679/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [26,94,38],⟨239,true,(353921/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,3,false⟩) [46,32,57,6,98,99],⟨235,true,(2314/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,6,false⟩) [67,39,96,21,91,28,30],⟨267,true,(15873/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,4,9,false⟩) [51,89,23,96,22,92,86],⟨479,true,(64359/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,5,7,true⟩) [52,35,28,26,31,97,39],⟨567,true,(102077/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 5)) [100,6,9],⟨23,true,(20881/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,6) 7)) [101,17,23],⟨126,true,(39123/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [102,39,42],⟨459,true,(157359/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,5,9⟩)) [99,6,32,104,46],⟨235,true,(148233/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 1 3 4 9)) [37,105,22,26,58,28,64],⟨269,true,(168131/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 0 1 3 9)) [1,42,58,12,3,97,47],⟨157,true,(96749/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 1 2 3 4)) [13,39,25,109,19,31,50],⟨357,true,(146191/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [107,6,9],⟨23,true,(334233/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [26,108,38],⟨239,true,(354131/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,3,false⟩) [46,32,57,6,111,112],⟨235,true,(148301/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,6,false⟩) [67,39,109,21,105,28,30],⟨267,true,(31773/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,4,9,false⟩) [51,103,23,109,22,106,86],⟨479,true,(32211/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,5,7,true⟩) [52,35,28,26,31,110,39],⟨567,true,(51039/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 5)) [113,6,9],⟨23,true,(334301/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,6) 7)) [114,17,23],⟨126,true,(78273/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [115,39,42],⟨459,true,(78711/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,5,9⟩)) [112,6,32,117,46],⟨235,true,(148323/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 1 3 4 9)) [37,118,22,26,58,28,64],⟨269,true,(42041/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [120,6,9],⟨23,true,(334323/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [26,121,38],⟨239,true,(88541/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,3,false⟩) [46,32,57,6,122,123],⟨235,true,(74167/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,6,false⟩) [67,39,109,21,118,28,30],⟨267,true,(31777/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,4,9,false⟩) [51,116,23,109,22,119,86],⟨479,true,(128863/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 5)) [124,6,9],⟨23,true,(167167/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,6) 7)) [125,17,23],⟨126,true,(78277/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [126,39,42],⟨459,true,(314863/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,5,9⟩)) [123,6,32,127,46],⟨235,true,(148337/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 1 3 4 9)) [37,128,22,26,58,28,64],⟨269,true,(168169/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 0 1 2 3)) [0,35,127,95,1,28,49],⟨46,true,(184269/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 2 4 5)) [5,42,11,33,6,126,66],⟨79,true,(74873/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [130,6,9],⟨23,true,(334337/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [26,131,38],⟨239,true,(354169/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,3,false⟩) [46,32,57,6,134,135],⟨235,true,(148339/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,4,6,true⟩) [46,32,57,6,132,28,86],⟨456,true,(124481/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,6,false⟩) [67,39,109,21,128,28,30],⟨267,true,(127111/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,4,9,false⟩) [51,116,23,109,22,129,86],⟨479,true,(64433/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 5)) [136,6,9],⟨23,true,(334339/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,6) 7)) [138,17,23],⟨126,true,(313111/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [139,39,42],⟨459,true,(157433/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,5,9⟩)) [135,6,32,140,46],⟨235,true,(7417/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 4 5 9)) [142,1,65,8,22,9,47],⟨145,true,(57691/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 1 3 4 9)) [37,141,22,26,58,28,64],⟨269,true,(16817/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 4)) [13,139,25,24,19,33,50],⟨379,true,(179263/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [143,6,9],⟨23,true,(16717/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [146,110,42],⟨359,true,(209227/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [49,26,20,141,0,147],⟨26,true,(43919/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,4,9,false⟩) [51,116,23,109,22,142,86],⟨479,true,(128867/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,5,9,true⟩) [52,35,28,26,32,148,142],⟨569,true,(154461/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,0,1,true⟩) [55,42,146,110,1,2,3],⟨17,true,(181867/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [150,39,42],⟨459,true,(314867/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 4)) [13,150,25,24,19,33,50],⟨379,true,(2801/15625)⟩⟩]

def recordsRootpmmpmpmmm : Array Endpoint := recordsThrough seedsRootpmmpmpmmm stepsRootpmmpmpmmm 98

theorem recordsRootpmmpmpmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpmmm) : RecordsHold A recordsRootpmmpmpmmm := by
  have hsigns := signsRootpmmpmpmmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmpmpmmm_sound S hp) (ancestorsRootpmmpmpmmm_sound S hp) seedsRootpmmpmpmmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmpmpmmm stepsRootpmmpmpmmm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpmmpmpmmm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpmmpmpmmm stepsRootpmmpmpmmm 48) :=
    S.run_area hsigns h0 (ss := (stepsRootpmmpmpmmm.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootpmmpmpmmm stepsRootpmmpmpmmm 72) :=
    S.run_area hsigns h1 (ss := (stepsRootpmmpmpmmm.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootpmmpmpmmm stepsRootpmmpmpmmm 96) :=
    S.run_area hsigns h2 (ss := (stepsRootpmmpmpmmm.drop 72).take 24) (by decide +kernel)
  have h4 : RecordsHold A (recordsThrough seedsRootpmmpmpmmm stepsRootpmmpmpmmm 98) :=
    S.run_area hsigns h3 (ss := (stepsRootpmmpmpmmm.drop 96).take 2) (by decide +kernel)
  exact h4

def factorsRootpmmpmpmmm : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(1,2,3),6,0,2,false⟩,49,26,20,141,0,0,147⟩,[((-93/1000),[0,1]),((-313111/1000000),[1,2]),((850871/1000000),[1,7])]⟩,
   ⟨.barycentric ⟨⟨(1,5,4),7,4,5,true⟩,67,39,21,109,144,0,0⟩,[((-93/1000),[0,3]),((93/1000),[0,4]),((-63387/125000),[3,5]),((18753/31250),[3,9]),((63387/125000),[4]),((-18753/31250),[4,9]),((18753/31250),[5,8]),((-18753/31250),[8])]⟩,
   ⟨.barycentric ⟨⟨(3,9,5),7,0,1,true⟩,55,42,110,154,1,3,2⟩,[((-33083518361661/1000000000000000),[]),((-93/1000),[0]),((-2801/15625),[0,4]),((774191756577/1000000000000),[0,8]),((-146191/1000000),[0,12])]⟩,
   ⟨.barycentric ⟨⟨(4,9,5),7,0,2,false⟩,56,42,39,150,5,7,6⟩,[((-11186946182979/500000000000000),[]),((-93/1000),[1]),((-128867/1000000),[1,5]),((277723243903/500000000000),[1,9]),((-93/1000),[1,13])]⟩,
   ⟨.endpoint (2,4,6) false 28,[((-93/1000),[]),((-1),[1]),(1,[1,7]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (2,5,9) false 32,[((-279/1000),[]),((-1),[1,5]),(1,[1,13]),((-1),[4,13]),(1,[5,12])]⟩,
   ⟨.endpoint (4,7,9) false 150,[((-128867/1000000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,5,7) false 39,[((-93/1000),[]),((-1),[3,5]),(1,[3,9]),(1,[4]),((-1),[4,9]),(1,[5,8]),((-1),[8])]⟩,
   ⟨.endpoint (4,5,9) false 153,[((-314867/1000000),[]),((-1),[3,5]),(1,[3,13]),(1,[4]),((-1),[4,13]),(1,[5,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,2,3) true 13,[((-347/500),[]),(1,[0]),((-1),[0,1]),(1,[1,2])]⟩,
   ⟨.endpoint (1,2,6) true 141,[((-313111/1000000),[]),((-1),[0,1]),(1,[0,6]),(1,[1,7])]⟩,
   ⟨.endpoint (1,6,7) false 23,[((-93/1000),[]),(1,[0,6]),((-1),[0,8]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (0,2,7) true 74,[((-147127/500000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,6) true 149,[((-43919/250000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,3,5) false 9,[((-93/1000),[]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (5,7,9) true 42,[((-93/1000),[]),(1,[4,9]),((-1),[4,13]),((-1),[5,8]),(1,[5,12]),(1,[8,13]),((-1),[9,12])]⟩]

def polynomialsRootpmmpmpmmm : List Polynomial := factorsRootpmmpmpmmm.map PhysicalFactor.polynomial

theorem factorsRootpmmpmpmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpmmm) : ∀ p ∈ polynomialsRootpmmpmpmmm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmpmpmmm_sound S hp) (signsRootpmmpmpmmm_sound S hp) (recordsRootpmmpmpmmm_sound S hp)
  decide +kernel

def midRootpmmpmpmmm : Box := [((347/500),(850871/1000000)),((347/500),(850871/1000000)),((465297/1000000),(850871/1000000)),((20661/50000),(146581/200000)),((47551/200000),(262371/500000)),((109299/1000000),(22093/62500)),((143551/250000),(171459/200000)),((205333/1000000),(757871/1000000)),((234771/1000000),(593641/1000000)),((327899/1000000),(850871/1000000)),((842607/1000000),1),((109299/1000000),(10939/20000)),((109299/1000000),(419669/1000000)),((21663/25000),1)]

def boxRootpmmpmpmmm : Box := [((347/500),(850871/1000000)),((347/500),(850871/1000000)),((9763/15625),(850871/1000000)),((452661/1000000),(146581/200000)),((47551/200000),(26017/50000)),((109299/1000000),(349743/1000000)),((9439/15625),(171459/200000)),((61157/200000),(757871/1000000)),((254847/1000000),(280211/500000)),((77043/200000),(142949/200000)),((842607/1000000),1),((109299/1000000),(10939/20000)),((109299/1000000),(379401/1000000)),((21663/25000),1)]

def cutsRootpmmpmpmmm : List Cut := [
   ⟨9,2,true,(9763/15625)⟩,
   ⟨8,3,true,(90377/200000)⟩,
   ⟨8,12,false,(379401/1000000)⟩,
   ⟨13,7,true,(103233/500000)⟩,
   ⟨10,7,true,(125481/500000)⟩,
   ⟨12,9,true,(172913/500000)⟩,
   ⟨6,9,false,(99169/125000)⟩,
   ⟨15,8,true,(243513/1000000)⟩,
   ⟨4,6,true,(150877/250000)⟩,
   ⟨7,8,false,(290099/500000)⟩,
   ⟨11,9,false,(357987/500000)⟩,
   ⟨5,4,false,(26017/50000)⟩,
   ⟨0,7,true,(61157/200000)⟩,
   ⟨1,8,false,(281429/500000)⟩,
   ⟨2,8,true,(246039/1000000)⟩,
   ⟨3,9,true,(77043/200000)⟩,
   ⟨8,3,true,(452661/1000000)⟩,
   ⟨14,5,false,(349743/1000000)⟩,
   ⟨15,8,true,(254673/1000000)⟩,
   ⟨4,6,true,(9439/15625)⟩,
   ⟨7,8,false,(560711/1000000)⟩,
   ⟨11,9,false,(178691/250000)⟩,
   ⟨15,8,true,(254847/1000000)⟩,
   ⟨7,8,false,(280211/500000)⟩,
   ⟨11,9,false,(142949/200000)⟩]

theorem midRootpmmpmpmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpmmm) : midRootpmmpmpmmm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmpmpmmm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmpmpmmm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmm) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmpmpmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpmmm) : boxRootpmmpmpmmm.Holds x := by
  have hb := midRootpmmpmpmmm_sound S hp
  have hf := factorsRootpmmpmpmmm_sound S hp
  have b0 : Box.Holds [((347/500),(850871/1000000)),((347/500),(850871/1000000)),((9763/15625),(850871/1000000)),((452661/1000000),(146581/200000)),((47551/200000),(26017/50000)),((109299/1000000),(349743/1000000)),((9439/15625),(171459/200000)),((61157/200000),(757871/1000000)),((254847/1000000),(280211/500000)),((77043/200000),(142949/200000)),((842607/1000000),1),((109299/1000000),(10939/20000)),((109299/1000000),(379401/1000000)),((21663/25000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmpmpmmm.drop 0).take 25) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
