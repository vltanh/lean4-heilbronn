module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmmm

/-! Exact signed and affine deductions for rootppppmmmp. -/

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

def pathRootppppmmmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) false,Bracket.fact (2,4,7) false,Bracket.fact (3,6,7) true]

def inputRootppppmmmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((87171/200000),(879759/1000000)),((46647/125000),(10993/12500)),((54359/500000),(260307/500000)),((37183/250000),(599997/1000000)),((317131/1000000),(19661/25000)),((37733/200000),(702983/1000000)),((237917/500000),(857179/1000000)),((317247/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(74387/125000)),((10571/100000),(290629/1000000)),((417837/500000),1)]

theorem inputRootppppmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmmp) : inputRootppppmmmp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmmm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmmp) (by decide +kernel) hp))) (boxRootppppmmm_sound S (scope_sound (earlier := pathRootppppmmm) (later := pathRootppppmmmp) (by decide +kernel) hp))
  exact b₀

def traceRootppppmmmp : List SignStep := [
   .box (0,5,9) true (83523722181/1000000000000),
   .box (0,6,9) true (-60710884987/1000000000000),
   .box (0,7,9) true (-42246707519/250000000000),
   .box (1,4,5) false (5922844557/500000000000),
   .box (2,3,5) true (337144539/100000000000),
   .box (3,5,9) false (-22438540977/500000000000),
   .box (4,5,8) true (-395935629/125000000000),
   .extreme 3 4 true ⟨(0,2,7),[],4,Bracket.fact (7,0,4) false⟩,
   .extreme 2 8 true ⟨(0,7,9),[],8,Bracket.fact (0,7,8) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (1,7,8) false⟩,
   .extreme 8 3 true ⟨(1,7,9),[],3,Bracket.fact (7,9,3) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(3,6,7),[],9,Bracket.fact (3,6,9) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨4,7,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(2,3,4),[7],6,Bracket.fact (4,2,6) false⟩ true (155344511157/250000000000) .box,
   .plucker ⟨0,1,4,6,7⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨2,0,4,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨3,1,2,5,6⟩ (Bracket.fact (3,1,6) true),
   .plucker ⟨3,1,5,6,7⟩ (Bracket.fact (3,5,7) true),
   .plucker ⟨4,0,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨4,0,2,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨6,0,1,3,7⟩ (Bracket.fact (6,0,3) false),
   .plucker ⟨7,0,1,3,6⟩ (Bracket.fact (7,0,3) false),
   .plucker ⟨7,0,2,6,8⟩ (Bracket.fact (7,6,8) true),
   .capacity ⟨(0,2,3),[6,7],5,Bracket.fact (3,0,5) false⟩ true (773694375201/1000000000000) .box,
   .capacity ⟨(0,2,7),[6],5,Bracket.fact (7,0,5) false⟩ true (17297685691/25000000000) .box,
   .capacity ⟨(3,5,8),[7],0,Bracket.fact (5,8,0) false⟩ true (34493059041/50000000000) .box,
   .capacity ⟨(3,5,8),[7],6,Bracket.fact (5,8,6) false⟩ true (34493059041/50000000000) .box,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨5,0,6,7,8⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨6,1,2,5,8⟩ (Bracket.fact (6,1,8) false),
   .plucker ⟨6,1,2,8,9⟩ (Bracket.fact (6,8,9) true)]

def tableRootppppmmmp : List SFact := conclusions (initial ++ pathRootppppmmmp) traceRootppppmmmp

theorem signsRootppppmmmp_checked :
    replaySigns inputRootppppmmmp (initial ++ pathRootppppmmmp) traceRootppppmmmp = some tableRootppppmmmp := by decide +kernel

theorem signsRootppppmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmmp) : AllHold (SFact.Holds V) tableRootppppmmmp :=
  S.stage_signs hp (inputRootppppmmmp_sound S hp) signsRootppppmmmp_checked

def seedsRootppppmmmp : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,3) true [6,7],(347/500)),
   (.cost (0,2,6) true [],(93/1000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 0,(374863/1000000)),
   (.cost (0,3,7) false [],(93/1000)),
   (.floor (0,3,9) true,(579990521589/1000000000000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 1,(60101/500000)),
   (.cost (2,3,6) true [7],(279/1000)),
   (.cost (2,3,7) true [],(93/1000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,6,7) true [],(93/1000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (1,2,3) true .box,(219939895383/250000000000)),
   (.cap (2,3,5) true .box,(187596243639/250000000000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000)),
   (.ancestor ⟨279,false,(167671/250000)⟩ 2,(167671/250000))]

def ancestorsRootppppmmmp : Array Endpoint := #[
   recordAt recordsGlobalFinal 141,
   recordAt recordsGlobalFinal 137,
   recordAt recordsRootppppmmm 38]

theorem seedsRootppppmmmp_checked :
    (seedsRootppppmmmp.all (fun (b,v) => b.check inputRootppppmmmp tableRootppppmmmp ancestorsRootppppmmmp v)) = true := by decide +kernel

theorem ancestorsRootppppmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmmp) : RecordsHold A ancestorsRootppppmmmp := by
  intro i hi
  have h : i < 3 := hi
  interval_cases i
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmmp) (by decide +kernel) hp)) 141
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmmp) (by decide +kernel) hp)) 137
  · exact S.area_record (recordsRootppppmmm_sound S (scope_sound (earlier := pathRootppppmmm) (later := pathRootppppmmmp) (by decide +kernel) hp)) 38

def stepsRootppppmmmp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,2,3) 7)) [18,11,5],⟨27,false,(117539/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [20,13,15],⟨236,false,(112877/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [21,10,14],⟨369,false,(121171/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,3,6,7⟩)) [2,7,3,5,23],⟨36,true,(124539/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,9⟩)) [8,1,9,0,17],⟨129,true,(111483/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,6,9⟩)) [10,4,14,2,21],⟨26,true,(98711/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,9⟩)) [10,27,14,8,21],⟨126,true,(55823/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,6,7⟩)) [11,26,16,2,24],⟨37,true,(134879/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,6,9⟩)) [25,18,10,6,12],⟨36,false,(38397/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,7,9⟩)) [11,6,12,30,18],⟨379,true,(95351/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,6,7,9⟩)) [32,26,16,6,25],⟨37,true,(160287/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,2,3,7⟩)) [10,7,16,28,31],⟨267,true,(1803/12500)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 0 3 6 7)) [16,4,7,12,33,14,22],⟨36,true,(170439/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [11,34,16],⟨236,true,(1032/3125)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [2],⟨12,true,(347/500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,1,2,true⟩) [18,36,35,28,37,19],⟨126,false,(711/50000)⟩⟩]

def recordsRootppppmmmp : Array Endpoint := recordsThrough seedsRootppppmmmp stepsRootppppmmmp 16

theorem recordsRootppppmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmmp) : RecordsHold A recordsRootppppmmmp := by
  have hsigns := signsRootppppmmmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmmmp_sound S hp) (ancestorsRootppppmmmp_sound S hp) seedsRootppppmmmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmmmp stepsRootppppmmmp 16) :=
    S.run_area hsigns hbase (ss := (stepsRootppppmmmp.drop 0).take 16) (by decide +kernel)
  exact h0

def endRootppppmmmp : ScalarEnd := .interval 29 38

theorem terminalRootppppmmmp_checked : endRootppppmmmp.check tableRootppppmmmp recordsRootppppmmmp = true := by decide +kernel

theorem caseRootppppmmmp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppppmmmp) : False :=
  S.scalar_end (signsRootppppmmmp_sound S hp) (recordsRootppppmmmp_sound S hp) terminalRootppppmmmp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
