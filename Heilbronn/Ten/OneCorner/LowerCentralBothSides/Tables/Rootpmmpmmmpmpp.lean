module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmmmpmp

/-! Exact signed and affine deductions for rootpmmpmmmpmpp. -/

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

def pathRootpmmpmmmpmpp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) false,Bracket.fact (5,7,9) false,Bracket.fact (1,7,8) false,Bracket.fact (1,6,7) true,Bracket.fact (3,5,6) false,Bracket.fact (0,3,6) true,Bracket.fact (0,4,6) true]

def inputRootpmmpmmmpmpp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(435751/1000000)),((9203/25000),(171459/200000)),((317247/1000000),(720663/1000000)),((3022/15625),(223423/500000)),((236009/500000),(843927/1000000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootpmmpmmmpmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmpp) : inputRootpmmpmmmpmpp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmpmmmpmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpmpp) (by decide +kernel) hp))) (boxRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpp) (by decide +kernel) hp))
  exact b₀

def traceRootpmmpmmmpmpp : List SignStep := [
   .box (0,3,7) true (-39450604943/500000000000),
   .box (0,5,9) true (6049001/625000000),
   .box (0,6,9) true (10303149213/500000000000),
   .box (0,7,8) false (-15526803019/250000000000),
   .box (1,3,5) false (-25724575503/500000000000),
   .box (1,4,5) false (-141085943213/1000000000000),
   .box (2,4,7) true (16650285421/250000000000),
   .box (3,5,7) false (14004441247/200000000000),
   .box (3,5,9) false (-157366060749/1000000000000),
   .box (4,5,8) true (23952306791/500000000000),
   .box (4,7,8) true (646117077/50000000000),
   .extreme 3 4 true ⟨(0,2,6),[],4,Bracket.fact (2,6,4) false⟩,
   .extreme 0 2 true ⟨(1,3,5),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 3 4 true ⟨(2,6,8),[],4,Bracket.fact (6,8,4) true⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],0,Bracket.fact (4,5,0) false⟩,
   .extreme 0 2 true ⟨(3,5,6),[],0,Bracket.fact (5,6,0) true⟩,
   .extreme 0 2 true ⟨(3,6,8),[],0,Bracket.fact (6,8,0) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .plucker ⟨0,1,4,6,7⟩ (Bracket.fact (0,4,7) true),
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,1,5,7⟩ (Bracket.fact (4,5,7) false),
   .plucker ⟨5,0,6,7,9⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,1,3,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨6,0,1,3,7⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,4,7) true),
   .plucker ⟨7,1,2,6,9⟩ (Bracket.fact (7,6,9) true)]

def tableRootpmmpmmmpmpp : List SFact := conclusions (initial ++ pathRootpmmpmmmpmpp) traceRootpmmpmmmpmpp

theorem signsRootpmmpmmmpmpp_checked :
    replaySigns inputRootpmmpmmmpmpp (initial ++ pathRootpmmpmmmpmpp) traceRootpmmpmmmpmpp = some tableRootpmmpmmmpmpp := by decide +kernel

theorem signsRootpmmpmmmpmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmpp) : AllHold (SFact.Holds V) tableRootpmmpmmmpmpp :=
  S.stage_signs hp (inputRootpmmpmmmpmpp_sound S hp) signsRootpmmpmmmpmpp_checked

def seedsRootpmmpmmmpmpp : List (Seed × ℚ) := [
   (.ancestor ⟨12,true,(310879/1000000)⟩ 0,(310879/1000000)),
   (.cost (0,1,4) false [6,7],(347/500)),
   (.floor (0,1,5) false,(119327924339/1000000000000)),
   (.floor (0,2,4) true,(104617/250000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [5],(279/1000)),
   (.cost (0,4,6) true [],(93/1000)),
   (.cost (0,5,6) true [],(93/1000)),
   (.ancestor ⟨126,true,(170401/1000000)⟩ 1,(170401/1000000)),
   (.ancestor ⟨129,true,(70499/250000)⟩ 2,(70499/250000)),
   (.ancestor ⟨146,true,(146883/500000)⟩ 3,(146883/500000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.ancestor ⟨159,true,(280783/1000000)⟩ 4,(280783/1000000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.cost (1,6,9) true [7],(279/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.ancestor ⟨569,true,(36783/250000)⟩ 5,(36783/250000)),
   (.cost (5,7,9) false [],(93/1000)),
   (.ancestor ⟨14,false,(12089/15625)⟩ 6,(12089/15625)),
   (.cap (0,4,9) true .box,(77373/100000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.cap (1,5,9) true .box,(96703136503/200000000000))]

def ancestorsRootpmmpmmmpmpp : Array Endpoint := #[
   recordAt recordsRootpmmpmmmpmp 0,
   recordAt recordsRootpmmpmmmpmp 119,
   recordAt recordsRootpmmpmmmpmp 127,
   recordAt recordsRootpmmpmmmpmp 21,
   recordAt recordsRootpmmpmmmpmp 117,
   recordAt recordsRootpmmpmmmpmp 43,
   recordAt recordsGlobalFinal 120]

theorem seedsRootpmmpmmmpmpp_checked :
    (seedsRootpmmpmmmpmpp.all (fun (b,v) => b.check inputRootpmmpmmmpmpp tableRootpmmpmmmpmpp ancestorsRootpmmpmmmpmpp v)) = true := by decide +kernel

theorem ancestorsRootpmmpmmmpmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmpp) : RecordsHold A ancestorsRootpmmpmmmpmpp := by
  intro i hi
  have h : i < 7 := hi
  interval_cases i
  · exact S.area_record (recordsRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpp) (by decide +kernel) hp)) 0
  · exact S.area_record (recordsRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpp) (by decide +kernel) hp)) 119
  · exact S.area_record (recordsRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpp) (by decide +kernel) hp)) 127
  · exact S.area_record (recordsRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpp) (by decide +kernel) hp)) 21
  · exact S.area_record (recordsRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpp) (by decide +kernel) hp)) 117
  · exact S.area_record (recordsRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpp) (by decide +kernel) hp)) 43
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpmpp) (by decide +kernel) hp)) 120

def stepsRootpmmpmmmpmpp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,4) 6)) [18,10,6],⟨16,false,(38693/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,4,6⟩)) [20,22,10,0,1],⟨126,false,(358727/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,1,2,4⟩)) [8,6,10,5,22],⟨246,true,(252779/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 6 9)) [15,1,14,3,9,6,19],⟨126,true,(268207/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 6 9)) [15,2,14,4,9,7,23],⟨59,true,(88187/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 0 1 4 6)) [1,16,10,26,6,12,22],⟨459,true,(465291/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 4 6 7)) [10,17,13,27,11,16,21],⟨467,true,(174297/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,6))) [24,20,25],⟨146,false,(179227/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [28,11,13],⟨146,true,(360297/1000000)⟩⟩]

def recordsRootpmmpmmmpmpp : Array Endpoint := recordsThrough seedsRootpmmpmmmpmpp stepsRootpmmpmmmpmpp 9

theorem recordsRootpmmpmmmpmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmpp) : RecordsHold A recordsRootpmmpmmmpmpp := by
  have hsigns := signsRootpmmpmmmpmpp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmpmmmpmpp_sound S hp) (ancestorsRootpmmpmmmpmpp_sound S hp) seedsRootpmmpmmmpmpp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmpp stepsRootpmmpmmmpmpp 9) :=
    S.run_area hsigns hbase (ss := (stepsRootpmmpmmmpmpp.drop 0).take 9) (by decide +kernel)
  exact h0

def endRootpmmpmmmpmpp : ScalarEnd := .interval 30 29

theorem terminalRootpmmpmmmpmpp_checked : endRootpmmpmmmpmpp.check tableRootpmmpmmmpmpp recordsRootpmmpmmmpmpp = true := by decide +kernel

theorem caseRootpmmpmmmpmpp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmpp) : False :=
  S.scalar_end (signsRootpmmpmmmpmpp_sound S hp) (recordsRootpmmpmmmpmpp_sound S hp) terminalRootpmmpmmmpmpp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
