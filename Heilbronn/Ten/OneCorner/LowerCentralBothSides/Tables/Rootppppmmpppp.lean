module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmmppp

/-! Exact signed and affine deductions for rootppppmmpppp. -/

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

def pathRootppppmmpppp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) false,Bracket.fact (2,4,7) true,Bracket.fact (2,6,7) true,Bracket.fact (0,3,5) true,Bracket.fact (0,3,6) true]

def inputRootppppmmpppp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((87171/200000),(879759/1000000)),((395423/1000000),(10993/12500)),((107797/1000000),(617011/1000000)),((139983/1000000),(599997/1000000)),((19657/50000),(171459/200000)),((37733/200000),(5929/10000)),((156613/500000),(88151/125000)),((364047/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(33311/62500)),((10571/100000),(290629/1000000)),((417837/500000),1)]

theorem inputRootppppmmpppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpppp) : inputRootppppmmpppp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmmppp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpppp) (by decide +kernel) hp))) (boxRootppppmmppp_sound S (scope_sound (earlier := pathRootppppmmppp) (later := pathRootppppmmpppp) (by decide +kernel) hp))
  exact b₀

def traceRootppppmmpppp : List SignStep := [
   .box (0,5,9) true (16858675587/200000000000),
   .box (0,6,9) true (-7811147113/50000000000),
   .box (0,7,9) true (-8274888071/250000000000),
   .box (1,4,5) false (12280214151/1000000000000),
   .box (3,5,9) false (-6335729811/1000000000000),
   .box (3,6,9) false (16677520531/200000000000),
   .box (4,5,8) true (71329139399/1000000000000),
   .extreme 8 3 true ⟨(0,2,5),[],3,Bracket.fact (2,5,3) false⟩,
   .extreme 2 8 true ⟨(0,7,9),[],8,Bracket.fact (0,7,8) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (1,7,8) false⟩,
   .extreme 8 3 true ⟨(1,7,9),[],3,Bracket.fact (7,9,3) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 3 4 true ⟨(2,7,8),[],4,Bracket.fact (7,8,4) true⟩,
   .extreme 0 2 true ⟨(3,5,8),[],0,Bracket.fact (5,8,0) false⟩,
   .extreme 0 2 true ⟨(3,6,8),[],0,Bracket.fact (6,8,0) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,6,5,(.triangle (0,1,2)),1,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,6) true),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨6,0,5,7,9⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨7,1,2,4,6⟩ (Bracket.fact (7,4,6) false)]

def tableRootppppmmpppp : List SFact := conclusions (initial ++ pathRootppppmmpppp) traceRootppppmmpppp

theorem signsRootppppmmpppp_checked :
    replaySigns inputRootppppmmpppp (initial ++ pathRootppppmmpppp) traceRootppppmmpppp = some tableRootppppmmpppp := by decide +kernel

theorem signsRootppppmmpppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpppp) : AllHold (SFact.Holds V) tableRootppppmmpppp :=
  S.stage_signs hp (inputRootppppmmpppp_sound S hp) signsRootppppmmpppp_checked

def seedsRootppppmmpppp : List (Seed × ℚ) := [
   (.cost (0,1,3) false [5,6,7],(823/1000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.ancestor ⟨16,true,(73157/250000)⟩ 0,(73157/250000)),
   (.ancestor ⟨17,true,(196401/1000000)⟩ 1,(196401/1000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,3) true,(9119568507/50000000000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 2,(374863/1000000)),
   (.cost (0,3,5) true [6],(279/1000)),
   (.cost (0,3,6) true [],(93/1000)),
   (.cost (0,3,9) true [5,6,7],(823/1000)),
   (.cost (0,5,9) true [],(93/1000)),
   (.ancestor ⟨67,true,(123457/1000000)⟩ 3,(123457/1000000)),
   (.ancestor ⟨69,true,(79173/250000)⟩ 4,(79173/250000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨136,true,(14343/50000)⟩ 5,(14343/50000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 6,(60101/500000)),
   (.ancestor ⟨156,true,(26657/250000)⟩ 7,(26657/250000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.ancestor ⟨167,true,(5043/50000)⟩ 8,(5043/50000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.ancestor ⟨369,true,(297483/1000000)⟩ 9,(297483/1000000)),
   (.ancestor ⟨569,true,(32673/250000)⟩ 10,(32673/250000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.cap (0,3,9) true .box,(19078515359/20000000000)),
   (.cap (1,2,3) true .box,(219939895383/250000000000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000))]

def ancestorsRootppppmmpppp : Array Endpoint := #[
   ⟨16,true,(73157/250000)⟩,
   ⟨17,true,(196401/1000000)⟩,
   ⟨29,true,(374863/1000000)⟩,
   ⟨67,true,(123457/1000000)⟩,
   ⟨69,true,(79173/250000)⟩,
   ⟨136,true,(14343/50000)⟩,
   ⟨139,true,(60101/500000)⟩,
   ⟨156,true,(26657/250000)⟩,
   ⟨167,true,(5043/50000)⟩,
   ⟨369,true,(297483/1000000)⟩,
   ⟨569,true,(32673/250000)⟩]

theorem seedsRootppppmmpppp_checked :
    (seedsRootppppmmpppp.all (fun (b,v) => b.check inputRootppppmmpppp tableRootppppmmpppp ancestorsRootppppmmpppp v)) = true := by decide +kernel

private theorem ancestorRootppppmmppppValue0 :
    recordAt recordsRootppppmmppp 52 = (⟨16,true,(73157/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmppppValue1 :
    recordAt recordsRootppppmmppp 2 = (⟨17,true,(196401/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmppppValue2 :
    recordAt recordsGlobalFinal 141 = (⟨29,true,(374863/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmppppValue3 :
    recordAt recordsRootppppmmppp 9 = (⟨67,true,(123457/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmppppValue4 :
    recordAt recordsRootppppmmppp 63 = (⟨69,true,(79173/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmppppValue5 :
    recordAt recordsRootppppmmppp 13 = (⟨136,true,(14343/50000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmppppValue6 :
    recordAt recordsGlobalFinal 137 = (⟨139,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmppppValue7 :
    recordAt recordsRootppppmmppp 15 = (⟨156,true,(26657/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmppppValue8 :
    recordAt recordsRootppppmmppp 17 = (⟨167,true,(5043/50000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmppppValue9 :
    recordAt recordsRootppppmmppp 29 = (⟨369,true,(297483/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmppppValue10 :
    recordAt recordsRootppppmmppp 62 = (⟨569,true,(32673/250000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootppppmmpppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpppp) : RecordsHold A ancestorsRootppppmmpppp := by
  intro i hi
  have h : i < 11 := hi
  interval_cases i
  · change (⟨16,true,(73157/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmppppValue0 ▸ (S.area_record (recordsRootppppmmppp_sound S (scope_sound (earlier := pathRootppppmmppp) (later := pathRootppppmmpppp) (by decide +kernel) hp)) 52)
  · change (⟨17,true,(196401/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmppppValue1 ▸ (S.area_record (recordsRootppppmmppp_sound S (scope_sound (earlier := pathRootppppmmppp) (later := pathRootppppmmpppp) (by decide +kernel) hp)) 2)
  · change (⟨29,true,(374863/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmppppValue2 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpppp) (by decide +kernel) hp)) 141)
  · change (⟨67,true,(123457/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmppppValue3 ▸ (S.area_record (recordsRootppppmmppp_sound S (scope_sound (earlier := pathRootppppmmppp) (later := pathRootppppmmpppp) (by decide +kernel) hp)) 9)
  · change (⟨69,true,(79173/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmppppValue4 ▸ (S.area_record (recordsRootppppmmppp_sound S (scope_sound (earlier := pathRootppppmmppp) (later := pathRootppppmmpppp) (by decide +kernel) hp)) 63)
  · change (⟨136,true,(14343/50000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmppppValue5 ▸ (S.area_record (recordsRootppppmmppp_sound S (scope_sound (earlier := pathRootppppmmppp) (later := pathRootppppmmpppp) (by decide +kernel) hp)) 13)
  · change (⟨139,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmppppValue6 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpppp) (by decide +kernel) hp)) 137)
  · change (⟨156,true,(26657/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmppppValue7 ▸ (S.area_record (recordsRootppppmmppp_sound S (scope_sound (earlier := pathRootppppmmppp) (later := pathRootppppmmpppp) (by decide +kernel) hp)) 15)
  · change (⟨167,true,(5043/50000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmppppValue8 ▸ (S.area_record (recordsRootppppmmppp_sound S (scope_sound (earlier := pathRootppppmmppp) (later := pathRootppppmmpppp) (by decide +kernel) hp)) 17)
  · change (⟨369,true,(297483/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmppppValue9 ▸ (S.area_record (recordsRootppppmmppp_sound S (scope_sound (earlier := pathRootppppmmppp) (later := pathRootppppmmpppp) (by decide +kernel) hp)) 29)
  · change (⟨569,true,(32673/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmppppValue10 ▸ (S.area_record (recordsRootppppmmppp_sound S (scope_sound (earlier := pathRootppppmmppp) (later := pathRootppppmmpppp) (by decide +kernel) hp)) 62)

def stepsRootppppmmpppp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,3) 5)) [28,7,1],⟨135,false,(6347/12500)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 6)) [28,8,2],⟨136,false,(123533/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 6)) [28,15,8],⟨16,false,(4999/10000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 7)) [28,16,3],⟨37,false,(590359/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 6)) [24,8,11],⟨37,true,(309457/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,9) 5)) [29,7,10],⟨359,false,(290963/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,9) 6)) [29,8,12],⟨369,false,(272117/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,6) 7)) [33,16,20],⟨367,false,(18767/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,9⟩)) [7,4,0,10,29],⟨15,true,(26859/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,3,5,9⟩)) [5,10,6,7,29],⟨25,true,(127419/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,5⟩)) [13,40,14,0,32],⟨12,true,(14879/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,6⟩)) [30,34,15,42,0],⟨126,false,(215327/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,5,9⟩)) [13,19,14,17,32],⟨129,true,(149127/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,6⟩)) [13,8,15,5,28],⟨236,true,(66417/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,7,9⟩)) [16,9,17,36,28],⟨379,true,(129281/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,2,3,7⟩)) [45,20,22,15,43],⟨367,true,(93057/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,2,3,7,9⟩)) [45,27,22,25,39],⟨269,true,(133277/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,6,7⟩)) [21,27,48,46,38],⟨279,true,(150251/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 5 9)) [14,9,19,5,44,7,28],⟨259,true,(153573/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 2 6 7 9)) [22,9,27,5,49,8,35],⟨269,true,(182049/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 9)) [7,44,10,13,9,14,37],⟨12,true,(62787/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [22,17,27,13,51,16,33],⟨279,true,(187503/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 0 1 3 7)) [0,53,16,6,36,44,31],⟨17,true,(274693/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 0 3 5 6)) [7,51,23,6,8,50,31],⟨56,true,(58327/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 3)) [52,47,5,20,0,22,30],⟨67,true,(35279/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 3 9)) [0,27,17,56,4,47,29],⟨167,true,(107089/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 2 3 9)) [5,27,9,22,6,47,31],⟨67,true,(74931/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [14,41,40],⟨12,true,(65571/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,6))) [18,40,55],⟨16,true,(165359/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,6))) [23,8,55],⟨35,true,(151327/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,9))) [29,61,10],⟨359,false,(8723/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,7))) [47,8,58],⟨37,true,(335919/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,6,9))) [10,55,26],⟨69,true,(170173/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [47,16,57],⟨136,true,(146573/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,7,9))) [31,53,46],⟨237,false,(5399/10000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [46,47,27],⟨369,true,(157669/500000)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,3,4,1) [5,6,7] true)) [28],⟨134,true,(71109/500000)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,3,9,1) [5,6,7] true)) [28],⟨139,true,(71109/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [68],⟨123,false,(428891/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,0,1,false⟩) [28,65,8,60,28],⟨16,false,(246807/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,2,3,false⟩) [28,65,8,60,5,13],⟨236,true,(67069/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,2,9,false⟩) [28,65,8,60,6,44,31],⟨269,false,(169997/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,3,9,false⟩) [28,16,63,54,9,69],⟨379,true,(141303/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,3,9,false⟩) [71,18,55,40,9,69,67],⟨359,true,(81739/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,9),5,0,1,true⟩) [29,75,10,61,0,4],⟨15,true,(54871/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,9),5,0,2,false⟩) [29,75,10,61,5,6],⟨25,true,(27343/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,9),6,3,9,true⟩) [29,67,64,8,29],⟨369,false,(26029/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,1,true⟩) [66,47,22,72,59,0,54],⟨16,true,(5911/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,0,1,true⟩) [78,27,74,47,0,79,4],⟨17,true,(300853/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 5)) [28,61,76],⟨135,false,(116841/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 6)) [28,8,79],⟨136,false,(51057/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 7)) [28,16,80],⟨37,false,(485907/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,9) 5)) [50,77,10],⟨29,true,(47911/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,6) 7)) [82,16,57],⟨367,false,(208367/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [72,22,47],⟨237,true,(64039/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,6,9) 7)) [74,47,27],⟨369,true,(1023/3125)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,5,9⟩)) [13,19,14,69,81],⟨129,true,(166397/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,2,3,7,9⟩)) [72,27,22,87,73],⟨367,true,(25247/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,3,6,9⟩)) [86,27,22,74,85],⟨279,true,(205979/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 2 6 7 9)) [22,9,27,5,90,8,83],⟨269,true,(231849/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 9)) [61,88,10,13,9,14,62],⟨12,true,(171459/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [22,69,27,13,91,16,82],⟨279,true,(15199/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 0 1 3 7)) [0,93,16,84,63,88,31],⟨17,true,(170239/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 3)) [92,89,5,57,0,22,70],⟨67,true,(5077/31250)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 3 9)) [0,27,69,95,4,89,29],⟨167,true,(116763/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 2 3 9)) [5,27,9,22,84,89,31],⟨67,true,(82811/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,7))) [89,8,97],⟨37,true,(384857/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [89,16,96],⟨136,true,(167999/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,7,9))) [31,93,74],⟨237,false,(472197/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,2,3,false⟩) [28,99,8,79,5,13],⟨236,true,(71511/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,0,1,false⟩) [28,16,98,94,28],⟨17,false,(401903/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,1,true⟩) [100,89,22,101,92,0,94],⟨16,true,(436163/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 6)) [99,8,103],⟨13,true,(865161/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 6)) [28,8,103],⟨136,false,(350597/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,6,7⟩)) [16,103,96,104,102],⟨136,true,(176139/500000)⟩⟩]

def recordsRootppppmmpppp : Array Endpoint := recordsThrough seedsRootppppmmpppp stepsRootppppmmpppp 75

theorem recordsRootppppmmpppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpppp) : RecordsHold A recordsRootppppmmpppp := by
  have hsigns := signsRootppppmmpppp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmmpppp_sound S hp) (ancestorsRootppppmmpppp_sound S hp) seedsRootppppmmpppp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmmpppp stepsRootppppmmpppp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppppmmpppp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppppmmpppp stepsRootppppmmpppp 48) :=
    S.run_area hsigns h0 (ss := (stepsRootppppmmpppp.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootppppmmpppp stepsRootppppmmpppp 72) :=
    S.run_area hsigns h1 (ss := (stepsRootppppmmpppp.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootppppmmpppp stepsRootppppmmpppp 75) :=
    S.run_area hsigns h2 (ss := (stepsRootppppmmpppp.drop 72).take 3) (by decide +kernel)
  exact h3

def endRootppppmmpppp : ScalarEnd := .interval 106 105

theorem terminalRootppppmmpppp_checked : endRootppppmmpppp.check tableRootppppmmpppp recordsRootppppmmpppp = true := by decide +kernel

theorem caseRootppppmmpppp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppppmmpppp) : False :=
  S.scalar_end (signsRootppppmmpppp_sound S hp) (recordsRootppppmmpppp_sound S hp) terminalRootppppmmpppp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
