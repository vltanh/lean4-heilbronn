module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmppmmpp

/-! Exact signed and affine deductions for rootppppmppmmppp. -/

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

def pathRootppppmppmmppp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) true,Bracket.fact (2,6,7) true,Bracket.fact (4,6,7) false,Bracket.fact (4,5,7) false,Bracket.fact (0,3,5) true,Bracket.fact (1,6,8) true,Bracket.fact (3,7,9) true]

def inputRootppppmppmmppp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((385893/1000000),(10993/12500)),((10571/100000),(617011/1000000)),((33081/250000),(599997/1000000)),((91067/250000),(171459/200000)),((37733/200000),(635977/1000000)),((129987/500000),(45669/62500)),((63383/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootppppmppmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmppp) : inputRootppppmppmmppp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmppmmpp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmppp) (by decide +kernel) hp))) (boxRootppppmppmmpp_sound S (scope_sound (earlier := pathRootppppmppmmpp) (later := pathRootppppmppmmppp) (by decide +kernel) hp))
  exact b₀

def traceRootppppmppmmppp : List SignStep := [
   .box (0,6,9) true (-7372970129/500000000000),
   .box (0,7,8) false (5444209739/62500000000),
   .box (1,4,5) false (1326485449/100000000000),
   .box (3,5,9) false (3289174443/125000000000),
   .box (4,5,8) true (76039322839/1000000000000),
   .extreme 8 3 true ⟨(0,1,7),[],3,Bracket.fact (7,0,3) true⟩,
   .extreme 8 3 true ⟨(0,2,5),[],3,Bracket.fact (2,5,3) false⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(1,4,6),[],8,Bracket.fact (4,6,8) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (6,9,8) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (1,7,8) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,5,8),[],0,Bracket.fact (5,8,0) false⟩,
   .extreme 4 9 true ⟨(3,6,8),[],9,Bracket.fact (3,6,9) false⟩,
   .extreme 9 1 true ⟨(3,6,8),[],1,Bracket.fact (3,6,1) false⟩,
   .extreme 2 8 true ⟨(6,7,9),[],8,Bracket.fact (6,7,8) false⟩,
   .extreme 8 3 true ⟨(6,7,9),[],3,Bracket.fact (6,7,3) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(4,5,9),[7],6,Bracket.fact (4,5,6) true⟩ false (16783673787/25000000000) .box,
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨4,1,2,5,7⟩ (Bracket.fact (4,2,7) false),
   .plucker ⟨4,1,2,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,6) true),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) true)]

def tableRootppppmppmmppp : List SFact := conclusions (initial ++ pathRootppppmppmmppp) traceRootppppmppmmppp

theorem signsRootppppmppmmppp_checked :
    replaySigns inputRootppppmppmmppp (initial ++ pathRootppppmppmmppp) traceRootppppmppmmppp = some tableRootppppmppmmppp := by decide +kernel

theorem signsRootppppmppmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmppp) : AllHold (SFact.Holds V) tableRootppppmppmmppp :=
  S.stage_signs hp (inputRootppppmppmmppp_sound S hp) signsRootppppmppmmppp_checked

def seedsRootppppmppmmppp : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,1,4) false,(203829840279/1000000000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.ancestor ⟨23,true,(78889/500000)⟩ 0,(78889/500000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.floor (0,3,4) true,(2828809313/12500000000)),
   (.cost (0,3,5) true [],(93/1000)),
   (.ancestor ⟨38,true,(156869/1000000)⟩ 1,(156869/1000000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.floor (1,2,3) true,(390831989883/1000000000000)),
   (.floor (1,2,4) true,(194904909/500000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,9) true [],(93/1000)),
   (.ancestor ⟨135,true,(42371/250000)⟩ 2,(42371/250000)),
   (.ancestor ⟨136,true,(31259/250000)⟩ 3,(31259/250000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.ancestor ⟨138,true,(37697/250000)⟩ 4,(37697/250000)),
   (.ancestor ⟨145,true,(15749/50000)⟩ 5,(15749/50000)),
   (.ancestor ⟨146,true,(77273/250000)⟩ 6,(77273/250000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨157,true,(6449/50000)⟩ 7,(6449/50000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.cost (1,6,8) true [],(93/1000)),
   (.ancestor ⟨169,true,(48719/500000)⟩ 8,(48719/500000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.cost (2,3,5) true [6],(279/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.ancestor ⟨237,true,(306157/1000000)⟩ 9,(306157/1000000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.ancestor ⟨239,true,(33139/100000)⟩ 10,(33139/100000)),
   (.ancestor ⟨247,true,(102259/1000000)⟩ 11,(102259/1000000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,4,9) true [7],(279/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.ancestor ⟨358,true,(113207/1000000)⟩ 12,(113207/1000000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.ancestor ⟨378,true,(103831/1000000)⟩ 13,(103831/1000000)),
   (.cost (3,7,9) true [],(93/1000)),
   (.cost (4,5,7) false [],(93/1000)),
   (.cost (4,7,8) true [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.ancestor ⟨14,false,(12089/15625)⟩ 14,(12089/15625)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,5) true .box,(527660761683/1000000000000)),
   (.cap (0,3,4) true .box,(214111951/250000000)),
   (.cap (0,3,5) true .box,(7008411/12500000)),
   (.ancestor ⟨37,false,(742041/1000000)⟩ 15,(742041/1000000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.cap (1,2,8) true .box,(12006155439/15625000000)),
   (.cap (1,3,4) true .box,(7614602079/12500000000)),
   (.cap (1,4,6) false .box,(222143043/312500000)),
   (.cap (2,3,4) true .box,(24407605977/40000000000)),
   (.cap (2,4,9) true .box,(77373/100000)),
   (.cap (2,7,8) false .box,(74861538591/125000000000)),
   (.cap (3,4,9) true .box,(3160709891/6250000000))]

def ancestorsRootppppmppmmppp : Array Endpoint := #[
   ⟨23,true,(78889/500000)⟩,
   ⟨38,true,(156869/1000000)⟩,
   ⟨135,true,(42371/250000)⟩,
   ⟨136,true,(31259/250000)⟩,
   ⟨138,true,(37697/250000)⟩,
   ⟨145,true,(15749/50000)⟩,
   ⟨146,true,(77273/250000)⟩,
   ⟨157,true,(6449/50000)⟩,
   ⟨169,true,(48719/500000)⟩,
   ⟨237,true,(306157/1000000)⟩,
   ⟨239,true,(33139/100000)⟩,
   ⟨247,true,(102259/1000000)⟩,
   ⟨358,true,(113207/1000000)⟩,
   ⟨378,true,(103831/1000000)⟩,
   ⟨14,false,(12089/15625)⟩,
   ⟨37,false,(742041/1000000)⟩]

theorem seedsRootppppmppmmppp_checked :
    (seedsRootppppmppmmppp.all (fun (b,v) => b.check inputRootppppmppmmppp tableRootppppmppmmppp ancestorsRootppppmppmmppp v)) = true := by decide +kernel

private theorem ancestorRootppppmppmmpppValue0 :
    recordAt recordsGlobalFinal 144 = (⟨23,true,(78889/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpppValue1 :
    recordAt recordsGlobalFinal 124 = (⟨38,true,(156869/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpppValue2 :
    recordAt recordsRootppppmppmmpp 161 = (⟨135,true,(42371/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpppValue3 :
    recordAt recordsRootppppmppmmpp 162 = (⟨136,true,(31259/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpppValue4 :
    recordAt recordsGlobalFinal 126 = (⟨138,true,(37697/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpppValue5 :
    recordAt recordsRootppppmppmmpp 157 = (⟨145,true,(15749/50000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpppValue6 :
    recordAt recordsRootppppmppmmpp 158 = (⟨146,true,(77273/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpppValue7 :
    recordAt recordsRootppppmppmmpp 155 = (⟨157,true,(6449/50000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpppValue8 :
    recordAt recordsRootppppmppmmpp 91 = (⟨169,true,(48719/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpppValue9 :
    recordAt recordsRootppppmppmmpp 167 = (⟨237,true,(306157/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpppValue10 :
    recordAt recordsRootppppmppmmpp 168 = (⟨239,true,(33139/100000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpppValue11 :
    recordAt recordsRootppppmppmmpp 35 = (⟨247,true,(102259/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpppValue12 :
    recordAt recordsGlobalFinal 142 = (⟨358,true,(113207/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpppValue13 :
    recordAt recordsRootppppmppmmpp 130 = (⟨378,true,(103831/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpppValue14 :
    recordAt recordsGlobalFinal 120 = (⟨14,false,(12089/15625)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpppValue15 :
    recordAt recordsRootppppmppmmpp 85 = (⟨37,false,(742041/1000000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootppppmppmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmppp) : RecordsHold A ancestorsRootppppmppmmppp := by
  intro i hi
  have h : i < 16 := hi
  interval_cases i
  · change (⟨23,true,(78889/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpppValue0 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmppp) (by decide +kernel) hp)) 144)
  · change (⟨38,true,(156869/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpppValue1 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmppp) (by decide +kernel) hp)) 124)
  · change (⟨135,true,(42371/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpppValue2 ▸ (S.area_record (recordsRootppppmppmmpp_sound S (scope_sound (earlier := pathRootppppmppmmpp) (later := pathRootppppmppmmppp) (by decide +kernel) hp)) 161)
  · change (⟨136,true,(31259/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpppValue3 ▸ (S.area_record (recordsRootppppmppmmpp_sound S (scope_sound (earlier := pathRootppppmppmmpp) (later := pathRootppppmppmmppp) (by decide +kernel) hp)) 162)
  · change (⟨138,true,(37697/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpppValue4 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmppp) (by decide +kernel) hp)) 126)
  · change (⟨145,true,(15749/50000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpppValue5 ▸ (S.area_record (recordsRootppppmppmmpp_sound S (scope_sound (earlier := pathRootppppmppmmpp) (later := pathRootppppmppmmppp) (by decide +kernel) hp)) 157)
  · change (⟨146,true,(77273/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpppValue6 ▸ (S.area_record (recordsRootppppmppmmpp_sound S (scope_sound (earlier := pathRootppppmppmmpp) (later := pathRootppppmppmmppp) (by decide +kernel) hp)) 158)
  · change (⟨157,true,(6449/50000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpppValue7 ▸ (S.area_record (recordsRootppppmppmmpp_sound S (scope_sound (earlier := pathRootppppmppmmpp) (later := pathRootppppmppmmppp) (by decide +kernel) hp)) 155)
  · change (⟨169,true,(48719/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpppValue8 ▸ (S.area_record (recordsRootppppmppmmpp_sound S (scope_sound (earlier := pathRootppppmppmmpp) (later := pathRootppppmppmmppp) (by decide +kernel) hp)) 91)
  · change (⟨237,true,(306157/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpppValue9 ▸ (S.area_record (recordsRootppppmppmmpp_sound S (scope_sound (earlier := pathRootppppmppmmpp) (later := pathRootppppmppmmppp) (by decide +kernel) hp)) 167)
  · change (⟨239,true,(33139/100000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpppValue10 ▸ (S.area_record (recordsRootppppmppmmpp_sound S (scope_sound (earlier := pathRootppppmppmmpp) (later := pathRootppppmppmmppp) (by decide +kernel) hp)) 168)
  · change (⟨247,true,(102259/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpppValue11 ▸ (S.area_record (recordsRootppppmppmmpp_sound S (scope_sound (earlier := pathRootppppmppmmpp) (later := pathRootppppmppmmppp) (by decide +kernel) hp)) 35)
  · change (⟨358,true,(113207/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpppValue12 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmppp) (by decide +kernel) hp)) 142)
  · change (⟨378,true,(103831/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpppValue13 ▸ (S.area_record (recordsRootppppmppmmpp_sound S (scope_sound (earlier := pathRootppppmppmmpp) (later := pathRootppppmppmmppp) (by decide +kernel) hp)) 130)
  · change (⟨14,false,(12089/15625)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpppValue14 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmppp) (by decide +kernel) hp)) 120)
  · change (⟨37,false,(742041/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpppValue15 ▸ (S.area_record (recordsRootppppmppmmpp_sound S (scope_sound (earlier := pathRootppppmppmmpp) (later := pathRootppppmppmmppp) (by decide +kernel) hp)) 85)

def stepsRootppppmppmmppp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (3,4,9) 7)) [67,48,51],⟨347,false,(159857/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 1 3 4 7 9)) [41,4,51,1,48,2,67],⟨17,true,(75861/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 3 7 9)) [33,24,48,14,35,23,62],⟨279,true,(156843/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 1 3 7)) [1,38,19,7,69,32,59],⟨126,true,(9687/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 4 9)) [14,48,24,33,16,41,65],⟨137,true,(94831/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 3 4)) [1,51,9,29,2,48,62],⟨79,true,(73153/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,7))) [41,72,23],⟨134,true,(280831/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [74],⟨123,false,(719169/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,2,3,true⟩) [52,15,6,3,55,75],⟨235,false,(674141/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,1,false⟩) [75,32,18,71,52,53],⟨16,false,(747553/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,7,9,false⟩) [75,32,18,71,29,70,48],⟨679,true,(104099/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,3,7,false⟩) [61,39,27,71,72,33,47],⟨367,true,(60771/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,0,3,true⟩) [62,41,23,72,53,57],⟨37,false,(741821/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,2,3,true⟩) [62,41,23,72,75,64],⟨237,false,(592411/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,7,false⟩) [76,44,37,32,36,41,49],⟨467,true,(94277/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [81,79,38,32,15,17,25],⟨156,true,(22131/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,9),7,0,1,true⟩) [67,51,48,41,1,2,4],⟨17,true,(96707/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,9),7,1,2,false⟩) [67,51,48,41,13,14,16],⟨127,true,(202353/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,9),7,1,5,false⟩) [67,51,48,41,17,21,26],⟨157,true,(147887/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,9),7,1,6,false⟩) [67,51,48,41,18,22,28],⟨167,true,(35359/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,9),7,2,4,true⟩) [67,51,48,41,30,65],⟨247,false,(58373/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,4) 7)) [36,85,23],⟨124,true,(99403/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [49,23,86],⟨145,true,(333887/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [82,23,87],⟨146,true,(328713/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [32,38,79],⟨237,true,(153771/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [51,82,78],⟨469,true,(18211/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,5⟩)) [13,90,15,74,60],⟨135,true,(1113/6250)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 3 7 9)) [92,24,48,89,35,23,62],⟨279,true,(79123/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 1 3 7)) [1,38,72,7,84,32,80],⟨126,true,(20471/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 4 9)) [89,48,24,92,16,41,65],⟨137,true,(19187/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,7))) [41,97,23],⟨134,true,(56387/200000)⟩⟩,
   ⟨.support (.pentagon (1,6,8,3,4) true) [91,62],⟨136,true,(132973/1000000)⟩⟩,
   ⟨.support (.pentagon (9,6,8,3,4) true) [93,67],⟨369,true,(18417/125000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [98],⟨123,false,(143613/200000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [89],⟨234,false,(150597/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [77,83,12,3,54,63],⟨145,false,(669627/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,1,false⟩) [101,32,99,96,52,53],⟨16,false,(746177/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,7,9,false⟩) [101,32,99,96,29,95,48],⟨679,true,(52541/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,3,7,false⟩) [61,39,27,96,97,92,47],⟨367,true,(122597/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,0,3,true⟩) [62,41,23,97,53,57],⟨37,false,(741779/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,2,3,true⟩) [62,41,23,97,101,102],⟨237,false,(590223/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,8,true⟩) [103,49,86,23,20,42,45],⟨378,true,(12979/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [108,106,38,32,15,94,86],⟨156,true,(57527/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,9),7,1,2,false⟩) [67,51,48,41,13,89,16],⟨127,true,(50947/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,9),7,1,5,false⟩) [67,51,48,41,94,90,26],⟨157,true,(9559/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,9),7,1,6,false⟩) [67,51,48,41,99,91,28],⟨167,true,(146503/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,4) 7)) [36,111,23],⟨124,true,(399047/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [49,23,112],⟨145,true,(5296/15625)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [82,23,113],⟨146,true,(16689/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [32,38,106],⟨237,true,(308597/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [32,40,100],⟨239,true,(41667/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [51,82,105],⟨469,true,(292359/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,5⟩)) [13,115,15,98,60],⟨135,true,(45111/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 3 7 9)) [117,24,48,114,118,23,62],⟨279,true,(158923/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 1 3 7)) [1,38,97,7,84,32,107],⟨126,true,(102499/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 4 9)) [114,48,24,117,16,41,65],⟨137,true,(48117/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,7))) [41,123,23],⟨134,true,(141117/500000)⟩⟩,
   ⟨.support (.pentagon (1,6,8,3,4) true) [116,62],⟨136,true,(135023/1000000)⟩⟩,
   ⟨.support (.pentagon (9,6,8,3,4) true) [119,67],⟨369,true,(147833/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [124],⟨123,false,(358883/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [114],⟨234,false,(600953/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [104,110,12,3,54,63],⟨145,false,(133887/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,1,false⟩) [127,32,125,122,52,53],⟨16,false,(745819/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,7,9,false⟩) [127,32,125,122,29,121,48],⟨679,true,(105401/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,3,7,false⟩) [61,39,27,122,123,117,109],⟨367,true,(2459/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,0,3,true⟩) [62,41,23,123,53,57],⟨37,false,(741767/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,2,3,true⟩) [62,41,23,123,127,128],⟨237,false,(294867/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,8,true⟩) [129,49,112,23,20,42,45],⟨378,true,(20767/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [134,132,38,32,15,120,112],⟨156,true,(58121/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,9),7,1,2,false⟩) [67,51,48,41,13,114,16],⟨127,true,(51013/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,9),7,1,5,false⟩) [67,51,48,41,120,115,26],⟨157,true,(154309/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,9),7,1,6,false⟩) [67,51,48,41,125,116,28],⟨167,true,(36953/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,4) 7)) [36,137,23],⟨124,true,(399311/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [49,23,138],⟨145,true,(340309/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [82,23,139],⟨146,true,(335089/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [32,38,132],⟨237,true,(6179/20000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [32,40,126],⟨239,true,(333833/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [51,82,131],⟨469,true,(146339/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,5⟩)) [13,141,15,124,60],⟨135,true,(90541/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 3 7 9)) [143,24,48,140,144,23,62],⟨279,true,(159093/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 1 3 7)) [1,38,123,7,84,32,133],⟨126,true,(102539/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 4 9)) [140,48,24,143,16,41,65],⟨137,true,(96309/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,7))) [41,149,23],⟨134,true,(282309/1000000)⟩⟩,
   ⟨.support (.pentagon (1,6,8,3,4) true) [142,62],⟨136,true,(2118/15625)⟩⟩,
   ⟨.support (.pentagon (9,6,8,3,4) true) [145,67],⟨369,true,(73997/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [150],⟨123,false,(717691/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [130,136,12,3,54,63],⟨145,false,(133877/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,7,9,false⟩) [153,32,151,148,29,147,48],⟨679,true,(105483/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,3,7,false⟩) [61,39,27,148,149,143,135],⟨367,true,(123049/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,0,3,true⟩) [62,41,23,149,53,57],⟨37,false,(185441/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,8,true⟩) [154,49,138,23,20,42,45],⟨378,true,(25959/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,9),7,1,2,false⟩) [67,51,48,41,13,140,16],⟨127,true,(204101/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,9),7,1,5,false⟩) [67,51,48,41,146,141,26],⟨157,true,(154677/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,9),7,1,6,false⟩) [67,51,48,41,151,142,28],⟨167,true,(2963/20000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,4) 7)) [36,159,23],⟨124,true,(1248/3125)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [49,23,160],⟨145,true,(340677/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [82,23,161],⟨146,true,(335427/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [32,38,156],⟨237,true,(309049/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [32,40,152],⟨239,true,(166997/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [51,82,155],⟨469,true,(7319/25000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,5⟩)) [13,163,15,150,60],⟨135,true,(90627/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 3 7 9)) [165,24,48,162,166,23,62],⟨279,true,(7957/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 1 3 7)) [1,38,149,7,84,32,157],⟨126,true,(25637/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 4 9)) [162,48,24,165,16,41,65],⟨137,true,(48163/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,7))) [41,171,23],⟨134,true,(141163/500000)⟩⟩,
   ⟨.support (.pentagon (1,6,8,3,4) true) [164,62],⟨136,true,(135689/1000000)⟩⟩,
   ⟨.support (.pentagon (9,6,8,3,4) true) [167,67],⟨369,true,(29607/200000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [172],⟨123,false,(358837/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,7,9,false⟩) [175,32,173,170,29,169,48],⟨679,true,(3297/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,3,7,false⟩) [61,39,27,170,171,165,158],⟨367,true,(61537/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,9),7,1,2,false⟩) [67,51,48,41,13,162,16],⟨127,true,(20411/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,9),7,1,5,false⟩) [67,51,48,41,168,163,26],⟨157,true,(154777/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,9),7,1,6,false⟩) [67,51,48,41,173,164,28],⟨167,true,(74119/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,4) 7)) [36,178,23],⟨124,true,(399369/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [49,23,179],⟨145,true,(340777/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [82,23,180],⟨146,true,(67103/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [32,38,177],⟨237,true,(154537/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [32,40,174],⟨239,true,(66807/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [51,82,176],⟨469,true,(292781/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,5⟩)) [13,182,15,172,60],⟨135,true,(1813/10000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 3 7 9)) [184,24,48,181,185,23,62],⟨279,true,(9947/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 1 3 7)) [1,38,171,7,84,32,157],⟨126,true,(102551/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 4 9)) [181,48,24,184,16,41,65],⟨137,true,(96331/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,8))) [39,189,27],⟨128,true,(288551/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,7))) [41,190,23],⟨134,true,(282331/1000000)⟩⟩,
   ⟨.support (.pentagon (1,6,8,3,4) true) [183,62],⟨136,true,(5429/40000)⟩⟩,
   ⟨.support (.pentagon (9,6,8,3,4) true) [186,67],⟨369,true,(74023/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [192],⟨123,false,(717669/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [181],⟨234,false,(600631/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [52,15,6,3,73,29,188],⟨579,true,(107359/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,3,7,false⟩) [61,39,27,189,190,184,158],⟨367,true,(123081/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,2,3,true⟩) [62,41,23,190,195,196],⟨237,false,(589597/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,3,false⟩) [199,198,38,32,195,190],⟨136,false,(59509/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,3,4,true⟩) [199,198,38,32,196,68],⟨346,false,(461581/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,4,7,true⟩) [199,198,38,32,88,68],⟨467,false,(74019/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,7,8,false⟩) [199,198,38,32,66,158],⟨678,false,(196791/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,9),7,1,2,false⟩) [67,51,48,41,13,181,16],⟨127,true,(204111/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,9),7,1,5,false⟩) [67,51,48,41,187,182,26],⟨157,true,(38701/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,9),7,1,6,false⟩) [67,51,48,41,193,183,28],⟨167,true,(7413/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,4) 7)) [36,204,23],⟨124,true,(39937/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [49,23,205],⟨145,true,(85201/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [82,23,206],⟨146,true,(335537/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [32,38,198],⟨237,true,(309081/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [32,40,194],⟨239,true,(167023/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [51,49,197],⟨459,true,(293359/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,5⟩)) [13,208,15,192,60],⟨135,true,(181313/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,5⟩)) [30,15,31,207,195],⟨245,true,(170881/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 3 7 9)) [210,24,48,207,211,23,62],⟨279,true,(31831/200000)⟩⟩,
   ⟨.support (.pentagon (1,6,8,3,4) true) [209,62],⟨136,true,(67867/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [207],⟨234,false,(60063/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,7,9,false⟩) [195,32,216,189,29,215,48],⟨679,true,(13189/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,3,7,false⟩) [61,39,27,189,190,210,158],⟨367,true,(61541/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,3,6,false⟩) [62,41,23,190,200,201],⟨367,false,(4011/10000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,9),7,1,5,false⟩) [67,51,48,41,213,208,26],⟨157,true,(154811/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,9),7,1,6,false⟩) [67,51,48,41,216,209,28],⟨167,true,(74133/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [49,23,221],⟨145,true,(340811/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [82,23,222],⟨146,true,(335543/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [32,38,219],⟨237,true,(154541/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [51,82,218],⟨469,true,(292789/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,5⟩)) [13,223,15,192,60],⟨135,true,(45329/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 4 9)) [207,48,24,225,16,41,65],⟨137,true,(24083/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,7))) [41,228,23],⟨134,true,(70583/250000)⟩⟩,
   ⟨.support (.pentagon (1,6,8,3,4) true) [224,62],⟨136,true,(16967/125000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [229],⟨123,false,(179417/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,1,false⟩) [231,32,230,189,52,53],⟨16,false,(149139/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,2,3,true⟩) [62,41,23,228,231,217],⟨237,false,(147399/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [233,219,38,32,15,227,221],⟨156,true,(2917/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,9),7,1,5,false⟩) [67,51,48,41,227,223,26],⟨157,true,(154813/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,9),7,1,6,false⟩) [67,51,48,41,230,224,28],⟨167,true,(37067/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [232,3,12],⟨156,false,(111939/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [49,23,235],⟨145,true,(340813/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [82,23,236],⟨146,true,(67109/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,7⟩)) [225,1,228,5,231],⟨37,true,(124331/500000)⟩⟩,
   ⟨.support (.pentagon (1,6,8,3,4) true) [239,62],⟨136,true,(135737/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [232,234,12,3,54,63],⟨145,false,(669367/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,1,2,true⟩) [231,32,241,189,231],⟨126,false,(488931/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,1,5,true⟩) [242,49,235,23,242],⟨157,false,(483367/1000000)⟩⟩]

def recordsRootppppmppmmppp : Array Endpoint := recordsThrough seedsRootppppmppmmppp stepsRootppppmppmmppp 177

private theorem areaRootppppmppmmpppSlice0 :
    runArea tableRootppppmppmmppp (seedRecords seedsRootppppmppmmppp) ((stepsRootppppmppmmppp.drop 0).take 20) =
      some (recordsThrough seedsRootppppmppmmppp stepsRootppppmppmmppp 20) := by decide +kernel

private theorem areaRootppppmppmmpppSlice1 :
    runArea tableRootppppmppmmppp (recordsThrough seedsRootppppmppmmppp stepsRootppppmppmmppp 20) ((stepsRootppppmppmmppp.drop 20).take 20) =
      some (recordsThrough seedsRootppppmppmmppp stepsRootppppmppmmppp 40) := by decide +kernel

private theorem areaRootppppmppmmpppSlice2 :
    runArea tableRootppppmppmmppp (recordsThrough seedsRootppppmppmmppp stepsRootppppmppmmppp 40) ((stepsRootppppmppmmppp.drop 40).take 20) =
      some (recordsThrough seedsRootppppmppmmppp stepsRootppppmppmmppp 60) := by decide +kernel

private theorem areaRootppppmppmmpppSlice3 :
    runArea tableRootppppmppmmppp (recordsThrough seedsRootppppmppmmppp stepsRootppppmppmmppp 60) ((stepsRootppppmppmmppp.drop 60).take 20) =
      some (recordsThrough seedsRootppppmppmmppp stepsRootppppmppmmppp 80) := by decide +kernel

private theorem areaRootppppmppmmpppSlice4 :
    runArea tableRootppppmppmmppp (recordsThrough seedsRootppppmppmmppp stepsRootppppmppmmppp 80) ((stepsRootppppmppmmppp.drop 80).take 20) =
      some (recordsThrough seedsRootppppmppmmppp stepsRootppppmppmmppp 100) := by decide +kernel

private theorem areaRootppppmppmmpppSlice5 :
    runArea tableRootppppmppmmppp (recordsThrough seedsRootppppmppmmppp stepsRootppppmppmmppp 100) ((stepsRootppppmppmmppp.drop 100).take 20) =
      some (recordsThrough seedsRootppppmppmmppp stepsRootppppmppmmppp 120) := by decide +kernel

private theorem areaRootppppmppmmpppSlice6 :
    runArea tableRootppppmppmmppp (recordsThrough seedsRootppppmppmmppp stepsRootppppmppmmppp 120) ((stepsRootppppmppmmppp.drop 120).take 20) =
      some (recordsThrough seedsRootppppmppmmppp stepsRootppppmppmmppp 140) := by decide +kernel

private theorem areaRootppppmppmmpppSlice7 :
    runArea tableRootppppmppmmppp (recordsThrough seedsRootppppmppmmppp stepsRootppppmppmmppp 140) ((stepsRootppppmppmmppp.drop 140).take 20) =
      some (recordsThrough seedsRootppppmppmmppp stepsRootppppmppmmppp 160) := by decide +kernel

private theorem areaRootppppmppmmpppSlice8 :
    runArea tableRootppppmppmmppp (recordsThrough seedsRootppppmppmmppp stepsRootppppmppmmppp 160) ((stepsRootppppmppmmppp.drop 160).take 17) =
      some (recordsThrough seedsRootppppmppmmppp stepsRootppppmppmmppp 177) := by decide +kernel

theorem recordsRootppppmppmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmppp) : RecordsHold A recordsRootppppmppmmppp := by
  have hsigns := signsRootppppmppmmppp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmppmmppp_sound S hp) (ancestorsRootppppmppmmppp_sound S hp) seedsRootppppmppmmppp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmppmmppp stepsRootppppmppmmppp 20) :=
    S.run_area hsigns hbase areaRootppppmppmmpppSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootppppmppmmppp stepsRootppppmppmmppp 40) :=
    S.run_area hsigns h0 areaRootppppmppmmpppSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootppppmppmmppp stepsRootppppmppmmppp 60) :=
    S.run_area hsigns h1 areaRootppppmppmmpppSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootppppmppmmppp stepsRootppppmppmmppp 80) :=
    S.run_area hsigns h2 areaRootppppmppmmpppSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootppppmppmmppp stepsRootppppmppmmppp 100) :=
    S.run_area hsigns h3 areaRootppppmppmmpppSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootppppmppmmppp stepsRootppppmppmmppp 120) :=
    S.run_area hsigns h4 areaRootppppmppmmpppSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootppppmppmmppp stepsRootppppmppmmppp 140) :=
    S.run_area hsigns h5 areaRootppppmppmmpppSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootppppmppmmppp stepsRootppppmppmmppp 160) :=
    S.run_area hsigns h6 areaRootppppmppmmpppSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootppppmppmmppp stepsRootppppmppmmppp 177) :=
    S.run_area hsigns h7 areaRootppppmppmmpppSlice8
  exact h8

def factorsRootppppmppmmppp : List PhysicalFactor := [
   ⟨.quadArea (3,1,0,2) true (.affine 0) [5,6] 1 13 5 0,[((-22010031/500000000),[]),((-93/125),[0]),((145383/250000),[0,0]),((93/125),[0,1]),((104617/250000),[0,2])]⟩,
   ⟨.quadArea (1,0,3,7) false (.original (.scalar 53)) [5] 1 84 228 240,[((-2994263473/125000000000),[]),((-124907/200000),[0]),((10997/12500),[0,8]),((-124907/200000),[2,8]),((124907/200000),[9])]⟩,
   ⟨.barycentric ⟨⟨(1,5,4),7,2,4,false⟩,242,49,23,235,207,214,0⟩,[((93/1000),[0,1]),((-93/1000),[0,3]),((483367/1000000),[1]),((93/1000),[1,5]),((-669367/1000000),[1,9]),((-93/1000),[3,5]),((669367/1000000),[3,9]),((93/1000),[4]),((-669367/1000000),[8])]⟩,
   ⟨.barycentric ⟨⟨(1,5,4),7,4,5,true⟩,242,49,23,235,238,0,0⟩,[((-93/1000),[0,3]),((93/1000),[0,4]),((-576367/1000000),[3,5]),((669367/1000000),[3,9]),((576367/1000000),[4]),((-669367/1000000),[4,9]),((669367/1000000),[5,8]),((-669367/1000000),[8])]⟩,
   ⟨.barycentric ⟨⟨(3,4,9),7,0,1,true⟩,67,51,48,41,1,2,4⟩,[((-131777269863/6250000000000),[]),((-93/1000),[0]),((-93/1000),[0,3]),((3160709891/6250000000),[0,8]),((-93/1000),[0,12])]⟩,
   ⟨.endpoint (4,6,7) false 202,[((74019/200000),[]),(1,[3,7]),((-1),[3,9]),((-1),[6]),(1,[6,9]),((-1),[7,8]),(1,[8])]⟩,
   ⟨.endpoint (1,3,4) true 62,[((-4885397921/12500000000),[]),(1,[0]),((-1),[0,3]),(1,[2,3])]⟩,
   ⟨.relation (.contact 1) true,[(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,8) false 34,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,3,5) true 31,[((-279/1000),[]),(1,[1,2]),((-1),[1,5]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (2,3,6) true 32,[((-93/1000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (2,4,7) true 36,[((-102259/1000000),[]),(1,[1]),((-1),[1,9]),(1,[3,9]),((-1),[8])]⟩,
   ⟨.endpoint (2,7,9) true 215,[((-31831/200000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (2,6,7) true 38,[((-93/1000),[]),(1,[1,7]),((-1),[1,9]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (2,6,8) false 39,[((-93/1000),[]),((-1),[1,7]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (3,4,7) true 41,[((907/1000),[]),((-1),[2,3]),(1,[2,8]),(1,[3,9]),((-1),[8]),((-1),[9])]⟩,
   ⟨.endpoint (3,4,8) true 42,[((907/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,11]),((-1),[10]),((-1),[11])]⟩,
   ⟨.endpoint (3,4,9) true 43,[((721/1000),[]),((-1),[2,3]),(1,[2,12]),(1,[3,13]),((-1),[12]),((-1),[13])]⟩,
   ⟨.endpoint (3,7,8) true 158,[((-25959/250000),[]),((-1),[2,8]),(1,[2,10]),(1,[8,11]),(1,[9]),((-1),[9,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,7,9) true 48,[((-93/1000),[]),((-1),[2,8]),(1,[2,12]),(1,[8,13]),(1,[9]),((-1),[9,12]),((-1),[13])]⟩,
   ⟨.endpoint (3,5,8) true 45,[((-113207/1000000),[]),((-1),[2,4]),(1,[2,10]),(1,[4,11]),(1,[5]),((-1),[5,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,5,6) true 44,[((-93/1000),[]),((-1),[2,4]),(1,[2,6]),(1,[4,7]),(1,[5]),((-1),[5,6]),((-1),[7])]⟩,
   ⟨.endpoint (3,6,8) true 46,[((-93/1000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (4,7,8) true 50,[((-93/1000),[]),(1,[3,9]),((-1),[3,11]),((-1),[8]),(1,[8,11]),((-1),[9,10]),(1,[10])]⟩,
   ⟨.endpoint (4,7,9) false 51,[((-93/1000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,5,7) false 49,[((-93/1000),[]),((-1),[3,5]),(1,[3,9]),(1,[4]),((-1),[4,9]),(1,[5,8]),((-1),[8])]⟩,
   ⟨.endpoint (4,5,9) false 212,[((-293359/1000000),[]),((-1),[3,5]),(1,[3,13]),(1,[4]),((-1),[4,13]),(1,[5,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,6,7) false 82,[((-94277/1000000),[]),((-1),[3,7]),(1,[3,9]),(1,[6]),((-1),[6,9]),(1,[7,8]),((-1),[8])]⟩,
   ⟨.endpoint (4,6,9) false 226,[((-292789/1000000),[]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[6,13]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,2,8) true 191,[((-288551/1000000),[]),((-1),[0,1]),(1,[0,10]),(1,[1,11])]⟩,
   ⟨.endpoint (1,2,5) false 15,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,3,4) true 229,[((179417/250000),[]),((-1),[0]),(1,[0,3]),((-1),[2,3])]⟩,
   ⟨.endpoint (1,3,7) true 228,[((-24083/250000),[]),((-1),[0]),(1,[0,8]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (1,4,7) false 23,[((-93/1000),[]),(1,[0,3]),((-1),[0,8]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (1,4,9) true 24,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,4,5) false 238,[((-340813/1000000),[]),(1,[0,3]),((-1),[0,4]),((-1),[3,5]),(1,[4])]⟩,
   ⟨.endpoint (1,7,9) true 29,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (1,5,9) true 26,[((-93/1000),[]),((-1),[0,4]),(1,[0,12]),(1,[4,13]),((-1),[5,12])]⟩,
   ⟨.endpoint (1,5,6) true 234,[((-2917/25000),[]),((-1),[0,4]),(1,[0,6]),(1,[4,7]),((-1),[5,6])]⟩,
   ⟨.endpoint (1,6,8) true 27,[((-93/1000),[]),((-1),[0,6]),(1,[0,10]),(1,[6,11]),((-1),[7,10])]⟩,
   ⟨.endpoint (0,2,8) true 8,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,3,7) true 240,[((-124331/500000),[]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (0,3,8) false 11,[((-156869/1000000),[]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (0,3,5) true 10,[((-93/1000),[]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (0,1,9) false 4,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 3,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,5,6) false 12,[((-93/1000),[]),((-1),[4,7]),(1,[5,6])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.pentagon (8,3,4,7,2) true true (.original (.scalar 66)),[((53013461409/125000000000),[1,2]),((-53013461409/125000000000),[1,11]),((-1023/1000),[2,8]),((74861538591/125000000000),[2,10]),((1023/1000),[8,11]),((1023/1000),[9]),((-1023/1000),[9,10]),((-74861538591/125000000000),[11])]⟩,
   ⟨.pentagon (8,3,4,7,6) true true (.original (.scalar 203)),[((314709/500000),[2,6]),((-1023/1000),[2,8]),((196791/500000),[2,10]),((-314709/500000),[6,11]),((-314709/500000),[7]),((314709/500000),[7,10]),((1023/1000),[8,11]),((1023/1000),[9]),((-1023/1000),[9,10]),((-196791/500000),[11])]⟩,
   ⟨.pentagon (6,7,9,1,2) true true (.original (.scalar 243)),[((-1023/1000),[0,6]),((1023/1000),[0,8]),((-534069/1000000),[1,7]),((534069/1000000),[1,9]),((488931/1000000),[6,9]),((-488931/1000000),[7,8])]⟩,
   ⟨.pentagon (1,5,2,6,7) true false (.original (.scalar 244)),[((539633/1000000),[0,6]),((-539633/1000000),[0,8]),((1023/1000),[4,7]),((-1023/1000),[4,9]),((-1023/1000),[5,6]),((1023/1000),[5,8]),((483367/1000000),[6,9]),((-483367/1000000),[7,8])]⟩,
   ⟨.pentagon (3,7,1,5,6) true false (.original (.scalar 220)),[((6219/10000),[2,4]),((-6219/10000),[2,6]),((4011/10000),[4,7]),((-1023/1000),[4,9]),((-6219/10000),[5]),((-4011/10000),[5,6]),((1023/1000),[5,8]),((1023/1000),[6,9]),((6219/10000),[7]),((-1023/1000),[7,8])]⟩,
   ⟨.pentagon (6,7,9,1,5) true true (.original (.scalar 237)),[((-1023/1000),[0,6]),((1023/1000),[0,8]),((-92661/200000),[4,7]),((92661/200000),[4,9]),((92661/200000),[5,6]),((-92661/200000),[5,8]),((111939/200000),[6,9]),((-111939/200000),[7,8])]⟩,
   ⟨.pentagon (0,2,8,3,5) true true (.original (.scalar 58)),[((1023/1000),[1,2]),((-5779089/12500000),[1,5])]⟩,
   ⟨.pentagon (7,1,0,2,8) true true (.original (.scalar 66)),[((-1023/1000),[0,1]),((74861538591/125000000000),[0,8]),((53013461409/125000000000),[0,10]),((1023/1000),[1,9]),((53013461409/125000000000),[8,11]),((-53013461409/125000000000),[9,10])]⟩,
   ⟨.relation (.quad (0,8,7,1) [5] false) true,[((-449/1000),[]),(1,[0,8]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.relation (.quad (1,5,2,3) [6] false) true,[((-449/1000),[]),(1,[0]),((-1),[0,4]),(1,[1,2]),((-1),[1,5])]⟩,
   ⟨.relation (.quad (1,5,2,8) [6] false) true,[((-449/1000),[]),((-1),[0,4]),(1,[0,10]),((-1),[1,5]),(1,[1,11])]⟩,
   ⟨.relation (.quad (1,3,4,9) [7] false) true,[((551/1000),[]),((-1),[0]),(1,[0,12]),((-1),[2,3]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.relation (.quad (1,5,4,9) [7] false) true,[((-449/1000),[]),((-1),[0,4]),(1,[0,12]),((-1),[3,5]),(1,[3,13]),(1,[4]),((-1),[12])]⟩,
   ⟨.relation (.quad (2,8,3,5) [6] false) true,[((-449/1000),[]),((-1),[1,5]),(1,[1,11]),((-1),[2,4]),(1,[2,10]),(1,[5]),((-1),[11])]⟩,
   ⟨.relation (.quad (2,8,3,7) [6] false) true,[((-449/1000),[]),((-1),[1,9]),(1,[1,11]),((-1),[2,8]),(1,[2,10]),(1,[9]),((-1),[11])]⟩,
   ⟨.quadSupport (5,0,2,3) false (.original (.scalar 56)) [6] (.opposite [6] [] (149/20)),[((13857/20000),[1,2]),((-13857/20000),[1,5]),((-527660761683/1000000000000),[2,4]),((527660761683/1000000000000),[5])]⟩,
   ⟨.supportEnvelope ⟨.quad (3,7,2,8) [6] true (.opposite [] [6] (149/20)),(3,7,8),(2,3,7),(2,3,8),true,true,false,(13857/20000),158,233⟩,[((-3826330641/62500000000),[]),((-294507/500000),[1,2]),((-25959/250000),[1,9]),((13857/20000),[1,11]),((-291/500000),[2,8]),((147399/250000),[2,10]),((-51627/500000),[8,11]),((291/500000),[9]),((51627/500000),[9,10]),((-147399/250000),[11])]⟩]

def polynomialsRootppppmppmmppp : List Polynomial := factorsRootppppmppmmppp.map PhysicalFactor.polynomial

theorem factorsRootppppmppmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmppp) : ∀ p ∈ polynomialsRootppppmppmmppp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppppmppmmppp_sound S hp) (signsRootppppmppmmppp_sound S hp) (recordsRootppppmppmmppp_sound S hp)
  decide +kernel

def midRootppppmppmmppp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((385893/1000000),(10993/12500)),((10571/100000),(617011/1000000)),((33081/250000),(599997/1000000)),((91067/250000),(171459/200000)),((37733/200000),(635977/1000000)),((129987/500000),(45669/62500)),((63383/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootppppmppmmppp : Box := [((528203/1000000),(871027/1000000)),((26483/62500),(82777/100000)),((93/250),(6523/10000)),((26483/62500),(82777/100000)),((26691/250000),(108739/200000)),((68339/500000),(544027/1000000)),((473819/1000000),(82777/100000)),((37733/200000),(263657/500000)),((329317/1000000),(674861/1000000)),((644893/1000000),(86261/100000)),((356243/500000),1),((112339/1000000),(29723/62500)),((26691/250000),(214293/500000)),((417837/500000),1)]

def cutsRootppppmppmmppp : List Cut := [
   ⟨18,2,false,(332507/500000)⟩,
   ⟨18,3,true,(390489/1000000)⟩,
   ⟨21,11,false,(269213/500000)⟩,
   ⟨27,3,true,(403341/1000000)⟩,
   ⟨23,11,false,(259363/500000)⟩,
   ⟨29,7,false,(155397/250000)⟩,
   ⟨13,8,true,(271221/1000000)⟩,
   ⟨22,7,false,(275323/500000)⟩,
   ⟨33,9,true,(127599/250000)⟩,
   ⟨14,6,true,(101367/250000)⟩,
   ⟨20,9,true,(307809/500000)⟩,
   ⟨36,5,false,(288293/500000)⟩,
   ⟨10,4,false,(569821/1000000)⟩,
   ⟨67,1,false,(174029/200000)⟩,
   ⟨8,3,false,(174029/200000)⟩,
   ⟨2,8,false,(364763/500000)⟩,
   ⟨3,8,false,(22637/31250)⟩,
   ⟨4,8,true,(162451/500000)⟩,
   ⟨41,11,true,(53439/500000)⟩,
   ⟨43,11,false,(101629/200000)⟩,
   ⟨9,1,false,(416687/500000)⟩,
   ⟨9,11,false,(126273/250000)⟩,
   ⟨18,2,false,(662939/1000000)⟩,
   ⟨35,0,false,(439171/500000)⟩,
   ⟨27,3,true,(207183/500000)⟩,
   ⟨46,4,true,(105881/1000000)⟩,
   ⟨23,6,false,(842953/1000000)⟩,
   ⟨22,7,false,(543759/1000000)⟩,
   ⟨14,6,true,(467299/1000000)⟩,
   ⟨26,8,false,(715409/1000000)⟩,
   ⟨44,5,true,(132387/1000000)⟩,
   ⟨20,9,true,(155887/250000)⟩,
   ⟨36,5,false,(566337/1000000)⟩,
   ⟨10,4,false,(554867/1000000)⟩,
   ⟨47,5,true,(16753/125000)⟩,
   ⟨48,3,false,(416687/500000)⟩,
   ⟨2,8,false,(349503/500000)⟩,
   ⟨3,8,false,(694483/1000000)⟩,
   ⟨4,8,true,(163503/500000)⟩,
   ⟨41,11,true,(55797/500000)⟩,
   ⟨45,12,true,(105881/1000000)⟩,
   ⟨9,1,false,(415661/500000)⟩,
   ⟨9,11,false,(503017/1000000)⟩,
   ⟨18,2,false,(654129/1000000)⟩,
   ⟨18,12,false,(432707/1000000)⟩,
   ⟨35,0,false,(218041/250000)⟩,
   ⟨27,3,true,(418827/1000000)⟩,
   ⟨46,4,true,(106631/1000000)⟩,
   ⟨23,6,false,(166501/200000)⟩,
   ⟨23,11,false,(119887/250000)⟩,
   ⟨22,7,false,(533569/1000000)⟩,
   ⟨14,6,true,(234853/500000)⟩,
   ⟨26,8,false,(136359/200000)⟩,
   ⟨20,9,true,(160257/250000)⟩,
   ⟨36,5,false,(548323/1000000)⟩,
   ⟨10,4,false,(109239/200000)⟩,
   ⟨47,5,true,(33969/250000)⟩,
   ⟨48,1,true,(418827/1000000)⟩,
   ⟨48,3,false,(415661/500000)⟩,
   ⟨4,8,true,(164097/500000)⟩,
   ⟨41,11,true,(11187/100000)⟩,
   ⟨45,12,true,(106631/1000000)⟩,
   ⟨9,1,false,(51781/62500)⟩,
   ⟨18,2,false,(653257/1000000)⟩,
   ⟨18,12,false,(53899/125000)⟩,
   ⟨35,0,false,(87167/100000)⟩,
   ⟨27,3,true,(211309/500000)⟩,
   ⟨46,4,true,(106691/1000000)⟩,
   ⟨23,6,false,(41411/50000)⟩,
   ⟨23,11,false,(477883/1000000)⟩,
   ⟨22,7,false,(132243/250000)⟩,
   ⟨14,6,true,(471061/1000000)⟩,
   ⟨26,8,false,(339183/500000)⟩,
   ⟨20,9,true,(643033/1000000)⟩,
   ⟨36,5,false,(546021/1000000)⟩,
   ⟨10,4,false,(136189/250000)⟩,
   ⟨47,5,true,(8537/62500)⟩,
   ⟨48,1,true,(211309/500000)⟩,
   ⟨48,3,false,(51781/62500)⟩,
   ⟨4,8,true,(329057/1000000)⟩,
   ⟨41,11,true,(112251/1000000)⟩,
   ⟨45,12,true,(106691/1000000)⟩,
   ⟨9,1,false,(828099/1000000)⟩,
   ⟨18,2,false,(326257/500000)⟩,
   ⟨18,12,false,(214553/500000)⟩,
   ⟨35,0,false,(871157/1000000)⟩,
   ⟨27,3,true,(211677/500000)⟩,
   ⟨46,4,true,(53377/500000)⟩,
   ⟨23,6,false,(413931/500000)⟩,
   ⟨23,11,false,(476691/1000000)⟩,
   ⟨22,7,false,(263939/500000)⟩,
   ⟨14,6,true,(18927/40000)⟩,
   ⟨26,8,false,(337817/500000)⟩,
   ⟨20,9,true,(64447/100000)⟩,
   ⟨36,5,false,(544511/1000000)⟩,
   ⟨10,4,false,(543971/1000000)⟩,
   ⟨47,5,true,(68333/500000)⟩,
   ⟨48,1,true,(211677/500000)⟩,
   ⟨48,3,false,(828099/1000000)⟩,
   ⟨4,8,true,(329231/1000000)⟩,
   ⟨41,11,true,(22461/200000)⟩,
   ⟨45,12,true,(53377/500000)⟩,
   ⟨9,1,false,(165569/200000)⟩,
   ⟨18,2,false,(652383/1000000)⟩,
   ⟨18,12,false,(428813/1000000)⟩,
   ⟨35,0,false,(34843/40000)⟩,
   ⟨27,3,true,(8473/20000)⟩,
   ⟨46,4,true,(26691/250000)⟩,
   ⟨23,6,false,(827803/1000000)⟩,
   ⟨23,11,false,(237927/500000)⟩,
   ⟨22,7,false,(32967/62500)⟩,
   ⟨14,6,true,(473611/1000000)⟩,
   ⟨26,8,false,(337581/500000)⟩,
   ⟨20,9,true,(322367/500000)⟩,
   ⟨36,5,false,(108841/200000)⟩,
   ⟨10,4,false,(543791/1000000)⟩,
   ⟨47,5,true,(68339/500000)⟩,
   ⟨48,1,true,(8473/20000)⟩,
   ⟨48,3,false,(165569/200000)⟩,
   ⟨4,8,true,(164651/500000)⟩,
   ⟨41,11,true,(112339/1000000)⟩,
   ⟨45,12,true,(26691/250000)⟩,
   ⟨9,1,false,(51737/62500)⟩,
   ⟨18,2,false,(326157/500000)⟩,
   ⟨18,12,false,(3429/8000)⟩,
   ⟨35,0,false,(871027/1000000)⟩,
   ⟨27,3,true,(42371/100000)⟩,
   ⟨23,6,false,(82777/100000)⟩,
   ⟨23,11,false,(475639/1000000)⟩,
   ⟨22,7,false,(263677/500000)⟩,
   ⟨14,6,true,(236891/500000)⟩,
   ⟨26,8,false,(674917/1000000)⟩,
   ⟨20,9,true,(10076/15625)⟩,
   ⟨36,5,false,(27203/50000)⟩,
   ⟨10,4,false,(271857/500000)⟩,
   ⟨48,1,true,(42371/100000)⟩,
   ⟨48,3,false,(51737/62500)⟩,
   ⟨4,8,true,(329317/1000000)⟩,
   ⟨9,1,false,(82777/100000)⟩,
   ⟨18,2,false,(6523/10000)⟩,
   ⟨18,12,false,(214293/500000)⟩,
   ⟨27,3,true,(26483/62500)⟩,
   ⟨23,11,false,(29723/62500)⟩,
   ⟨22,7,false,(263657/500000)⟩,
   ⟨14,6,true,(473819/1000000)⟩,
   ⟨26,8,false,(674861/1000000)⟩,
   ⟨20,9,true,(644893/1000000)⟩,
   ⟨36,5,false,(544027/1000000)⟩,
   ⟨10,4,false,(108739/200000)⟩,
   ⟨48,1,true,(26483/62500)⟩,
   ⟨48,3,false,(82777/100000)⟩]

theorem midRootppppmppmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmppp) : midRootppppmppmmppp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppppmppmmppp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppppmppmmppp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmppp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmppp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmppp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmppp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmppp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmppp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmppp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmppp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmppp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmppp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmppp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmppp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmppp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmppp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmppp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmppp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmppp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmppp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmppp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmppp) (by decide +kernel) hp))
  exact b20

theorem boxRootppppmppmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmppp) : boxRootppppmppmmppp.Holds x := by
  have hb := midRootppppmppmmppp_sound S hp
  have hf := factorsRootppppmppmmppp_sound S hp
  have b0 : Box.Holds [((528203/1000000),(439171/500000)),((104617/250000),(416687/500000)),((93/250),(662939/1000000)),((207183/500000),(174029/200000)),((105881/1000000),(569821/1000000)),((132387/1000000),(288293/500000)),((467299/1000000),(842953/1000000)),((37733/200000),(543759/1000000)),((162451/500000),(715409/1000000)),((155887/250000),(86261/100000)),((356243/500000),1),((53439/500000),(126273/250000)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppppmppmmppp.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((528203/1000000),(218041/250000)),((418827/1000000),(51781/62500)),((93/250),(653257/1000000)),((418827/1000000),(415661/500000)),((106631/1000000),(109239/200000)),((33969/250000),(548323/1000000)),((234853/500000),(166501/200000)),((37733/200000),(533569/1000000)),((164097/500000),(136359/200000)),((160257/250000),(86261/100000)),((356243/500000),1),((11187/100000),(119887/250000)),((106631/1000000),(432707/1000000)),((417837/500000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootppppmppmmppp.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((528203/1000000),(871157/1000000)),((211309/500000),(828099/1000000)),((93/250),(326257/500000)),((211677/500000),(51781/62500)),((53377/500000),(543971/1000000)),((8537/62500),(544511/1000000)),((18927/40000),(413931/500000)),((37733/200000),(263939/500000)),((329057/1000000),(337817/500000)),((64447/100000),(86261/100000)),((356243/500000),1),((112251/1000000),(476691/1000000)),((106691/1000000),(214553/500000)),((417837/500000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootppppmppmmppp.drop 64).take 32) (by decide +kernel)
  have b3 : Box.Holds [((528203/1000000),(871027/1000000)),((8473/20000),(51737/62500)),((93/250),(326157/500000)),((42371/100000),(165569/200000)),((26691/250000),(543791/1000000)),((68339/500000),(108841/200000)),((473611/1000000),(82777/100000)),((37733/200000),(32967/62500)),((164651/500000),(337581/500000)),((322367/500000),(86261/100000)),((356243/500000),1),((112339/1000000),(237927/500000)),((26691/250000),(3429/8000)),((417837/500000),1)] x :=
    refineBox_sound b2 hf (cs := (cutsRootppppmppmmppp.drop 96).take 32) (by decide +kernel)
  have b4 : Box.Holds [((528203/1000000),(871027/1000000)),((26483/62500),(82777/100000)),((93/250),(6523/10000)),((26483/62500),(82777/100000)),((26691/250000),(108739/200000)),((68339/500000),(544027/1000000)),((473819/1000000),(82777/100000)),((37733/200000),(263657/500000)),((329317/1000000),(674861/1000000)),((644893/1000000),(86261/100000)),((356243/500000),1),((112339/1000000),(29723/62500)),((26691/250000),(214293/500000)),((417837/500000),1)] x :=
    refineBox_sound b3 hf (cs := (cutsRootppppmppmmppp.drop 128).take 23) (by decide +kernel)
  exact b4

def combinationRootppppmppmmppp : Combination := ⟨[.coordinate 12 true,.coordinate 0 false,.coordinate 13 true,.physical 48,.coordinate 0 true,.coordinate 4 true,.physical 49,.coordinate 8 true,.coordinate 3 false,.coordinate 9 false,.coordinate 4 false,.coordinate 10 false,.coordinate 8 false,.coordinate 1 true,.coordinate 2 false,.coordinate 6 false,.coordinate 5 false,.coordinate 13 false,.physical 50,.coordinate 2 true,.coordinate 11 false,.coordinate 12 false,.coordinate 10 true,.coordinate 11 true,.coordinate 1 false,.coordinate 3 true,.coordinate 5 true,.coordinate 9 true,.coordinate 6 true,.coordinate 7 true,.coordinate 7 false,.physical 41,.physical 45,.physical 9,.physical 30,.physical 17,.physical 18,.physical 32,.physical 6,.physical 35,.physical 38,.physical 31,.physical 15,.physical 23,.physical 11,.physical 19,.physical 16,.physical 25,.physical 37,.physical 34,.physical 22,.physical 14,.physical 28,.physical 5,.physical 26,.physical 40,.physical 20,.physical 36,.physical 42,.physical 39,.physical 12,.physical 24,.physical 47,.physical 0,.physical 1,.physical 59,.physical 66,.physical 60,.physical 61,.physical 62,.physical 63,.physical 64,.physical 65,.physical 7,.physical 8,.physical 58,.physical 57,.physical 54,.physical 53,.physical 55,.physical 56,.physical 51,.physical 52],
   [(2,[0,1]),
    (2,[2,3]),
    (8,[4,5,6]),
    (10,[4,6,7]),
    (7,[4,8,9]),
    (3,[4,6,8]),
    (1,[4,10,11]),
    (1,[4,9,12]),
    (1,[4,6,11]),
    (2,[13,14,15]),
    (2,[3,13,16]),
    (2,[13,17,18]),
    (1,[11,19,19]),
    (13,[5,9,19]),
    (7,[5,19,20]),
    (1,[5,19,21]),
    (19,[5,17,19]),
    (1,[11,19,22]),
    (2,[11,19,23]),
    (33,[0,14,19]),
    (32,[2,11,19]),
    (11,[9,19,24]),
    (2,[6,8,19]),
    (8,[11,16,19]),
    (6,[11,12,19]),
    (14,[9,11,19]),
    (15,[9,25,26]),
    (1,[14,15,25]),
    (7,[5,9,23]),
    (1,[5,6,9]),
    (1,[3,26,27]),
    (4,[12,15,26]),
    (1,[12,20,26]),
    (5,[12,17,26]),
    (1,[3,11,26]),
    (12,[1,9,28]),
    (10,[9,24,28]),
    (6,[8,9,28]),
    (1,[8,18,28]),
    (1,[9,9,28]),
    (2,[7,9,29]),
    (1,[6,7,29]),
    (1,[6,24,29]),
    (1,[8,9,29]),
    (6,[2,7,11]),
    (21,[2,7,17]),
    (4,[7,17,18]),
    (12,[6,7,18]),
    (29,[2,3,27]),
    (16,[3,14,27]),
    (6,[11,16,27]),
    (10,[3,27,30]),
    (2,[3,20,27]),
    (4,[3,18,27]),
    (6,[0,14,22]),
    (24,[3,18,22]),
    (2,[23,23,24]),
    (2,[0,1,23]),
    (32,[2,8,23]),
    (20,[9,23,24]),
    (7,[0,2,14]),
    (11,[0,2,8]),
    (7,[0,1,14]),
    (10,[0,1,8]),
    (1,[0,1,10]),
    (2,[0,1,16]),
    (18,[0,1,9]),
    (7,[2,3,14]),
    (27,[2,8,9]),
    (24,[2,3,20]),
    (7,[1,1,10]),
    (12,[1,15,24]),
    (6,[1,10,14]),
    (2,[1,3,14]),
    (6,[1,8,15]),
    (2,[1,10,15]),
    (6,[1,10,12]),
    (24,[1,9,10]),
    (3,[1,12,17]),
    (3,[1,9,11]),
    (1,[9,9,24]),
    (3,[6,9,24]),
    (8,[3,20,24]),
    (6,[3,18,24]),
    (12,[12,14,14]),
    (9,[3,14,16]),
    (3,[8,9,10]),
    (16,[8,9,16]),
    (6,[9,10,15]),
    (2,[3,10,30]),
    (5,[9,10,17]),
    (3,[3,10,18]),
    (2,[3,15,16]),
    (5,[3,16,30]),
    (1,[3,12,16]),
    (3,[3,16,20]),
    (1,[3,16,18]),
    (1,[3,12,30]),
    (3,[3,12,20]),
    (1,[11,31]),
    (3,[6,31]),
    (1,[5,32]),
    (10,[27,32]),
    (19,[1,32]),
    (31,[14,32]),
    (3,[20,32]),
    (11,[21,32]),
    (14,[17,32]),
    (2,[25,33]),
    (5,[28,33]),
    (23,[29,33]),
    (5,[17,33]),
    (1,[6,34]),
    (4,[4,35]),
    (1,[28,35]),
    (8,[2,35]),
    (2,[26,36]),
    (35,[0,37]),
    (30,[11,38]),
    (73,[12,39]),
    (19,[19,40]),
    (7,[27,40]),
    (1,[1,41]),
    (3,[27,42]),
    (1,[23,42]),
    (11,[14,42]),
    (2,[43]),
    (1,[5,43]),
    (1,[23,43]),
    (16,[44]),
    (11,[27,44]),
    (23,[22,44]),
    (10,[23,44]),
    (1,[26,45]),
    (1,[15,46]),
    (2,[27,47]),
    (6,[48]),
    (19,[4,48]),
    (54,[25,48]),
    (5,[23,48]),
    (14,[2,48]),
    (2,[10,48]),
    (1,[16,48]),
    (12,[9,48]),
    (24,[49]),
    (1,[4,49]),
    (7,[19,49]),
    (33,[27,49]),
    (2,[2,49]),
    (4,[10,49]),
    (30,[16,49]),
    (11,[30,49]),
    (5,[20,49]),
    (100,[21,49]),
    (3,[6,49]),
    (1,[25,50]),
    (16,[51]),
    (11,[4,51]),
    (11,[19,51]),
    (2,[5,51]),
    (13,[27,51]),
    (2,[22,51]),
    (5,[16,51]),
    (1,[6,51]),
    (21,[26,52]),
    (4,[9,52]),
    (1,[11,53]),
    (16,[54]),
    (39,[27,54]),
    (1,[22,54]),
    (2,[2,54]),
    (32,[1,54]),
    (13,[14,54]),
    (4,[15,54]),
    (25,[30,54]),
    (7,[20,54]),
    (9,[55]),
    (3,[27,55]),
    (18,[24,55]),
    (4,[8,55]),
    (2,[10,55]),
    (27,[56]),
    (4,[4,56]),
    (33,[19,56]),
    (46,[25,56]),
    (2,[5,56]),
    (14,[27,56]),
    (6,[22,56]),
    (7,[2,56]),
    (5,[16,56]),
    (5,[20,56]),
    (2,[6,57]),
    (3,[3,58]),
    (3,[24,59]),
    (15,[26,60]),
    (5,[26,61]),
    (13,[9,62]),
    (1,[11,63]),
    (7,[3,64]),
    (9,[3,65]),
    (1,[3,66]),
    (1,[11,67]),
    (5,[24,68]),
    (1,[8,68]),
    (11,[0,69]),
    (27,[12,69]),
    (1,[19,70]),
    (7,[71]),
    (2,[13,71]),
    (10,[19,71]),
    (7,[25,71]),
    (6,[28,71]),
    (1,[22,71]),
    (7,[20,71]),
    (10,[28,72]),
    (8,[23,72]),
    (29,[2,72]),
    (4,[1,72]),
    (9,[14,72]),
    (9,[16,72]),
    (11,[30,72]),
    (14,[9,72]),
    (7,[3,73]),
    (2,[2,74]),
    (11,[30,74]),
    (1,[20,74]),
    (2,[18,74]),
    (2,[3,75]),
    (3,[11,76]),
    (38,[9,77]),
    (1,[3,78]),
    (1,[11,79]),
    (2,[3,80]),
    (1,[3,81]),
    (4,[3,82])]⟩

theorem terminalRootppppmppmmppp_checked : combinationRootppppmppmmppp.check polynomialsRootppppmppmmppp boxRootppppmppmmppp = true := by decide +kernel

theorem caseRootppppmppmmppp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppppmppmmppp) : False :=
  Combination.false_of_check (boxRootppppmppmmppp_sound S hp) (factorsRootppppmppmmppp_sound S hp) terminalRootppppmppmmppp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
