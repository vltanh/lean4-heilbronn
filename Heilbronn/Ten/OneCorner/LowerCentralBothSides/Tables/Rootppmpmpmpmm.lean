module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmpmpm

/-! Exact signed and affine deductions for rootppmpmpmpmm. -/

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

def pathRootppmpmpmpmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) true,Bracket.fact (0,5,6) false,Bracket.fact (6,8,9) true,Bracket.fact (4,5,7) false,Bracket.fact (2,6,7) true,Bracket.fact (7,8,9) false,Bracket.fact (0,4,5) false]

def inputRootppmpmpmpmm : Box := [((347/500),(175223/200000)),((210483/500000),(856839/1000000)),((93/250),(379071/500000)),((210483/500000),(856839/1000000)),((53073/500000),(301491/500000)),((75517/500000),(540109/1000000)),((95463/250000),(171459/200000)),((271433/1000000),(628441/1000000)),((142197/500000),(700031/1000000)),((56159/100000),(86261/100000)),((356243/500000),1),((54269/500000),(18673/31250)),((53073/500000),(227731/500000)),((420223/500000),1)]

theorem inputRootppmpmpmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmpmpmm) : inputRootppmpmpmpmm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppmpmpmpm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpmpmpmm) (by decide +kernel) hp))) (boxRootppmpmpmpm_sound S (scope_sound (earlier := pathRootppmpmpmpm) (later := pathRootppmpmpmpmm) (by decide +kernel) hp))
  exact b₀

def traceRootppmpmpmpmm : List SignStep := [
   .box (0,3,7) true (-15433548799/500000000000),
   .box (0,6,9) true (-27755993/800000000),
   .box (0,7,8) false (4542177719/250000000000),
   .box (1,3,5) false (10067301/250000000),
   .box (1,4,5) false (-48631777353/500000000000),
   .box (2,3,5) true (12635038279/250000000000),
   .box (3,5,9) false (-17858295971/500000000000),
   .box (4,5,8) true (440514423/15625000000),
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (1,7,8) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(3,6,8),[],9,Bracket.fact (3,6,9) false⟩,
   .extreme 0 2 true ⟨(4,5,9),[],0,Bracket.fact (5,9,0) true⟩,
   .extreme 2 8 true ⟨(4,6,9),[],8,Bracket.fact (4,6,8) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(1,3,4),[7],6,Bracket.fact (1,3,6) false⟩ true (290951079/500000000) .box,
   .capacity ⟨(4,5,9),[7],6,Bracket.fact (4,5,6) true⟩ false (318656416719/500000000000) .box,
   .plucker ⟨0,1,4,5,6⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,1,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨4,1,2,5,7⟩ (Bracket.fact (4,2,7) false),
   .plucker ⟨4,1,2,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,1,5,6,7⟩ (Bracket.fact (4,6,7) false),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,3) true),
   .plucker ⟨5,0,1,3,8⟩ (Bracket.fact (5,0,8) true),
   .plucker ⟨5,0,1,4,7⟩ (Bracket.fact (5,0,7) false),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,0,3,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨6,0,1,3,5⟩ (Bracket.fact (6,0,3) true),
   .plucker ⟨6,0,2,3,8⟩ (Bracket.fact (6,0,8) true),
   .plucker ⟨8,0,6,7,9⟩ (Bracket.fact (8,6,7) false),
   .plucker ⟨9,0,6,7,8⟩ (Bracket.fact (9,6,7) true)]

def tableRootppmpmpmpmm : List SFact := conclusions (initial ++ pathRootppmpmpmpmm) traceRootppmpmpmpmm

theorem signsRootppmpmpmpmm_checked :
    replaySigns inputRootppmpmpmpmm (initial ++ pathRootppmpmpmpmm) traceRootppmpmpmpmm = some tableRootppmpmpmpmm := by decide +kernel

theorem signsRootppmpmpmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmpmpmm) : AllHold (SFact.Holds V) tableRootppmpmpmpmm :=
  S.stage_signs hp (inputRootppmpmpmpmm_sound S hp) signsRootppmpmpmpmm_checked

def seedsRootppmpmpmpmm : List (Seed × ℚ) := [
   (.cost (0,1,3) false [5,6],(347/500)),
   (.floor (0,1,4) false,(73037601/250000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.ancestor ⟨23,true,(78889/500000)⟩ 0,(78889/500000)),
   (.floor (0,2,4) true,(210483/500000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.ancestor ⟨26,true,(145469/1000000)⟩ 1,(145469/1000000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,3,4) true [5,6],(347/500)),
   (.ancestor ⟨35,true,(1743/15625)⟩ 2,(1743/15625)),
   (.ancestor ⟨36,true,(1743/15625)⟩ 3,(1743/15625)),
   (.cost (0,3,7) true [5,6],(347/500)),
   (.ancestor ⟨38,true,(156869/1000000)⟩ 4,(156869/1000000)),
   (.cost (0,3,9) true [5,6],(347/500)),
   (.cost (0,4,5) false [],(93/1000)),
   (.cost (0,4,6) false [5],(279/1000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (0,5,9) true [],(93/1000)),
   (.cost (0,7,8) false [5,6],(347/500)),
   (.cost (0,8,9) true [5,6],(347/500)),
   (.floor (1,2,3) true,(209048921/500000000)),
   (.floor (1,2,4) true,(210483/500000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,9) true [],(93/1000)),
   (.cost (1,3,4) true [7],(279/1000)),
   (.ancestor ⟨135,true,(80871/250000)⟩ 5,(80871/250000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.ancestor ⟨138,true,(37697/250000)⟩ 6,(37697/250000)),
   (.ancestor ⟨139,true,(123963/1000000)⟩ 7,(123963/1000000)),
   (.ancestor ⟨145,true,(328101/1000000)⟩ 8,(328101/1000000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨156,true,(34371/250000)⟩ 9,(34371/250000)),
   (.ancestor ⟨157,true,(142101/1000000)⟩ 10,(142101/1000000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.ancestor ⟨235,true,(37819/250000)⟩ 11,(37819/250000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.ancestor ⟨248,true,(38523/250000)⟩ 12,(38523/250000)),
   (.ancestor ⟨257,true,(119777/1000000)⟩ 13,(119777/1000000)),
   (.ancestor ⟨259,true,(123477/1000000)⟩ 14,(123477/1000000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.ancestor ⟨268,true,(132659/1000000)⟩ 15,(132659/1000000)),
   (.ancestor ⟨278,true,(318659/1000000)⟩ 16,(318659/1000000)),
   (.ancestor ⟨279,true,(24479/200000)⟩ 17,(24479/200000)),
   (.ancestor ⟨345,true,(310013/1000000)⟩ 18,(310013/1000000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,5,6) false [],(93/1000)),
   (.ancestor ⟨357,true,(286073/1000000)⟩ 19,(286073/1000000)),
   (.ancestor ⟨358,true,(114077/1000000)⟩ 20,(114077/1000000)),
   (.ancestor ⟨359,true,(394867/1000000)⟩ 21,(394867/1000000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.ancestor ⟨378,true,(4197/40000)⟩ 22,(4197/40000)),
   (.ancestor ⟨389,true,(119711/1000000)⟩ 23,(119711/1000000)),
   (.cost (4,5,7) false [],(93/1000)),
   (.ancestor ⟨459,true,(296313/1000000)⟩ 24,(296313/1000000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (4,6,9) false [7],(279/1000)),
   (.ancestor ⟨478,true,(93089/1000000)⟩ 25,(93089/1000000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.ancestor ⟨489,true,(279089/1000000)⟩ 26,(279089/1000000)),
   (.ancestor ⟨567,true,(100073/1000000)⟩ 27,(100073/1000000)),
   (.ancestor ⟨569,true,(78841/500000)⟩ 28,(78841/500000)),
   (.cost (6,7,8) false [],(93/1000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.cost (6,8,9) true [],(93/1000)),
   (.cost (7,8,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(150137900097/200000000000)),
   (.cap (0,1,3) false .box,(175223/200000)),
   (.cap (0,1,4) false .box,(150137900097/200000000000)),
   (.cap (0,1,8) false .box,(175223/200000)),
   (.cap (0,2,4) true .box,(856839/1000000)),
   (.cap (0,2,9) true .box,(856839/1000000)),
   (.cap (0,3,4) true .box,(105425081/125000000)),
   (.ancestor ⟨37,false,(73153/100000)⟩ 29,(73153/100000)),
   (.cap (0,3,9) true .box,(120064211/125000000)),
   (.cap (0,4,8) false .box,(238577298073/250000000000)),
   (.cap (0,4,9) true .box,(750693/1000000)),
   (.ancestor ⟨67,false,(260543/500000)⟩ 30,(260543/500000)),
   (.cap (0,7,8) false .box,(207935611007/250000000000)),
   (.ancestor ⟨79,false,(59207/100000)⟩ 31,(59207/100000)),
   (.cap (0,8,9) true .box,(247119781363/250000000000)),
   (.ancestor ⟨123,false,(721/1000)⟩ 32,(721/1000)),
   (.cap (1,3,4) true .box,(290951079/500000000)),
   (.ancestor ⟨137,false,(357031/1000000)⟩ 33,(357031/1000000)),
   (.ancestor ⟨146,false,(52139/100000)⟩ 34,(52139/100000)),
   (.cap (1,4,8) false .box,(403823337309/500000000000)),
   (.cap (2,3,4) true .box,(289517/500000)),
   (.ancestor ⟨247,false,(528313/1000000)⟩ 35,(528313/1000000)),
   (.cap (3,4,9) true .box,(247138557097/500000000000)),
   (.ancestor ⟨469,false,(105909/200000)⟩ 36,(105909/200000)),
   (.cap (4,8,9) false .box,(8650702417/12500000000))]

def ancestorsRootppmpmpmpmm : Array Endpoint := #[
   ⟨23,true,(78889/500000)⟩,
   ⟨26,true,(145469/1000000)⟩,
   ⟨35,true,(1743/15625)⟩,
   ⟨36,true,(1743/15625)⟩,
   ⟨38,true,(156869/1000000)⟩,
   ⟨135,true,(80871/250000)⟩,
   ⟨138,true,(37697/250000)⟩,
   ⟨139,true,(123963/1000000)⟩,
   ⟨145,true,(328101/1000000)⟩,
   ⟨156,true,(34371/250000)⟩,
   ⟨157,true,(142101/1000000)⟩,
   ⟨235,true,(37819/250000)⟩,
   ⟨248,true,(38523/250000)⟩,
   ⟨257,true,(119777/1000000)⟩,
   ⟨259,true,(123477/1000000)⟩,
   ⟨268,true,(132659/1000000)⟩,
   ⟨278,true,(318659/1000000)⟩,
   ⟨279,true,(24479/200000)⟩,
   ⟨345,true,(310013/1000000)⟩,
   ⟨357,true,(286073/1000000)⟩,
   ⟨358,true,(114077/1000000)⟩,
   ⟨359,true,(394867/1000000)⟩,
   ⟨378,true,(4197/40000)⟩,
   ⟨389,true,(119711/1000000)⟩,
   ⟨459,true,(296313/1000000)⟩,
   ⟨478,true,(93089/1000000)⟩,
   ⟨489,true,(279089/1000000)⟩,
   ⟨567,true,(100073/1000000)⟩,
   ⟨569,true,(78841/500000)⟩,
   ⟨37,false,(73153/100000)⟩,
   ⟨67,false,(260543/500000)⟩,
   ⟨79,false,(59207/100000)⟩,
   ⟨123,false,(721/1000)⟩,
   ⟨137,false,(357031/1000000)⟩,
   ⟨146,false,(52139/100000)⟩,
   ⟨247,false,(528313/1000000)⟩,
   ⟨469,false,(105909/200000)⟩]

theorem seedsRootppmpmpmpmm_checked :
    (seedsRootppmpmpmpmm.all (fun (b,v) => b.check inputRootppmpmpmpmm tableRootppmpmpmpmm ancestorsRootppmpmpmpmm v)) = true := by decide +kernel

private theorem ancestorRootppmpmpmpmmValue0 :
    recordAt recordsGlobalFinal 144 = (⟨23,true,(78889/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpmpmpmmValue1 :
    recordAt recordsRootppmpmpmpm 9 = (⟨26,true,(145469/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpmpmpmmValue2 :
    recordAt recordsRootppmpmpmpm 13 = (⟨35,true,(1743/15625)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpmpmpmmValue3 :
    recordAt recordsRootppmpmpmpm 14 = (⟨36,true,(1743/15625)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpmpmpmmValue4 :
    recordAt recordsGlobalFinal 124 = (⟨38,true,(156869/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpmpmpmmValue5 :
    recordAt recordsRootppmpmpmpm 436 = (⟨135,true,(80871/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpmpmpmmValue6 :
    recordAt recordsGlobalFinal 126 = (⟨138,true,(37697/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpmpmpmmValue7 :
    recordAt recordsRootppmpmpmpm 450 = (⟨139,true,(123963/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpmpmpmmValue8 :
    recordAt recordsRootppmpmpmpm 437 = (⟨145,true,(328101/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpmpmpmmValue9 :
    recordAt recordsRootppmpmpmpm 431 = (⟨156,true,(34371/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpmpmpmmValue10 :
    recordAt recordsRootppmpmpmpm 433 = (⟨157,true,(142101/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpmpmpmmValue11 :
    recordAt recordsRootppmpmpmpm 380 = (⟨235,true,(37819/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpmpmpmmValue12 :
    recordAt recordsRootppmpmpmpm 379 = (⟨248,true,(38523/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpmpmpmmValue13 :
    recordAt recordsRootppmpmpmpm 393 = (⟨257,true,(119777/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpmpmpmmValue14 :
    recordAt recordsGlobalFinal 132 = (⟨259,true,(123477/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpmpmpmmValue15 :
    recordAt recordsRootppmpmpmpm 349 = (⟨268,true,(132659/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpmpmpmmValue16 :
    recordAt recordsRootppmpmpmpm 359 = (⟨278,true,(318659/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpmpmpmmValue17 :
    recordAt recordsRootppmpmpmpm 424 = (⟨279,true,(24479/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpmpmpmmValue18 :
    recordAt recordsRootppmpmpmpm 314 = (⟨345,true,(310013/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpmpmpmmValue19 :
    recordAt recordsRootppmpmpmpm 315 = (⟨357,true,(286073/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpmpmpmmValue20 :
    recordAt recordsRootppmpmpmpm 412 = (⟨358,true,(114077/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpmpmpmmValue21 :
    recordAt recordsRootppmpmpmpm 449 = (⟨359,true,(394867/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpmpmpmmValue22 :
    recordAt recordsRootppmpmpmpm 414 = (⟨378,true,(4197/40000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpmpmpmmValue23 :
    recordAt recordsGlobalFinal 138 = (⟨389,true,(119711/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpmpmpmmValue24 :
    recordAt recordsRootppmpmpmpm 443 = (⟨459,true,(296313/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpmpmpmmValue25 :
    recordAt recordsRootppmpmpmpm 430 = (⟨478,true,(93089/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpmpmpmmValue26 :
    recordAt recordsRootppmpmpmpm 439 = (⟨489,true,(279089/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpmpmpmmValue27 :
    recordAt recordsRootppmpmpmpm 286 = (⟨567,true,(100073/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpmpmpmmValue28 :
    recordAt recordsRootppmpmpmpm 447 = (⟨569,true,(78841/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpmpmpmmValue29 :
    recordAt recordsRootppmpmpmpm 77 = (⟨37,false,(73153/100000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpmpmpmmValue30 :
    recordAt recordsRootppmpmpmpm 342 = (⟨67,false,(260543/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpmpmpmmValue31 :
    recordAt recordsRootppmpmpmpm 385 = (⟨79,false,(59207/100000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpmpmpmmValue32 :
    recordAt recordsRootppmpmpmpm 82 = (⟨123,false,(721/1000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpmpmpmmValue33 :
    recordAt recordsRootppmpmpmpm 413 = (⟨137,false,(357031/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpmpmpmmValue34 :
    recordAt recordsRootppmpmpmpm 417 = (⟨146,false,(52139/100000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpmpmpmmValue35 :
    recordAt recordsRootppmpmpmpm 392 = (⟨247,false,(528313/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpmpmpmmValue36 :
    recordAt recordsRootppmpmpmpm 418 = (⟨469,false,(105909/200000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootppmpmpmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmpmpmm) : RecordsHold A ancestorsRootppmpmpmpmm := by
  intro i hi
  have h : i < 37 := hi
  interval_cases i
  · change (⟨23,true,(78889/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpmpmpmmValue0 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpmpmpmm) (by decide +kernel) hp)) 144)
  · change (⟨26,true,(145469/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpmpmpmmValue1 ▸ (S.area_record (recordsRootppmpmpmpm_sound S (scope_sound (earlier := pathRootppmpmpmpm) (later := pathRootppmpmpmpmm) (by decide +kernel) hp)) 9)
  · change (⟨35,true,(1743/15625)⟩ : Endpoint).Holds A
    exact ancestorRootppmpmpmpmmValue2 ▸ (S.area_record (recordsRootppmpmpmpm_sound S (scope_sound (earlier := pathRootppmpmpmpm) (later := pathRootppmpmpmpmm) (by decide +kernel) hp)) 13)
  · change (⟨36,true,(1743/15625)⟩ : Endpoint).Holds A
    exact ancestorRootppmpmpmpmmValue3 ▸ (S.area_record (recordsRootppmpmpmpm_sound S (scope_sound (earlier := pathRootppmpmpmpm) (later := pathRootppmpmpmpmm) (by decide +kernel) hp)) 14)
  · change (⟨38,true,(156869/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpmpmpmmValue4 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpmpmpmm) (by decide +kernel) hp)) 124)
  · change (⟨135,true,(80871/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpmpmpmmValue5 ▸ (S.area_record (recordsRootppmpmpmpm_sound S (scope_sound (earlier := pathRootppmpmpmpm) (later := pathRootppmpmpmpmm) (by decide +kernel) hp)) 436)
  · change (⟨138,true,(37697/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpmpmpmmValue6 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpmpmpmm) (by decide +kernel) hp)) 126)
  · change (⟨139,true,(123963/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpmpmpmmValue7 ▸ (S.area_record (recordsRootppmpmpmpm_sound S (scope_sound (earlier := pathRootppmpmpmpm) (later := pathRootppmpmpmpmm) (by decide +kernel) hp)) 450)
  · change (⟨145,true,(328101/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpmpmpmmValue8 ▸ (S.area_record (recordsRootppmpmpmpm_sound S (scope_sound (earlier := pathRootppmpmpmpm) (later := pathRootppmpmpmpmm) (by decide +kernel) hp)) 437)
  · change (⟨156,true,(34371/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpmpmpmmValue9 ▸ (S.area_record (recordsRootppmpmpmpm_sound S (scope_sound (earlier := pathRootppmpmpmpm) (later := pathRootppmpmpmpmm) (by decide +kernel) hp)) 431)
  · change (⟨157,true,(142101/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpmpmpmmValue10 ▸ (S.area_record (recordsRootppmpmpmpm_sound S (scope_sound (earlier := pathRootppmpmpmpm) (later := pathRootppmpmpmpmm) (by decide +kernel) hp)) 433)
  · change (⟨235,true,(37819/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpmpmpmmValue11 ▸ (S.area_record (recordsRootppmpmpmpm_sound S (scope_sound (earlier := pathRootppmpmpmpm) (later := pathRootppmpmpmpmm) (by decide +kernel) hp)) 380)
  · change (⟨248,true,(38523/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpmpmpmmValue12 ▸ (S.area_record (recordsRootppmpmpmpm_sound S (scope_sound (earlier := pathRootppmpmpmpm) (later := pathRootppmpmpmpmm) (by decide +kernel) hp)) 379)
  · change (⟨257,true,(119777/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpmpmpmmValue13 ▸ (S.area_record (recordsRootppmpmpmpm_sound S (scope_sound (earlier := pathRootppmpmpmpm) (later := pathRootppmpmpmpmm) (by decide +kernel) hp)) 393)
  · change (⟨259,true,(123477/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpmpmpmmValue14 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpmpmpmm) (by decide +kernel) hp)) 132)
  · change (⟨268,true,(132659/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpmpmpmmValue15 ▸ (S.area_record (recordsRootppmpmpmpm_sound S (scope_sound (earlier := pathRootppmpmpmpm) (later := pathRootppmpmpmpmm) (by decide +kernel) hp)) 349)
  · change (⟨278,true,(318659/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpmpmpmmValue16 ▸ (S.area_record (recordsRootppmpmpmpm_sound S (scope_sound (earlier := pathRootppmpmpmpm) (later := pathRootppmpmpmpmm) (by decide +kernel) hp)) 359)
  · change (⟨279,true,(24479/200000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpmpmpmmValue17 ▸ (S.area_record (recordsRootppmpmpmpm_sound S (scope_sound (earlier := pathRootppmpmpmpm) (later := pathRootppmpmpmpmm) (by decide +kernel) hp)) 424)
  · change (⟨345,true,(310013/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpmpmpmmValue18 ▸ (S.area_record (recordsRootppmpmpmpm_sound S (scope_sound (earlier := pathRootppmpmpmpm) (later := pathRootppmpmpmpmm) (by decide +kernel) hp)) 314)
  · change (⟨357,true,(286073/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpmpmpmmValue19 ▸ (S.area_record (recordsRootppmpmpmpm_sound S (scope_sound (earlier := pathRootppmpmpmpm) (later := pathRootppmpmpmpmm) (by decide +kernel) hp)) 315)
  · change (⟨358,true,(114077/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpmpmpmmValue20 ▸ (S.area_record (recordsRootppmpmpmpm_sound S (scope_sound (earlier := pathRootppmpmpmpm) (later := pathRootppmpmpmpmm) (by decide +kernel) hp)) 412)
  · change (⟨359,true,(394867/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpmpmpmmValue21 ▸ (S.area_record (recordsRootppmpmpmpm_sound S (scope_sound (earlier := pathRootppmpmpmpm) (later := pathRootppmpmpmpmm) (by decide +kernel) hp)) 449)
  · change (⟨378,true,(4197/40000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpmpmpmmValue22 ▸ (S.area_record (recordsRootppmpmpmpm_sound S (scope_sound (earlier := pathRootppmpmpmpm) (later := pathRootppmpmpmpmm) (by decide +kernel) hp)) 414)
  · change (⟨389,true,(119711/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpmpmpmmValue23 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpmpmpmm) (by decide +kernel) hp)) 138)
  · change (⟨459,true,(296313/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpmpmpmmValue24 ▸ (S.area_record (recordsRootppmpmpmpm_sound S (scope_sound (earlier := pathRootppmpmpmpm) (later := pathRootppmpmpmpmm) (by decide +kernel) hp)) 443)
  · change (⟨478,true,(93089/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpmpmpmmValue25 ▸ (S.area_record (recordsRootppmpmpmpm_sound S (scope_sound (earlier := pathRootppmpmpmpm) (later := pathRootppmpmpmpmm) (by decide +kernel) hp)) 430)
  · change (⟨489,true,(279089/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpmpmpmmValue26 ▸ (S.area_record (recordsRootppmpmpmpm_sound S (scope_sound (earlier := pathRootppmpmpmpm) (later := pathRootppmpmpmpmm) (by decide +kernel) hp)) 439)
  · change (⟨567,true,(100073/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpmpmpmmValue27 ▸ (S.area_record (recordsRootppmpmpmpm_sound S (scope_sound (earlier := pathRootppmpmpmpm) (later := pathRootppmpmpmpmm) (by decide +kernel) hp)) 286)
  · change (⟨569,true,(78841/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpmpmpmmValue28 ▸ (S.area_record (recordsRootppmpmpmpm_sound S (scope_sound (earlier := pathRootppmpmpmpm) (later := pathRootppmpmpmpmm) (by decide +kernel) hp)) 447)
  · change (⟨37,false,(73153/100000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpmpmpmmValue29 ▸ (S.area_record (recordsRootppmpmpmpm_sound S (scope_sound (earlier := pathRootppmpmpmpm) (later := pathRootppmpmpmpmm) (by decide +kernel) hp)) 77)
  · change (⟨67,false,(260543/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpmpmpmmValue30 ▸ (S.area_record (recordsRootppmpmpmpm_sound S (scope_sound (earlier := pathRootppmpmpmpm) (later := pathRootppmpmpmpmm) (by decide +kernel) hp)) 342)
  · change (⟨79,false,(59207/100000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpmpmpmmValue31 ▸ (S.area_record (recordsRootppmpmpmpm_sound S (scope_sound (earlier := pathRootppmpmpmpm) (later := pathRootppmpmpmpmm) (by decide +kernel) hp)) 385)
  · change (⟨123,false,(721/1000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpmpmpmmValue32 ▸ (S.area_record (recordsRootppmpmpmpm_sound S (scope_sound (earlier := pathRootppmpmpmpm) (later := pathRootppmpmpmpmm) (by decide +kernel) hp)) 82)
  · change (⟨137,false,(357031/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpmpmpmmValue33 ▸ (S.area_record (recordsRootppmpmpmpm_sound S (scope_sound (earlier := pathRootppmpmpmpm) (later := pathRootppmpmpmpmm) (by decide +kernel) hp)) 413)
  · change (⟨146,false,(52139/100000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpmpmpmmValue34 ▸ (S.area_record (recordsRootppmpmpmpm_sound S (scope_sound (earlier := pathRootppmpmpmpm) (later := pathRootppmpmpmpmm) (by decide +kernel) hp)) 417)
  · change (⟨247,false,(528313/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpmpmpmmValue35 ▸ (S.area_record (recordsRootppmpmpmpm_sound S (scope_sound (earlier := pathRootppmpmpmpm) (later := pathRootppmpmpmpmm) (by decide +kernel) hp)) 392)
  · change (⟨469,false,(105909/200000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpmpmpmmValue36 ▸ (S.area_record (recordsRootppmpmpmpm_sound S (scope_sound (earlier := pathRootppmpmpmpm) (later := pathRootppmpmpmpmm) (by decide +kernel) hp)) 418)

def stepsRootppmpmpmpmm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [40,5,17],⟨27,true,(305777/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 5)) [76,9,14],⟨345,false,(638849/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 5)) [77,9,17],⟨357,false,(263489/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 5)) [77,50,17],⟨35,false,(352457/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [17,16,64],⟨67,true,(286073/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,9) 5)) [18,16,65],⟨69,true,(171841/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,5,6,7⟩)) [11,16,10,17,81],⟨35,true,(143769/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,7⟩)) [97,71,28,101,11],⟨135,false,(645999/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,5,6,7⟩)) [49,11,53,101,97],⟨36,true,(147847/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,6,9⟩)) [60,1,33,15,88],⟨49,true,(206097/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,3,8⟩)) [39,8,48,4,79],⟨234,true,(38271/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,1,3,4⟩)) [26,14,31,101,96],⟨15,true,(3779/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,3,4,6⟩)) [46,16,49,14,98],⟨456,true,(106339/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,3,4,9⟩)) [52,14,58,101,96],⟨59,true,(24833/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,3,6,8⟩)) [55,99,11,66,82],⟨367,true,(56843/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,7,8⟩)) [36,20,2,69,83],⟨189,true,(61809/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 4 5)) [22,101,31,3,23,8,71],⟨245,true,(40367/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 9)) [45,0,36,3,24,11,78],⟨127,true,(34181/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 7 8 9)) [69,0,110,11,36,12,78],⟨178,true,(171701/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 2 6 7 9)) [42,13,67,3,45,103,77],⟨269,true,(4157/31250)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 4 6 8 9)) [68,8,63,103,60,12,78],⟨468,true,(155719/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 6 7 8 9)) [69,103,68,11,67,12,78],⟨678,true,(48349/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 0 7 8 9)) [19,33,69,1,20,32,89],⟨79,true,(48367/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 0 6 7 8)) [99,51,116,101,19,49,97],⟨68,true,(210783/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 2 7 8)) [95,54,44,103,7,109,82],⟨236,true,(20709/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 1 2 3 5)) [21,57,37,32,23,47,102],⟨247,true,(95357/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 0 3 7 8)) [55,16,19,49,12,64,77],⟨568,true,(123027/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 3 9)) [0,67,30,99,2,109,78],⟨167,true,(115123/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 9 0 3 4 8)) [8,68,48,100,12,60,79],⟨369,true,(73493/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 0 3 4 6)) [8,68,15,56,103,63,84],⟨346,true,(70413/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 0 3 6 7)) [103,69,99,56,11,68,84],⟨367,true,(113849/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [27,103,71],⟨16,false,(158817/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,7))) [87,11,71],⟨17,false,(269573/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,5))) [76,101,14],⟨345,false,(75829/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [77,101,17],⟨357,false,(494761/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,7))) [125,77,103],⟨67,false,(234917/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,9))) [123,78,103],⟨69,false,(665681/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,5,6))) [107,14,16],⟨46,true,(292339/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,6,9))) [108,16,65],⟨69,true,(374847/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [59,32,122],⟨146,true,(301123/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [61,32,113],⟨148,true,(35779/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,8))) [42,43,116],⟨278,true,(322357/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,4,5,6))) [124,49,107],⟨345,true,(68033/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,7))) [49,125,64],⟨357,true,(153461/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,9))) [49,123,65],⟨359,true,(99417/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,6,8))) [107,115,121],⟨458,true,(77017/200000)⟩⟩,
   ⟨.support (.pentagon (2,8,3,4,7) true) [136,91],⟨248,true,(3897/25000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [105],⟨124,false,(211729/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,0,9,false⟩) [126,34,16,106,2,131],⟨59,false,(410549/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,3,8,true⟩) [126,34,16,106,12,29,54],⟨358,true,(57641/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,4,6,true⟩) [126,34,16,106,132,134],⟨456,true,(2147/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,7,9,false⟩) [126,34,16,106,117,36,67],⟨579,true,(114743/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,6,7,false⟩) [75,41,108,5,99,42,67],⟨567,true,(120823/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,0,9,true⟩) [77,138,17,101,13,117],⟨59,true,(126251/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,1,3,false⟩) [77,138,17,101,71,28],⟨135,false,(8973/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,1,9,true⟩) [77,138,17,101,2,30,36],⟨159,true,(12117/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,2,8,false⟩) [77,125,99,103,7,38,136],⟨268,true,(69677/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,9),6,0,4,false⟩) [78,123,133,103,76,104],⟨46,false,(552793/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,4),5,0,2,false⟩) [152,145,16,14,4,6],⟨25,true,(19059/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,4),5,1,4,false⟩) [152,145,16,14,72,88],⟨145,false,(29291/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,4),5,4,9,true⟩) [152,145,16,14,80,93],⟨459,false,(293597/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,0,3,false⟩) [130,147,17,16,103,11],⟨35,true,(166637/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,0,8,false⟩) [130,147,17,16,118,19],⟨58,true,(89547/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,2,8,false⟩) [130,147,17,16,7,151,136],⟨258,true,(73787/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),5,4,6,true⟩) [131,65,148,16,132,60],⟨456,true,(4329/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,7),6,3,4,false⟩) [82,116,118,99,8,47,48],⟨346,true,(162871/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,7),6,3,7,false⟩) [82,116,118,99,11,55],⟨367,true,(29193/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,8,true⟩) [142,120,32,112,73,7,79],⟨78,false,(1661/2000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,0,3,true⟩) [86,47,32,28,71,76],⟨37,false,(365433/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,2,3,true⟩) [86,47,32,28,85,90],⟨237,false,(583081/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,1,4,false⟩) [149,49,34,27,86,154],⟨146,false,(122503/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,0,9,false⟩) [154,57,35,32,2,80,143],⟨79,false,(562757/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,4,false⟩) [154,57,35,32,25,137],⟨347,true,(98293/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,8,true⟩) [154,57,35,32,29,48,144],⟨378,true,(105711/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,4,8,true⟩) [154,57,35,32,135,140],⟨478,true,(29483/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,1,3,true⟩) [165,59,122,32,86,27],⟨137,false,(85843/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [164,161,42,119,23,26,35],⟨156,true,(138481/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,5,9,true⟩) [164,161,42,119,41,139,146],⟨569,true,(161617/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),6,0,2,false⟩) [128,159,49,160,3,4,153],⟨26,true,(156369/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),6,4,9,true⟩) [128,159,49,160,92,155],⟨469,false,(240299/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,0,3,false⟩) [129,147,161,49,156,11],⟨36,true,(8489/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,0,8,false⟩) [129,147,161,49,12,157,19],⟨68,true,(131539/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,2,8,false⟩) [129,147,161,49,38,158,136],⟨268,true,(2328/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [174,67,62,59,31,171,150],⟨157,true,(149707/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,2,5,true⟩) [94,69,62,169,111,158,41],⟨257,true,(27449/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [179,153,17],⟨27,true,(16277/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 5)) [76,156,14],⟨345,false,(145941/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 6)) [76,160,175],⟨46,false,(2043/4000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 5)) [163,156,17],⟨357,false,(471229/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 6)) [163,161,99],⟨36,false,(328021/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 6)) [163,161,175],⟨67,false,(222157/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,6) 5)) [159,14,16],⟨46,true,(11769/40000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [17,16,147],⟨67,true,(306823/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,9) 5)) [148,16,172],⟨69,true,(95217/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,8) 6)) [162,187,116],⟨68,false,(426979/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 6)) [176,188,68],⟨89,true,(368473/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,4) 7)) [167,28,32],⟨134,true,(284293/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [49,27,171],⟨135,true,(324481/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [57,32,178],⟨145,true,(335707/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [169,32,113],⟨148,true,(382633/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,8) 6)) [42,177,116],⟨278,true,(33869/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [177,114,68],⟨289,true,(46877/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,5) 6)) [160,49,159],⟨345,true,(5689/15625)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [49,123,172],⟨359,true,(401603/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,8) 6)) [159,115,121],⟨458,true,(386971/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [62,57,146],⟨459,true,(300743/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,8,9) 7)) [169,62,69],⟨489,true,(75983/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (5,7,8) 6)) [147,121,116],⟨578,true,(85137/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (5,8,9) 6)) [121,172,68],⟨589,true,(94411/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,4,5,6⟩)) [4,16,173,14,182],⟨25,true,(26281/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,5,6,7⟩)) [11,16,175,17,185],⟨35,true,(180799/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,7,9⟩)) [28,2,36,0,127],⟨139,true,(135753/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,7⟩)) [183,71,28,205,11],⟨135,false,(285329/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,5,6,7⟩)) [49,11,161,205,183],⟨36,true,(181767/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,3,5,7⟩)) [197,32,57,191,154],⟨347,true,(25733/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,5,7,8⟩)) [57,194,199,32,154],⟨478,true,(1909/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,1,3,4⟩)) [192,14,193,205,181],⟨15,true,(77833/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,3,4,9⟩)) [198,14,200,205,181],⟨59,true,(157123/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,3,4,5⟩)) [160,16,49,186,184],⟨456,true,(25919/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,2,3,8⟩)) [195,11,168,180,162],⟨237,true,(324459/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,3,6,8⟩)) [168,187,11,116,162],⟨367,true,(119859/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,3,4,9⟩)) [48,190,201,12,79],⟨389,true,(121777/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,7,8⟩)) [36,190,2,69,166],⟨189,true,(27431/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 4 5)) [22,205,193,3,23,8,71],⟨245,true,(220997/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 7 8 9)) [69,0,217,11,36,12,78],⟨178,true,(90741/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 4 6 8 9)) [68,8,201,208,60,12,78],⟨468,true,(42569/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 6 7 8 9)) [69,208,68,11,67,12,78],⟨678,true,(99983/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 6 2 3 4 8)) [48,173,141,208,38,186,189],⟨234,true,(82251/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 7 8 9)) [195,33,69,22,196,32,89],⟨279,true,(4083/31250)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 5 7 8 9)) [202,33,69,193,203,32,89],⟨579,true,(24271/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 3 7 8)) [11,158,168,204,12,179,162],⟨235,true,(162623/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 1 3 9)) [0,223,206,180,2,214,78],⟨127,true,(171827/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 2 7 8)) [180,54,195,208,7,215,162],⟨236,true,(124003/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 1 2 3 5)) [21,57,225,32,23,209,207],⟨247,true,(55707/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 0 3 7 8)) [168,16,19,49,12,147,163],⟨568,true,(127693/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 9 0 3 4 8)) [8,68,48,188,12,60,79],⟨369,true,(15061/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 0 3 6 7)) [208,69,187,216,11,68,84],⟨367,true,(24039/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [27,208,71],⟨16,false,(150337/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,7))) [170,11,71],⟨17,false,(525487/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,5))) [76,205,14],⟨345,false,(284801/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [160,76,208],⟨46,false,(498763/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [163,205,17],⟨357,false,(457067/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,7))) [231,163,208],⟨67,false,(53613/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,9))) [230,78,208],⟨69,false,(628137/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,5,6))) [213,14,16],⟨46,true,(63119/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,6,9))) [212,16,172],⟨69,true,(20587/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,7))) [209,28,32],⟨134,true,(72233/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [210,32,219],⟨148,true,(198329/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [227,42,231],⟨237,true,(168599/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,8))) [42,177,221],⟨278,true,(13679/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,4,5,6))) [160,49,213],⟨345,true,(192733/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,7))) [49,231,147],⟨357,true,(167009/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,9))) [49,230,172],⟨359,true,(405227/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,6,8))) [213,220,229],⟨458,true,(106891/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,7,9))) [62,57,224],⟨459,true,(61471/200000)⟩⟩,
   ⟨.support (.pentagon (6,7,9,1,0) true) [187,232],⟨167,true,(126463/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [241],⟨123,false,(177767/250000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [222],⟨124,false,(417749/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [70,23,204,211,187,250,42],⟨567,true,(4967/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,0,9,false⟩) [232,171,16,211,2,238],⟨59,false,(185981/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,3,8,true⟩) [232,171,16,211,12,29,54],⟨358,true,(23329/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),5,2,4,true⟩) [76,245,14,205,74,222],⟨245,false,(560539/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,0,3,true⟩) [163,246,17,205,163],⟨35,false,(37981/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,1,3,false⟩) [163,246,17,205,71,28],⟨135,false,(524897/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,1,9,true⟩) [163,246,17,205,2,206,36],⟨159,true,(2461/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,2,8,false⟩) [163,231,187,208,7,38,244],⟨268,true,(3873/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,4),5,0,2,false⟩) [235,213,16,14,4,173],⟨25,true,(2153/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,4),5,4,9,true⟩) [235,213,16,14,80,174],⟨459,false,(140089/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,0,3,false⟩) [237,253,17,16,208,11],⟨35,true,(94947/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,0,8,false⟩) [237,253,17,16,176,19],⟨58,true,(51881/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,2,3,false⟩) [237,253,17,16,3,227,243],⟨235,true,(22501/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,2,8,false⟩) [237,253,17,16,7,260,244],⟨258,true,(160411/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),5,1,4,false⟩) [238,172,212,16,72,165,33],⟨145,false,(56057/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,7),6,3,4,false⟩) [162,221,176,187,8,209,48],⟨346,true,(168499/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,7),6,3,7,false⟩) [162,221,176,187,11,168],⟨367,true,(30651/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,8,true⟩) [252,228,32,226,73,7,79],⟨78,false,(413653/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,2,3,true⟩) [86,209,32,28,251,90],⟨237,false,(576323/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,1,4,false⟩) [258,49,171,27,86,267],⟨146,false,(475023/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,0,9,false⟩) [267,57,178,32,2,80,254],⟨79,false,(54789/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,4,false⟩) [267,57,178,32,241,245],⟨347,true,(27971/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,8,true⟩) [267,57,178,32,29,48,255],⟨378,true,(106509/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,4,8,true⟩) [267,57,178,32,242,248],⟨478,true,(6837/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [271,269,42,227,23,192,178],⟨156,true,(71277/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,5,9,true⟩) [271,269,42,227,41,247,224],⟨569,true,(83807/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),6,0,2,false⟩) [234,213,49,268,3,4,261],⟨26,true,(17021/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),6,4,9,true⟩) [234,213,49,268,92,262],⟨469,false,(56729/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,0,3,false⟩) [236,253,269,49,263,11],⟨36,true,(96073/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,0,8,false⟩) [236,253,269,49,12,264,19],⟨68,true,(279747/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,2,8,false⟩) [236,253,269,49,38,266,244],⟨268,true,(161741/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [280,67,62,59,193,277,259],⟨157,true,(156101/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,2,5,true⟩) [94,69,62,276,218,266,41],⟨257,true,(28309/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [285,261,17],⟨27,true,(68439/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 5)) [76,263,14],⟨345,false,(560507/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 5)) [163,263,17],⟨357,false,(111993/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 6)) [163,269,187],⟨36,false,(301439/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 6)) [163,269,281],⟨67,false,(104029/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,9) 6)) [230,281,240],⟨39,true,(11789/15625)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [17,16,253],⟨67,true,(12407/40000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,9) 5)) [212,16,278],⟨69,true,(417737/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 6)) [282,293,68],⟨89,true,(197621/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,4) 7)) [274,28,32],⟨134,true,(74471/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [49,27,277],⟨135,true,(164277/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [57,32,284],⟨145,true,(342101/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [276,32,219],⟨148,true,(205611/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,8) 6)) [42,283,221],⟨278,true,(88681/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,5) 6)) [268,49,213],⟨345,true,(195547/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [49,230,278],⟨359,true,(51403/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,8,9) 7)) [276,62,69],⟨489,true,(16137/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,5,6,7⟩)) [286,16,279,17,290],⟨25,true,(2863/25000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,5,6,7⟩)) [11,16,281,17,290],⟨35,true,(198049/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,5,6,7,8⟩)) [19,16,17,282,290],⟨58,true,(217627/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,7,9⟩)) [28,2,36,0,233],⟨139,true,(69641/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,5,9⟩)) [21,259,23,306,258],⟨129,true,(6443/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,5,6,7⟩)) [49,11,269,304,288],⟨36,true,(198279/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,3,5,7⟩)) [300,32,57,295,267],⟨347,true,(114303/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,5,7,8⟩)) [57,298,248,32,267],⟨478,true,(34789/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,1,3,4⟩)) [296,14,297,304,287],⟨15,true,(175391/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,1,3,6⟩)) [49,311,296,16,257],⟨156,true,(38561/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,3,4,9⟩)) [301,14,249,304,287],⟨59,true,(176831/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,3,6,9⟩)) [301,16,49,313,257],⟨569,true,(44997/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,3,4,5⟩)) [268,16,49,239,289],⟨456,true,(18669/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,3,5,7⟩)) [49,292,269,16,289],⟨567,true,(133521/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,3,6,8⟩)) [275,292,11,221,270],⟨367,true,(24761/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,3,4,9⟩)) [48,294,302,12,79],⟨389,true,(65043/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,7,8⟩)) [36,294,2,69,273],⟨189,true,(37491/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 4 5)) [22,304,297,3,23,8,71],⟨245,true,(230437/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 9)) [223,0,36,3,307,11,78],⟨127,true,(184163/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 7 8 9)) [69,0,319,11,36,12,78],⟨178,true,(190737/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 2 6 7 9)) [42,291,67,3,223,308,163],⟨269,true,(151529/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 4 6 8 9)) [68,8,302,308,60,12,78],⟨468,true,(22423/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 6 7 8 9)) [69,308,68,11,67,12,78],⟨678,true,(101581/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 5 6 7 9)) [316,33,67,297,314,32,272],⟨579,true,(25671/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 2 7 8)) [286,54,299,308,7,317,270],⟨236,true,(687/5000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 1 2 3 5)) [21,57,265,32,23,309,258],⟨247,true,(63111/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 0 3 7 8)) [275,16,19,49,12,316,163],⟨568,true,(3263/25000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 9 0 3 4 8)) [8,68,48,293,12,60,79],⟨369,true,(154203/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 0 3 4 6)) [8,68,239,318,308,302,84],⟨346,true,(34313/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 0 3 6 7)) [308,69,292,318,11,68,84],⟨367,true,(3899/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [27,308,71],⟨16,false,(146209/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,6))) [272,239,333],⟨14,false,(93033/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,6))) [312,311,16],⟨16,true,(84527/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,8))) [73,311,305],⟨158,false,(483097/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,5))) [320,303,14],⟨24,true,(437957/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,5))) [76,304,14],⟨345,false,(17261/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [331,76,308],⟨46,false,(473557/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [163,304,17],⟨357,false,(439817/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,9))) [78,304,313],⟨359,false,(292817/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,7))) [332,163,308],⟨67,false,(407819/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,9))) [330,78,308],⟨69,false,(19001/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,5,6))) [315,14,16],⟨46,true,(41919/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,6,9))) [280,344,343],⟨49,false,(45407/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,6,7))) [17,16,316],⟨67,true,(319521/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,6,9))) [313,16,314],⟨69,true,(449819/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,6,9))) [16,343,314],⟨59,false,(83761/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,6,7,8))) [346,282,325],⟨78,true,(700849/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,6,7,8))) [270,346,325],⟨68,false,(101551/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,7))) [309,28,32],⟨134,true,(300303/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [310,32,322],⟨148,true,(422893/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [327,42,332],⟨237,true,(11099/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,8))) [42,283,325],⟨278,true,(178161/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,4,5,6))) [331,49,315],⟨345,true,(413917/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,7))) [49,332,316],⟨357,true,(351289/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,9))) [49,330,314],⟨359,true,(427191/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,6,8))) [315,324,329],⟨458,true,(57407/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,7,9))) [62,57,326],⟨459,true,(62871/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (5,6,7,8))) [316,329,325],⟨578,true,(182811/500000)⟩⟩,
   ⟨.support (.pentagon (6,7,9,1,0) true) [346,333],⟨167,true,(68427/500000)⟩⟩,
   ⟨.support (.pentagon (0,1,9,7,6) false) [335,342],⟨17,true,(254151/1000000)⟩⟩,
   ⟨.support (.pentagon (8,7,9,1,5) true) [360,336],⟨178,true,(96481/500000)⟩⟩,
   ⟨.support (.pentagon (4,3,8,2,5) false) [355,256],⟨234,true,(46779/250000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [364],⟨124,false,(203221/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,3,8,true⟩) [333,312,16,311,12,29,54],⟨358,true,(59517/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),5,0,2,false⟩) [76,355,14,304,3,337],⟨25,true,(120239/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,0,3,true⟩) [163,356,17,304,163],⟨35,false,(286577/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,2,8,false⟩) [163,332,346,308,7,38,354],⟨268,true,(164437/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,4),5,4,9,true⟩) [339,315,16,14,345,280],⟨459,false,(106057/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,0,3,false⟩) [342,316,17,16,308,11],⟨35,true,(203477/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,0,8,false⟩) [342,316,17,16,282,349],⟨58,true,(223617/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,2,3,false⟩) [342,316,17,16,3,327,353],⟨235,true,(48433/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,2,8,false⟩) [342,316,17,16,7,369,354],⟨258,true,(169339/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,6,8,false⟩) [342,316,17,16,350,325],⟨568,false,(12361/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),5,1,4,false⟩) [343,314,313,16,334,272,33],⟨145,false,(537901/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,7),5,1,9,true⟩) [270,360,372,17,2,36,319],⟨159,true,(99403/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,7),6,3,4,false⟩) [270,325,282,346,8,309,48],⟨346,true,(173997/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,7),6,3,7,false⟩) [270,325,282,346,11,275],⟨367,true,(31587/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,8,true⟩) [365,328,32,321,73,7,79],⟨78,false,(205587/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,0,9,false⟩) [376,57,284,32,2,345,348],⟨79,false,(517141/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,4,false⟩) [376,57,284,32,351,355],⟨347,true,(30871/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,8,true⟩) [376,57,284,32,29,48,366],⟨378,true,(26873/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,4,8,true⟩) [376,57,284,32,352,358],⟨478,true,(76259/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),6,4,9,true⟩) [338,315,49,378,92,370],⟨469,false,(86253/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,0,3,false⟩) [340,316,379,49,371,11],⟨36,true,(205201/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,0,8,false⟩) [340,316,379,49,12,372,349],⟨68,true,(291069/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,2,8,false⟩) [340,316,379,49,38,374,354],⟨268,true,(17061/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,1,4,false⟩) [341,314,330,49,86,376,33],⟨146,false,(463141/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [385,67,62,59,297,312,377],⟨157,true,(32713/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,2,5,true⟩) [94,69,62,384,320,374,41],⟨257,true,(144013/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,2) 5)) [23,367,311],⟨12,true,(38863/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 5)) [71,371,311],⟨135,false,(497247/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 6)) [27,386,335],⟨13,true,(180209/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [391,367,17],⟨27,true,(89313/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 5)) [76,371,14],⟨345,false,(136731/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 6)) [378,386,344],⟨34,true,(14291/20000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 5)) [163,371,17],⟨357,false,(434389/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 6)) [163,379,346],⟨36,false,(284997/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 6)) [163,379,386],⟨67,false,(399317/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,8) 6)) [324,344,387],⟨48,true,(161161/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,8) 6)) [346,387,325],⟨78,true,(712171/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,8) 6)) [380,346,325],⟨68,false,(200623/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 6)) [387,347,68],⟨89,true,(26059/31250)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,4) 7)) [382,28,32],⟨134,true,(77371/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [57,32,390],⟨145,true,(69913/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [327,42,379],⟨237,true,(89187/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,8) 6)) [42,388,325],⟨278,true,(365191/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [388,323,68],⟨289,true,(415139/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,5) 6)) [378,49,315],⟨345,true,(416349/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,7) 6)) [49,379,316],⟨357,true,(352869/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,8,9) 7)) [384,62,69],⟨489,true,(169259/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,5,6,7⟩)) [11,16,386,17,400],⟨35,true,(209421/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,6,7,8⟩)) [163,403,386,402,346],⟨38,false,(115109/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,5,6,7⟩)) [49,11,379,413,398],⟨36,true,(104747/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,3,5,7⟩)) [410,32,57,405,376],⟨347,true,(31373/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,3,4,7⟩)) [411,14,57,413,396],⟨57,true,(23903/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,3,4,9⟩)) [357,14,359,413,396],⟨59,true,(193009/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,3,6,7⟩)) [411,16,49,417,368],⟨567,true,(145541/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,3,6,9⟩)) [357,16,49,418,368],⟨569,true,(201267/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,3,4,5⟩)) [378,16,49,344,399],⟨456,true,(16621/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,2,8⟩)) [408,362,363,395,380],⟨127,true,(49173/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,3,6,8⟩)) [383,346,11,325,380],⟨367,true,(31873/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,2,3,4⟩)) [38,401,48,7,414],⟨248,true,(90771/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,3,4,9⟩)) [48,404,412,12,79],⟨389,true,(13691/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,7,8⟩)) [36,404,2,69,381],⟨189,true,(83343/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [42,394,361,3,422,415,163],⟨126,true,(88823/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 6 7 8 9)) [69,415,68,11,67,12,78],⟨678,true,(102667/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 5 6 7 9)) [419,33,67,406,420,32,389],⟨579,true,(139833/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 2 7 8)) [395,54,408,415,7,423,380],⟨236,true,(36963/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 1 2 3 5)) [21,57,373,32,23,416,393],⟨247,true,(137901/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 0 2 3 7)) [3,419,407,16,395,49,163],⟨256,true,(3821/31250)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 2 3 4 8)) [48,432,424,49,38,421,375],⟨234,true,(110509/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 9 0 3 4 8)) [397,68,48,347,12,60,79],⟨369,true,(39833/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 0 1 2 7)) [392,69,395,426,362,409,84],⟨127,true,(25443/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 0 3 4 6)) [397,68,344,425,415,412,84],⟨346,true,(185419/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 0 3 6 7)) [415,69,346,425,11,68,84],⟨367,true,(129259/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [27,415,71],⟨16,false,(573621/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,5))) [76,413,14],⟨345,false,(27049/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [436,76,415],⟨46,false,(56061/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,7))) [437,163,415],⟨67,false,(392113/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,9))) [434,78,415],⟨69,false,(73961/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,5,6))) [421,14,16],⟨46,true,(35221/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,6,9))) [385,443,442],⟨49,false,(670743/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,6,7))) [417,16,419],⟨67,true,(334153/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,6,9))) [418,16,420],⟨69,true,(121819/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [430,427,27],⟨123,true,(209249/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,4,5,6))) [439,49,421],⟨346,false,(28177/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,7))) [49,437,419],⟨357,true,(1839/5000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,9))) [49,434,420],⟨359,true,(453599/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,7,9))) [62,57,429],⟨459,true,(325833/1000000)⟩⟩,
   ⟨.support (.pentagon (6,7,9,1,0) true) [445,438],⟨167,true,(29357/200000)⟩⟩,
   ⟨.support (.pentagon (4,3,8,6,9) false) [448,385],⟨349,false,(487129/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [447],⟨134,false,(290751/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [433],⟨124,false,(389491/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),6,4,9,true⟩) [76,436,443,415,444,453],⟨469,false,(213729/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,3,7,true⟩) [163,437,445,415,163],⟨367,false,(187219/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,4),5,4,9,true⟩) [440,421,16,14,444,456],⟨459,false,(60151/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,0,3,false⟩) [441,419,417,16,415,11],⟨35,true,(215683/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,3,7,true⟩) [441,419,417,16,163,457],⟨357,false,(424961/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,7),6,3,7,false⟩) [380,428,387,445,11,383],⟨367,true,(130321/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,8,true⟩) [455,431,32,435,73,7,79],⟨78,false,(815433/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,0,3,true⟩) [454,416,32,28,71,76],⟨37,false,(365383/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),6,4,9,true⟩) [439,421,49,436,453,458],⟨469,false,(200679/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,0,3,false⟩) [460,419,461,49,459,11],⟨36,true,(10901/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,4,5,true⟩) [460,419,461,49,439,57],⟨456,false,(118169/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 6)) [71,27,465],⟨16,false,(113019/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 5)) [76,459,14],⟨345,false,(267359/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 5)) [463,459,417],⟨357,false,(419471/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 5)) [463,449,417],⟨35,false,(133677/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 6)) [463,461,445],⟨36,false,(66573/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 6)) [463,461,465],⟨67,false,(15297/40000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [472,417,16],⟨567,false,(193813/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,8) 6)) [462,445,428],⟨68,false,(378613/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [59,32,452],⟨146,true,(66557/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,7) 6)) [49,461,419],⟨357,true,(184431/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,5,6,7⟩)) [11,16,465,417,472],⟨35,true,(111639/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,5,6,7⟩)) [49,11,461,477,469],⟨36,true,(223233/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,3,4,7⟩)) [476,14,57,477,468],⟨57,true,(102987/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,3,4,9⟩)) [450,14,451,477,468],⟨59,true,(214947/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,3,6,7⟩)) [476,16,49,479,473],⟨35,true,(226413/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,3,6,9⟩)) [450,16,49,480,470],⟨569,true,(58139/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,4,6,9⟩)) [451,16,14,482,466],⟨59,true,(13733/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,1,3,4⟩)) [27,443,475,478,467],⟨346,true,(94713/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,3,4,5⟩)) [484,16,49,443,471],⟨456,true,(189161/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,3,7,8⟩)) [54,445,478,428,474],⟨367,true,(35653/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,3,8,9⟩)) [54,446,478,68,474],⟨369,true,(43631/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,5))) [76,481,14],⟨345,false,(130997/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [463,481,479],⟨357,false,(200683/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,9))) [78,481,483],⟨359,false,(514373/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,4,5,6))) [488,49,485],⟨346,false,(241827/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,4,6,9))) [491,487,464],⟨349,false,(468661/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,7))) [489,49,486],⟨567,false,(82877/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,9))) [490,49,482],⟨369,false,(188817/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,6,7))) [57,485,493],⟨467,true,(116407/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,6,7,9))) [62,495,67],⟨469,true,(302407/1000000)⟩⟩,
   ⟨.support (.pentagon (9,6,8,3,4) true) [496,494],⟨349,true,(192129/500000)⟩⟩,
   ⟨.support (.pentagon (9,6,8,3,4) true) [494,492],⟨469,false,(348451/1000000)⟩⟩,
   ⟨.support (.pentagon (4,3,8,6,9) false) [497,491],⟨469,true,(37919/100000)⟩⟩]

def recordsRootppmpmpmpmm : Array Endpoint := recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 405

private theorem areaRootppmpmpmpmmSlice0 :
    runArea tableRootppmpmpmpmm (seedRecords seedsRootppmpmpmpmm) ((stepsRootppmpmpmpmm.drop 0).take 12) =
      some (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 12) := by decide +kernel

private theorem areaRootppmpmpmpmmSlice1 :
    runArea tableRootppmpmpmpmm (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 12) ((stepsRootppmpmpmpmm.drop 12).take 12) =
      some (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 24) := by decide +kernel

private theorem areaRootppmpmpmpmmSlice2 :
    runArea tableRootppmpmpmpmm (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 24) ((stepsRootppmpmpmpmm.drop 24).take 12) =
      some (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 36) := by decide +kernel

private theorem areaRootppmpmpmpmmSlice3 :
    runArea tableRootppmpmpmpmm (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 36) ((stepsRootppmpmpmpmm.drop 36).take 12) =
      some (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 48) := by decide +kernel

private theorem areaRootppmpmpmpmmSlice4 :
    runArea tableRootppmpmpmpmm (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 48) ((stepsRootppmpmpmpmm.drop 48).take 12) =
      some (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 60) := by decide +kernel

private theorem areaRootppmpmpmpmmSlice5 :
    runArea tableRootppmpmpmpmm (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 60) ((stepsRootppmpmpmpmm.drop 60).take 12) =
      some (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 72) := by decide +kernel

private theorem areaRootppmpmpmpmmSlice6 :
    runArea tableRootppmpmpmpmm (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 72) ((stepsRootppmpmpmpmm.drop 72).take 12) =
      some (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 84) := by decide +kernel

private theorem areaRootppmpmpmpmmSlice7 :
    runArea tableRootppmpmpmpmm (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 84) ((stepsRootppmpmpmpmm.drop 84).take 12) =
      some (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 96) := by decide +kernel

private theorem areaRootppmpmpmpmmSlice8 :
    runArea tableRootppmpmpmpmm (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 96) ((stepsRootppmpmpmpmm.drop 96).take 12) =
      some (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 108) := by decide +kernel

private theorem areaRootppmpmpmpmmSlice9 :
    runArea tableRootppmpmpmpmm (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 108) ((stepsRootppmpmpmpmm.drop 108).take 12) =
      some (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 120) := by decide +kernel

private theorem areaRootppmpmpmpmmSlice10 :
    runArea tableRootppmpmpmpmm (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 120) ((stepsRootppmpmpmpmm.drop 120).take 12) =
      some (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 132) := by decide +kernel

private theorem areaRootppmpmpmpmmSlice11 :
    runArea tableRootppmpmpmpmm (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 132) ((stepsRootppmpmpmpmm.drop 132).take 12) =
      some (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 144) := by decide +kernel

private theorem areaRootppmpmpmpmmSlice12 :
    runArea tableRootppmpmpmpmm (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 144) ((stepsRootppmpmpmpmm.drop 144).take 12) =
      some (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 156) := by decide +kernel

private theorem areaRootppmpmpmpmmSlice13 :
    runArea tableRootppmpmpmpmm (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 156) ((stepsRootppmpmpmpmm.drop 156).take 12) =
      some (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 168) := by decide +kernel

private theorem areaRootppmpmpmpmmSlice14 :
    runArea tableRootppmpmpmpmm (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 168) ((stepsRootppmpmpmpmm.drop 168).take 12) =
      some (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 180) := by decide +kernel

private theorem areaRootppmpmpmpmmSlice15 :
    runArea tableRootppmpmpmpmm (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 180) ((stepsRootppmpmpmpmm.drop 180).take 12) =
      some (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 192) := by decide +kernel

private theorem areaRootppmpmpmpmmSlice16 :
    runArea tableRootppmpmpmpmm (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 192) ((stepsRootppmpmpmpmm.drop 192).take 12) =
      some (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 204) := by decide +kernel

private theorem areaRootppmpmpmpmmSlice17 :
    runArea tableRootppmpmpmpmm (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 204) ((stepsRootppmpmpmpmm.drop 204).take 12) =
      some (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 216) := by decide +kernel

private theorem areaRootppmpmpmpmmSlice18 :
    runArea tableRootppmpmpmpmm (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 216) ((stepsRootppmpmpmpmm.drop 216).take 12) =
      some (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 228) := by decide +kernel

private theorem areaRootppmpmpmpmmSlice19 :
    runArea tableRootppmpmpmpmm (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 228) ((stepsRootppmpmpmpmm.drop 228).take 12) =
      some (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 240) := by decide +kernel

private theorem areaRootppmpmpmpmmSlice20 :
    runArea tableRootppmpmpmpmm (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 240) ((stepsRootppmpmpmpmm.drop 240).take 12) =
      some (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 252) := by decide +kernel

private theorem areaRootppmpmpmpmmSlice21 :
    runArea tableRootppmpmpmpmm (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 252) ((stepsRootppmpmpmpmm.drop 252).take 12) =
      some (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 264) := by decide +kernel

private theorem areaRootppmpmpmpmmSlice22 :
    runArea tableRootppmpmpmpmm (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 264) ((stepsRootppmpmpmpmm.drop 264).take 12) =
      some (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 276) := by decide +kernel

private theorem areaRootppmpmpmpmmSlice23 :
    runArea tableRootppmpmpmpmm (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 276) ((stepsRootppmpmpmpmm.drop 276).take 12) =
      some (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 288) := by decide +kernel

private theorem areaRootppmpmpmpmmSlice24 :
    runArea tableRootppmpmpmpmm (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 288) ((stepsRootppmpmpmpmm.drop 288).take 12) =
      some (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 300) := by decide +kernel

private theorem areaRootppmpmpmpmmSlice25 :
    runArea tableRootppmpmpmpmm (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 300) ((stepsRootppmpmpmpmm.drop 300).take 12) =
      some (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 312) := by decide +kernel

private theorem areaRootppmpmpmpmmSlice26 :
    runArea tableRootppmpmpmpmm (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 312) ((stepsRootppmpmpmpmm.drop 312).take 12) =
      some (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 324) := by decide +kernel

private theorem areaRootppmpmpmpmmSlice27 :
    runArea tableRootppmpmpmpmm (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 324) ((stepsRootppmpmpmpmm.drop 324).take 12) =
      some (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 336) := by decide +kernel

private theorem areaRootppmpmpmpmmSlice28 :
    runArea tableRootppmpmpmpmm (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 336) ((stepsRootppmpmpmpmm.drop 336).take 12) =
      some (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 348) := by decide +kernel

private theorem areaRootppmpmpmpmmSlice29 :
    runArea tableRootppmpmpmpmm (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 348) ((stepsRootppmpmpmpmm.drop 348).take 12) =
      some (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 360) := by decide +kernel

private theorem areaRootppmpmpmpmmSlice30 :
    runArea tableRootppmpmpmpmm (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 360) ((stepsRootppmpmpmpmm.drop 360).take 12) =
      some (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 372) := by decide +kernel

private theorem areaRootppmpmpmpmmSlice31 :
    runArea tableRootppmpmpmpmm (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 372) ((stepsRootppmpmpmpmm.drop 372).take 12) =
      some (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 384) := by decide +kernel

private theorem areaRootppmpmpmpmmSlice32 :
    runArea tableRootppmpmpmpmm (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 384) ((stepsRootppmpmpmpmm.drop 384).take 12) =
      some (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 396) := by decide +kernel

private theorem areaRootppmpmpmpmmSlice33 :
    runArea tableRootppmpmpmpmm (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 396) ((stepsRootppmpmpmpmm.drop 396).take 9) =
      some (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 405) := by decide +kernel

theorem recordsRootppmpmpmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmpmpmm) : RecordsHold A recordsRootppmpmpmpmm := by
  have hsigns := signsRootppmpmpmpmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmpmpmpmm_sound S hp) (ancestorsRootppmpmpmpmm_sound S hp) seedsRootppmpmpmpmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 12) :=
    S.run_area hsigns hbase areaRootppmpmpmpmmSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 24) :=
    S.run_area hsigns h0 areaRootppmpmpmpmmSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 36) :=
    S.run_area hsigns h1 areaRootppmpmpmpmmSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 48) :=
    S.run_area hsigns h2 areaRootppmpmpmpmmSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 60) :=
    S.run_area hsigns h3 areaRootppmpmpmpmmSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 72) :=
    S.run_area hsigns h4 areaRootppmpmpmpmmSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 84) :=
    S.run_area hsigns h5 areaRootppmpmpmpmmSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 96) :=
    S.run_area hsigns h6 areaRootppmpmpmpmmSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 108) :=
    S.run_area hsigns h7 areaRootppmpmpmpmmSlice8
  have h9 : RecordsHold A (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 120) :=
    S.run_area hsigns h8 areaRootppmpmpmpmmSlice9
  have h10 : RecordsHold A (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 132) :=
    S.run_area hsigns h9 areaRootppmpmpmpmmSlice10
  have h11 : RecordsHold A (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 144) :=
    S.run_area hsigns h10 areaRootppmpmpmpmmSlice11
  have h12 : RecordsHold A (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 156) :=
    S.run_area hsigns h11 areaRootppmpmpmpmmSlice12
  have h13 : RecordsHold A (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 168) :=
    S.run_area hsigns h12 areaRootppmpmpmpmmSlice13
  have h14 : RecordsHold A (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 180) :=
    S.run_area hsigns h13 areaRootppmpmpmpmmSlice14
  have h15 : RecordsHold A (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 192) :=
    S.run_area hsigns h14 areaRootppmpmpmpmmSlice15
  have h16 : RecordsHold A (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 204) :=
    S.run_area hsigns h15 areaRootppmpmpmpmmSlice16
  have h17 : RecordsHold A (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 216) :=
    S.run_area hsigns h16 areaRootppmpmpmpmmSlice17
  have h18 : RecordsHold A (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 228) :=
    S.run_area hsigns h17 areaRootppmpmpmpmmSlice18
  have h19 : RecordsHold A (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 240) :=
    S.run_area hsigns h18 areaRootppmpmpmpmmSlice19
  have h20 : RecordsHold A (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 252) :=
    S.run_area hsigns h19 areaRootppmpmpmpmmSlice20
  have h21 : RecordsHold A (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 264) :=
    S.run_area hsigns h20 areaRootppmpmpmpmmSlice21
  have h22 : RecordsHold A (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 276) :=
    S.run_area hsigns h21 areaRootppmpmpmpmmSlice22
  have h23 : RecordsHold A (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 288) :=
    S.run_area hsigns h22 areaRootppmpmpmpmmSlice23
  have h24 : RecordsHold A (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 300) :=
    S.run_area hsigns h23 areaRootppmpmpmpmmSlice24
  have h25 : RecordsHold A (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 312) :=
    S.run_area hsigns h24 areaRootppmpmpmpmmSlice25
  have h26 : RecordsHold A (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 324) :=
    S.run_area hsigns h25 areaRootppmpmpmpmmSlice26
  have h27 : RecordsHold A (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 336) :=
    S.run_area hsigns h26 areaRootppmpmpmpmmSlice27
  have h28 : RecordsHold A (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 348) :=
    S.run_area hsigns h27 areaRootppmpmpmpmmSlice28
  have h29 : RecordsHold A (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 360) :=
    S.run_area hsigns h28 areaRootppmpmpmpmmSlice29
  have h30 : RecordsHold A (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 372) :=
    S.run_area hsigns h29 areaRootppmpmpmpmmSlice30
  have h31 : RecordsHold A (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 384) :=
    S.run_area hsigns h30 areaRootppmpmpmpmmSlice31
  have h32 : RecordsHold A (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 396) :=
    S.run_area hsigns h31 areaRootppmpmpmpmmSlice32
  have h33 : RecordsHold A (recordsThrough seedsRootppmpmpmpmm stepsRootppmpmpmpmm 405) :=
    S.run_area hsigns h32 areaRootppmpmpmpmmSlice33
  exact h33

def endRootppmpmpmpmm : ScalarEnd := .interval 499 498

theorem terminalRootppmpmpmpmm_checked : endRootppmpmpmpmm.check tableRootppmpmpmpmm recordsRootppmpmpmpmm = true := by decide +kernel

theorem caseRootppmpmpmpmm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppmpmpmpmm) : False :=
  S.scalar_end (signsRootppmpmpmpmm_sound S hp) (recordsRootppmpmpmpmm_sound S hp) terminalRootppmpmpmpmm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
