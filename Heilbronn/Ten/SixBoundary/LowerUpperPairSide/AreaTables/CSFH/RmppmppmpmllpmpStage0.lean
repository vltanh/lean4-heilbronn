module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLLpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((12087/100000),(207043/1000000)), ((13223/125000),(401789/1000000)), ((98677/125000),(175041/200000)), ((122473/200000),(906027/1000000)), ((98677/125000),(175041/200000)), ((913827/1000000),(1)), ((127039/1000000),(449029/1000000)), ((354739/1000000),(678173/1000000)), ((233743/500000),(156441/200000)), ((240559/1000000),(18069/31250)), ((53951/250000),(679461/2000000)), ((738661/1000000),(88673/100000)), ((116181/125000),(1)), ((32171/200000),(218603/500000))]

def facts : List SFact :=
  [Bracket.fact (0,1,2) true, Bracket.fact (0,1,9) true, Bracket.fact (0,1,3) true,
   Bracket.fact (0,1,4) true, Bracket.fact (0,1,5) true, Bracket.fact (0,2,9) true,
   Bracket.fact (0,2,3) true, Bracket.fact (0,2,4) true, Bracket.fact (0,2,5) true,
   Bracket.fact (0,3,9) false, Bracket.fact (0,4,9) false, Bracket.fact (0,5,9) false,
   Bracket.fact (0,3,4) true, Bracket.fact (0,3,5) true, Bracket.fact (0,4,5) true,
   Bracket.fact (1,2,9) true, Bracket.fact (1,2,3) true, Bracket.fact (1,2,4) true,
   Bracket.fact (1,2,5) true, Bracket.fact (1,3,9) false, Bracket.fact (1,4,9) false,
   Bracket.fact (1,5,9) false, Bracket.fact (1,3,4) true, Bracket.fact (1,3,5) true,
   Bracket.fact (1,4,5) true, Bracket.fact (2,3,9) false, Bracket.fact (2,4,9) false,
   Bracket.fact (2,5,9) false, Bracket.fact (2,3,4) true, Bracket.fact (2,3,5) true,
   Bracket.fact (2,4,5) true, Bracket.fact (3,4,9) true, Bracket.fact (3,5,9) true,
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,6) true,
   Bracket.fact (1,2,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,6,9) true,
   Bracket.fact (3,4,6) true, Bracket.fact (4,5,6) true, Bracket.fact (0,5,6) false,
   Bracket.fact (2,5,6) true, Bracket.fact (0,1,7) true, Bracket.fact (1,2,7) true,
   Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,4,7) true,
   Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true, Bracket.fact (1,2,8) true,
   Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (3,4,8) true,
   Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false, Bracket.fact (2,5,8) false,
   Bracket.fact (2,3,8) true, Bracket.fact (2,3,6) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,6) true, Bracket.fact (1,5,6) false, Bracket.fact (6,7,9) true,
   Bracket.fact (1,3,6) true, Bracket.fact (0,2,6) true, Bracket.fact (0,6,9) false,
   Bracket.fact (0,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (1,4,6) true,
   Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true, Bracket.fact (1,6,7) false,
   Bracket.fact (3,5,6) true, Bracket.fact (3,6,8) false, Bracket.fact (4,6,7) true,
   Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (3,6,7) true, Bracket.fact (5,6,9) true,
   Bracket.fact (0,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (2,6,7) false,
   Bracket.fact (5,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(37258892963/50000000000)⟩, ⟨areaIndex (4,5,8),false,(45745039899/200000000000)⟩, ⟨areaIndex (3,5,9),false,(93975247887/125000000000)⟩,
   ⟨areaIndex (2,8,9),false,(54689719799/125000000000)⟩, ⟨areaIndex (2,6,9),false,(216203790847/500000000000)⟩, ⟨areaIndex (2,5,9),false,(34732588231/62500000000)⟩,
   ⟨areaIndex (2,4,9),false,(26323/125000)⟩, ⟨areaIndex (2,4,6),false,(374083/500000)⟩, ⟨areaIndex (2,4,5),false,(175041/200000)⟩,
   ⟨areaIndex (2,3,9),false,(4903790639/31250000000)⟩, ⟨areaIndex (2,3,5),false,(115727026279/125000000000)⟩, ⟨areaIndex (1,6,9),false,(603014174343/1000000000000)⟩,
   ⟨areaIndex (1,5,9),false,(58779087469/62500000000)⟩, ⟨areaIndex (1,4,9),false,(9803129683/12500000000)⟩, ⟨areaIndex (1,4,5),false,(175041/200000)⟩,
   ⟨areaIndex (1,3,5),false,(123757395021/125000000000)⟩, ⟨areaIndex (0,6,9),false,(110444669117/200000000000)⟩, ⟨areaIndex (0,5,9),false,(87913/100000)⟩,
   ⟨areaIndex (0,5,8),false,(59733454893/200000000000)⟩, ⟨areaIndex (0,4,9),false,(21189130031/25000000000)⟩, ⟨areaIndex (0,4,5),false,(15388379433/20000000000)⟩,
   ⟨areaIndex (0,3,9),false,(186293/250000)⟩, ⟨areaIndex (0,3,5),false,(87913/100000)⟩, ⟨areaIndex (0,2,6),false,(108405701469/200000000000)⟩,
   ⟨areaIndex (0,2,5),false,(15388379433/20000000000)⟩, ⟨areaIndex (0,2,4),false,(175041/200000)⟩, ⟨areaIndex (0,2,3),false,(20469932293/25000000000)⟩,
   ⟨areaIndex (0,1,5),false,(35322476357/100000000000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(268941725927/1000000000000)⟩, ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,6),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(279/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(899371/2000000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(98677/125000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(6721392667/16000000000)⟩, ⟨areaIndex (2,3,4),true,(24959/200000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,6,9),true,(279/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(45656586229/62500000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(396351442241/500000000000)⟩,
   ⟨areaIndex (1,3,4),true,(21160415221/125000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(286324947447/1000000000000)⟩,
   ⟨areaIndex (1,2,4),true,(387627/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,4,9),true,(535572489321/1000000000000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(347/500)⟩, ⟨areaIndex (0,3,5),true,(22087/31250)⟩, ⟨areaIndex (0,2,9),true,(3597679463/25000000000)⟩,
   ⟨areaIndex (0,2,8),true,(23217423133/50000000000)⟩, ⟨areaIndex (0,2,4),true,(98677/125000)⟩, ⟨areaIndex (0,1,9),true,(116572153/1000000000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(1177591249/6250000000)⟩,
   ⟨areaIndex (0,1,3),true,(4321557677/25000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (37258892963/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,8) true false
      [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10])] (45745039899/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (93975247887/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (54689719799/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,6,9) false false
      [((-1),[6, 13]), ((1),[2, 13]), ((1),[7, 12]), ((-1),[2, 7])] (216203790847/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (34732588231/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (26323/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,6) true false
      [((1),[4, 7]), ((-1),[2, 7]), ((-1),[6]), ((1),[2])] (374083/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (175041/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (4903790639/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (115727026279/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,6,9) false false
      [((-1),[6, 13]), ((1),[1, 13]), ((1),[7, 12]), ((-1),[1, 7])] (603014174343/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (58779087469/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (9803129683/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (175041/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (123757395021/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,6,9) false false
      [((-1),[6, 13]), ((1),[0, 6]), ((1),[7, 12]), ((-1),[0, 12])] (110444669117/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (87913/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (59733454893/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (21189130031/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (15388379433/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (186293/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (87913/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,6) true false
      [((1),[2, 7]), ((-1),[0, 2]), ((1),[0, 6])] (108405701469/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (15388379433/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (175041/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (20469932293/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (35322476357/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,8,9) true true
      [((-1),[10, 13]), ((1),[10]), ((1),[4, 13]), ((1),[11, 12]), ((-1),[4, 11]), ((-1),[12])] (268941725927/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,8) true true
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (899371/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (98677/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (6721392667/16000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (24959/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (45656586229/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (396351442241/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (21160415221/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,8) true true
      [((-1),[2, 11]), ((1),[1, 11])] (286324947447/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (387627/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (535572489321/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (22087/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (3597679463/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (23217423133/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (98677/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (116572153/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (1177591249/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (4321557677/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,5) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (4,5,9) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,4,5,6,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,2,5,6,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,0,1,4,6⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,0,4,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,4,6,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨9,0,4,6,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,0,5,6,7⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 4 2 5 6 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 4 5 7 8 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 8 0 6 7 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 8 1 6 7 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 5 9 2 4 7 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 7 9 2 4 5 6

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,5,6,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,5,7,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,5,8,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,6,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,7,8,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def terms25 : SignedPoly := [((1),[(0,6,9),(2,6,9)]), ((1023/1000),[(0,6,9)]), ((1023/1000),[(0,2,6)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 6) (b := 0) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms26 : SignedPoly := [((1),[(2,6,9),(2,8,9)]), ((1023/1000),[(2,6,9)]), ((-1023/1000),[(2,6,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 6) (c := 5) (d := 8) (e := 9) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms27 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,5,9)]), ((-1),[(5,6,7)]), ((-1),[(6,7,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 5 6 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (2,5,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (2,6,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (3,5,9) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (4,5,6) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨2,6,7,8,9⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨5,0,2,7,8⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 2 5 0 1 4 6

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 2 5 0 6 7 9

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 4 8 2 3 5 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 6 8 2 3 4 5

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 7 8 0 2 4 5

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 7 9 0 2 5 6

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (0,1,2,5)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (0,2,5,8)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (0,2,5,9)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (0,7,8,9)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (2,3,5,9)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (2,4,5,9)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (2,6,7,9)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (3,5,6,8)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (4,5,6,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (4,5,8,9)

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .fan (0,8,9) 7

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .fan (1,2,5) 6

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (2,8,9) 7

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨0,2,5,6,9⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨9,0,6,7,8⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 0 9 2 6 7 8

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 2 5 3 4 6 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (2,3,8,9)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (0,5,7) 6

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨0,4,5,6,9⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨7,0,5,6,9⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 0 4 2 3 5 9

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 0 9 2 4 5 6

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 1 4 0 5 6 9

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def terms72 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause72 : Clause := [(terms72.index facts).getD []]

theorem clause72_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause72).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms72 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms72,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation73 : Relation := .plucker ⟨7,2,4,5,8⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .six 0 9 2 5 6 7

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .fan (0,5,9) 7

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 5 9 0 1 3 7

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (0,2,5,7)

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .affine (0,3,7,9)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (2,5,7,9)

def clause79 : Clause := [(relation79.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   clause72_holds S hs,
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[69, 18, 1],⟨areaIndex (0,4,8),true,(166607/1000000)⟩⟩, .regular ⟨.polynomial 1,[36, 34, 30],⟨areaIndex (4,5,9),true,(454941/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[54, 47, 52, 51, 12],⟨areaIndex (2,4,9),true,(58453/500000)⟩⟩, .regular ⟨.polynomial 3,[52, 46, 0, 49, 8],⟨areaIndex (2,4,6),true,(41589/100000)⟩⟩,
   .regular ⟨.polynomial 3,[53, 47, 1, 50, 11],⟨areaIndex (2,5,9),true,(154457/500000)⟩⟩, .regular ⟨.polynomial 4,[78, 45, 74, 57, 13],⟨areaIndex (0,3,4),true,(182841/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[2, 4, 3, 42, 14],⟨areaIndex (4,6,9),true,(253451/1000000)⟩⟩, .regular ⟨.polynomial 6,[83, 43, 76, 63, 21],⟨areaIndex (0,5,6),true,(103391/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[78, 37, 74, 45, 26],⟨areaIndex (3,5,9),true,(21809/50000)⟩⟩, .regular ⟨.polynomial 8,[27, 9, 78, 38, 75],⟨areaIndex (4,5,8),false,(56923/250000)⟩⟩,
   .regular ⟨.polynomial 9,[69, 39, 65, 47, 12],⟨areaIndex (1,5,8),true,(183909/1000000)⟩⟩, .regular ⟨.polynomial 10,[57, 9, 6, 47, 19],⟨areaIndex (5,6,9),true,(73409/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(73409/500000)⟩, ⟨areaIndex (1,5,8),true,(183909/1000000)⟩, ⟨areaIndex (4,5,8),false,(56923/250000)⟩,
   ⟨areaIndex (3,5,9),true,(21809/50000)⟩, ⟨areaIndex (0,5,6),true,(103391/1000000)⟩, ⟨areaIndex (4,6,9),true,(253451/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(182841/1000000)⟩, ⟨areaIndex (2,5,9),true,(154457/500000)⟩, ⟨areaIndex (2,4,6),true,(41589/100000)⟩,
   ⟨areaIndex (2,4,9),true,(58453/500000)⟩, ⟨areaIndex (4,5,9),true,(454941/1000000)⟩, ⟨areaIndex (0,4,8),true,(166607/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[61, 41, 7, 47, 12],⟨areaIndex (2,5,8),true,(68537/500000)⟩⟩, .regular ⟨.polynomial 12,[80, 41, 77, 6, 29],⟨areaIndex (4,7,9),true,(132879/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[80, 42, 78, 2, 30],⟨areaIndex (5,7,9),true,(70801/500000)⟩⟩, .regular ⟨.polynomial 14,[61, 14, 46, 88, 2, 83, 35],⟨areaIndex (2,6,8),true,(132123/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[46, 13, 45, 64, 1, 63, 24],⟨areaIndex (7,8,9),true,(4753/50000)⟩⟩, .regular ⟨.polynomial 16,[45, 89, 81, 1, 82, 59, 20],⟨areaIndex (0,6,7),true,(46523/250000)⟩⟩,
   .regular ⟨.polynomial 17,[46, 80, 71, 2, 72, 60, 21],⟨areaIndex (1,6,7),true,(148251/1000000)⟩⟩, .regular ⟨.polynomial 18,[67, 48, 61, 17, 66, 4, 24],⟨areaIndex (4,7,8),true,(206281/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[69, 48, 56, 61, 66, 6, 27],⟨areaIndex (5,7,9),true,(5973/40000)⟩⟩, .regular ⟨.polynomial 20,[13, 3, 53],⟨areaIndex (0,5,7),true,(382483/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[39, 86, 1],⟨areaIndex (0,5,7),false,(127361/200000)⟩⟩, .regular ⟨.polynomial 22,[41, 89, 52],⟨areaIndex (0,8,9),true,(122083/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(122083/250000)⟩, ⟨areaIndex (0,5,7),false,(127361/200000)⟩, ⟨areaIndex (0,5,7),true,(382483/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(5973/40000)⟩, ⟨areaIndex (4,7,8),true,(206281/1000000)⟩, ⟨areaIndex (1,6,7),true,(148251/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(46523/250000)⟩, ⟨areaIndex (7,8,9),true,(4753/50000)⟩, ⟨areaIndex (2,6,8),true,(132123/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(70801/500000)⟩, ⟨areaIndex (4,7,9),true,(132879/1000000)⟩, ⟨areaIndex (2,5,8),true,(68537/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[6, 88, 52],⟨areaIndex (0,6,9),true,(93023/250000)⟩⟩, .regular ⟨.polynomial 24,[67, 66, 8],⟨areaIndex (2,8,9),true,(14053/50000)⟩⟩,
   .support 25 ⟨areaIndex (0,6,9), areaIndex (2,6,9), areaIndex (0,2,6), (1023/1000)⟩ [1, 30] ⟨areaIndex (0,2,6),true,(214813/1000000)⟩, .support 26 ⟨areaIndex (2,6,9), areaIndex (2,8,9), areaIndex (2,6,8), (1023/1000)⟩ [70, 30] ⟨areaIndex (2,6,8),true,(39919/250000)⟩,
   .regular ⟨.polynomial 27,[97],⟨areaIndex (0,2,5),true,(347/500)⟩⟩, .regular ⟨.polynomial 28,[69],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,3,4, false⟩,[54, 76, 22, 3, 24, 82, 70],⟨areaIndex (3,4,6),true,(108131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[55, 77, 23, 4, 7, 5, 60],⟨areaIndex (6,8,9),true,(83027/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,0,2, false⟩,[49, 20, 7, 24, 3, 103],⟨areaIndex (0,2,6),true,(15533/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,4,5, true⟩,[50, 21, 8, 25, 53, 33],⟨areaIndex (4,5,6),false,(27557/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[51, 13, 98, 12, 108, 89],⟨areaIndex (1,7,9),true,(2913/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[52, 14, 99, 13, 102, 33],⟨areaIndex (4,7,9),true,(17387/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(17387/125000)⟩, ⟨areaIndex (1,7,9),true,(2913/31250)⟩, ⟨areaIndex (4,5,6),false,(27557/62500)⟩,
   ⟨areaIndex (0,2,6),true,(15533/50000)⟩, ⟨areaIndex (6,8,9),true,(83027/500000)⟩, ⟨areaIndex (3,4,6),true,(108131/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(347/500)⟩, ⟨areaIndex (2,6,8),true,(39919/250000)⟩,
   ⟨areaIndex (0,2,6),true,(214813/1000000)⟩, ⟨areaIndex (2,8,9),true,(14053/50000)⟩, ⟨areaIndex (0,6,9),true,(93023/250000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,6), 7,3,4, false⟩,[52, 64, 100, 18, 30, 5, 74],⟨areaIndex (3,4,7),true,(55339/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,8,9, true⟩,[53, 65, 101, 19, 13, 5],⟨areaIndex (7,8,9),true,(22041/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,6), 7,5,8, true⟩,[49, 66, 3, 19, 27, 69, 67],⟨areaIndex (5,7,8),true,(5351/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[9, 76, 26, 90, 91, 47],⟨areaIndex (2,4,8),false,(634337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[10, 77, 27, 91, 89, 80],⟨areaIndex (4,5,8),true,(47499/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[49, 0, 28, 88, 91, 79, 32],⟨areaIndex (3,8,9),true,(269327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[2, 22, 84, 90, 91, 29],⟨areaIndex (2,5,7),true,(16979/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[3, 23, 85, 91, 51, 33],⟨areaIndex (4,5,7),false,(16299/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,5,6, false⟩,[4, 24, 86, 92, 90, 80, 75],⟨areaIndex (5,6,7),true,(120269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,6), 7,4,8, false⟩,[49, 73, 86, 89, 92, 79, 78],⟨areaIndex (4,7,8),true,(103777/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,6, true⟩,[49, 8, 87, 88, 18, 89],⟨areaIndex (2,6,7),true,(46623/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[49, 76, 5, 84, 99, 55, 44],⟨areaIndex (2,4,8),false,(78597/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(78597/125000)⟩, ⟨areaIndex (2,6,7),true,(46623/500000)⟩, ⟨areaIndex (4,7,8),true,(103777/500000)⟩,
   ⟨areaIndex (5,6,7),true,(120269/1000000)⟩, ⟨areaIndex (4,5,7),false,(16299/25000)⟩, ⟨areaIndex (2,5,7),true,(16979/125000)⟩,
   ⟨areaIndex (3,8,9),true,(269327/1000000)⟩, ⟨areaIndex (4,5,8),true,(47499/500000)⟩, ⟨areaIndex (2,4,8),false,(634337/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(5351/50000)⟩, ⟨areaIndex (7,8,9),true,(22041/200000)⟩, ⟨areaIndex (3,4,7),true,(55339/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,6), 8,7,9, false⟩,[14, 79, 82, 7, 12, 27, 76],⟨areaIndex (7,8,9),true,(114603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[5, 10, 3, 8, 98, 6],⟨areaIndex (2,5,8),true,(239/1600)⟩⟩,
   .regular ⟨.polynomial 29,[5, 78],⟨areaIndex (0,5,9),true,(720119/1000000)⟩⟩, .regular ⟨.polynomial 30,[93, 12],⟨areaIndex (2,3,5),true,(70687/100000)⟩⟩,
   .regular ⟨.polynomial 31,[9, 93, 31],⟨areaIndex (2,5,9),true,(378157/1000000)⟩⟩, .regular ⟨.polynomial 32,[6, 94, 81],⟨areaIndex (2,6,9),true,(139623/500000)⟩⟩,
   .regular ⟨.polynomial 33,[91, 12, 83],⟨areaIndex (3,5,9),true,(455327/1000000)⟩⟩, .regular ⟨.polynomial 34,[14, 89, 86],⟨areaIndex (4,5,6),true,(140499/500000)⟩⟩,
   .regular ⟨.polynomial 1,[15, 89, 85],⟨areaIndex (4,5,9),true,(456939/1000000)⟩⟩, .regular ⟨.polynomial 35,[136, 106, 28, 120, 82],⟨areaIndex (1,2,5),true,(78251/200000)⟩⟩,
   .regular ⟨.polynomial 2,[110, 5, 108, 107, 28],⟨areaIndex (2,4,9),true,(66487/500000)⟩⟩, .regular ⟨.polynomial 36,[108, 101, 107, 9, 11],⟨areaIndex (2,5,7),true,(138853/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(138853/1000000)⟩, ⟨areaIndex (2,4,9),true,(66487/500000)⟩, ⟨areaIndex (1,2,5),true,(78251/200000)⟩,
   ⟨areaIndex (4,5,9),true,(456939/1000000)⟩, ⟨areaIndex (4,5,6),true,(140499/500000)⟩, ⟨areaIndex (3,5,9),true,(455327/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(139623/500000)⟩, ⟨areaIndex (2,5,9),true,(378157/1000000)⟩, ⟨areaIndex (2,3,5),true,(70687/100000)⟩,
   ⟨areaIndex (0,5,9),true,(720119/1000000)⟩, ⟨areaIndex (2,5,8),true,(239/1600)⟩, ⟨areaIndex (7,8,9),true,(114603/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[32, 101, 6, 102, 63],⟨areaIndex (2,6,7),true,(46649/500000)⟩⟩, .regular ⟨.polynomial 6,[137, 5, 130, 117, 75],⟨areaIndex (0,5,6),true,(25901/250000)⟩⟩,
   .regular ⟨.polynomial 38,[33, 21, 131, 12, 70],⟨areaIndex (0,5,8),true,(193777/1000000)⟩⟩, .regular ⟨.polynomial 39,[34, 24, 0, 3, 40],⟨areaIndex (2,5,8),true,(39721/250000)⟩⟩,
   .regular ⟨.polynomial 40,[113, 101, 0, 104, 34],⟨areaIndex (4,5,8),true,(48617/500000)⟩⟩, .regular ⟨.polynomial 10,[111, 8, 12, 9, 73],⟨areaIndex (5,6,9),true,(169967/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[15, 94, 130, 0, 82],⟨areaIndex (5,7,9),true,(149899/1000000)⟩⟩, .regular ⟨.polynomial 41,[144, 113, 135, 9, 142, 116, 91],⟨areaIndex (1,4,6),true,(165481/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[96, 39, 132, 114, 43, 8, 73],⟨areaIndex (0,6,7),true,(8987/40000)⟩⟩, .regular ⟨.polynomial 43,[14, 116, 16, 108, 119, 4, 39],⟨areaIndex (4,8,9),true,(274493/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[118, 99, 112, 13, 117, 3, 75],⟨areaIndex (4,7,8),true,(213329/1000000)⟩⟩, .regular ⟨.polynomial 44,[123, 102, 111, 43, 19, 105, 79],⟨areaIndex (3,6,8),true,(5267/50000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,6,8),true,(5267/50000)⟩, ⟨areaIndex (4,7,8),true,(213329/1000000)⟩, ⟨areaIndex (4,8,9),true,(274493/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(8987/40000)⟩, ⟨areaIndex (1,4,6),true,(165481/1000000)⟩, ⟨areaIndex (5,7,9),true,(149899/1000000)⟩,
   ⟨areaIndex (5,6,9),true,(169967/1000000)⟩, ⟨areaIndex (4,5,8),true,(48617/500000)⟩, ⟨areaIndex (2,5,8),true,(39721/250000)⟩,
   ⟨areaIndex (0,5,8),true,(193777/1000000)⟩, ⟨areaIndex (0,5,6),true,(25901/250000)⟩, ⟨areaIndex (2,6,7),true,(46649/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[145, 33, 141, 114, 43, 1, 80],⟨areaIndex (0,7,8),true,(67887/200000)⟩⟩, .regular ⟨.polynomial 46,[44, 101, 119, 137, 11, 114, 96],⟨areaIndex (5,7,9),true,(152807/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[153, 101, 45],⟨areaIndex (1,2,5),true,(17351/40000)⟩⟩, .regular ⟨.polynomial 48,[46, 93, 11],⟨areaIndex (0,2,8),true,(69277/125000)⟩⟩,
   .regular ⟨.polynomial 49,[47, 93, 23],⟨areaIndex (0,2,9),true,(193027/1000000)⟩⟩, .regular ⟨.polynomial 21,[94, 141, 3],⟨areaIndex (0,5,7),false,(633323/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[9, 142, 106],⟨areaIndex (0,6,9),true,(16427/40000)⟩⟩, .regular ⟨.polynomial 50,[6, 143, 30],⟨areaIndex (0,8,9),true,(273519/500000)⟩⟩,
   .regular ⟨.polynomial 51,[50, 89, 27],⟨areaIndex (3,5,9),false,(137153/200000)⟩⟩, .regular ⟨.polynomial 52,[89, 87, 28],⟨areaIndex (4,5,9),false,(44227/62500)⟩⟩,
   .regular ⟨.polynomial 53,[21, 123, 110],⟨areaIndex (2,6,9),true,(139649/500000)⟩⟩, .regular ⟨.polynomial 54,[120, 11, 114],⟨areaIndex (3,5,6),true,(14567/50000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(14567/50000)⟩, ⟨areaIndex (2,6,9),true,(139649/500000)⟩, ⟨areaIndex (4,5,9),false,(44227/62500)⟩,
   ⟨areaIndex (3,5,9),false,(137153/200000)⟩, ⟨areaIndex (0,8,9),true,(273519/500000)⟩, ⟨areaIndex (0,6,9),true,(16427/40000)⟩,
   ⟨areaIndex (0,5,7),false,(633323/1000000)⟩, ⟨areaIndex (0,2,9),true,(193027/1000000)⟩, ⟨areaIndex (0,2,8),true,(69277/125000)⟩,
   ⟨areaIndex (1,2,5),true,(17351/40000)⟩, ⟨areaIndex (5,7,9),true,(152807/1000000)⟩, ⟨areaIndex (0,7,8),true,(67887/200000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 55,[19, 118, 115],⟨areaIndex (4,5,6),true,(141617/500000)⟩⟩, .regular ⟨.polynomial 56,[20, 15, 114],⟨areaIndex (4,5,9),true,(464727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[110, 132, 24, 53, 13, 128, 47],⟨areaIndex (6,7,8),true,(128447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,0,9, true⟩,[107, 2, 25, 155, 106, 104],⟨areaIndex (0,6,9),false,(27563/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,3, false⟩,[108, 3, 26, 156, 166, 148, 147],⟨areaIndex (1,3,6),true,(245953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,0,5, false⟩,[11, 44, 20, 27, 11],⟨areaIndex (0,5,6),false,(288379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,2,4, false⟩,[12, 45, 21, 28, 163, 139, 138],⟨areaIndex (2,4,6),true,(118077/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,3,4, false⟩,[13, 46, 22, 29, 85, 131, 54],⟨areaIndex (3,4,6),true,(14119/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,8,9, true⟩,[14, 47, 23, 30, 12, 121, 43],⟨areaIndex (6,8,9),true,(45689/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[110, 27, 14, 31, 172, 18, 154],⟨areaIndex (1,2,6),true,(63047/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,0,5, false⟩,[6, 122, 158, 25, 4, 111],⟨areaIndex (0,5,7),false,(126231/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[7, 123, 159, 26, 32, 126, 124],⟨areaIndex (5,7,8),true,(110001/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(110001/1000000)⟩, ⟨areaIndex (0,5,7),false,(126231/200000)⟩, ⟨areaIndex (1,2,6),true,(63047/250000)⟩,
   ⟨areaIndex (6,8,9),true,(45689/250000)⟩, ⟨areaIndex (3,4,6),true,(14119/125000)⟩, ⟨areaIndex (2,4,6),true,(118077/250000)⟩,
   ⟨areaIndex (0,5,6),false,(288379/1000000)⟩, ⟨areaIndex (1,3,6),true,(245953/1000000)⟩, ⟨areaIndex (0,6,9),false,(27563/50000)⟩,
   ⟨areaIndex (6,7,8),true,(128447/1000000)⟩, ⟨areaIndex (4,5,9),true,(464727/1000000)⟩, ⟨areaIndex (4,5,6),true,(141617/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,6), 7,8,9, true⟩,[8, 124, 160, 27, 16, 3],⟨areaIndex (7,8,9),true,(123119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 6,0,2, true⟩,[112, 13, 153, 8, 176, 123, 121],⟨areaIndex (0,2,6),false,(538221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,0,5, true⟩,[112, 13, 154, 30, 174, 167],⟨areaIndex (0,5,6),true,(103841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[69, 136, 35, 150, 151, 107],⟨areaIndex (2,4,8),false,(61029/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[108, 35, 36, 147, 71, 169],⟨areaIndex (0,5,8),true,(20309/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[109, 36, 37, 148, 151, 139, 46],⟨areaIndex (3,8,9),true,(55833/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[2, 31, 144, 150, 151, 38],⟨areaIndex (2,5,7),true,(36127/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,5,6, false⟩,[3, 32, 145, 151, 149, 18, 134],⟨areaIndex (5,6,7),true,(121989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,9, true⟩,[23, 133, 2, 141, 125, 121],⟨areaIndex (0,8,9),false,(741741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[24, 134, 3, 142, 157, 113, 46],⟨areaIndex (2,4,8),false,(301433/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,9, true⟩,[25, 135, 4, 143, 115, 111],⟨areaIndex (2,8,9),false,(17051/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,6, true⟩,[25, 136, 37, 42, 16, 153, 24],⟨areaIndex (2,6,8),true,(168449/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(168449/1000000)⟩, ⟨areaIndex (2,8,9),false,(17051/40000)⟩, ⟨areaIndex (2,4,8),false,(301433/500000)⟩,
   ⟨areaIndex (0,8,9),false,(741741/1000000)⟩, ⟨areaIndex (5,6,7),true,(121989/1000000)⟩, ⟨areaIndex (2,5,7),true,(36127/250000)⟩,
   ⟨areaIndex (3,8,9),true,(55833/200000)⟩, ⟨areaIndex (0,5,8),true,(20309/100000)⟩, ⟨areaIndex (2,4,8),false,(61029/100000)⟩,
   ⟨areaIndex (0,5,6),true,(103841/1000000)⟩, ⟨areaIndex (0,2,6),false,(538221/1000000)⟩, ⟨areaIndex (7,8,9),true,(123119/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 30,[150, 12],⟨areaIndex (2,3,5),true,(709851/1000000)⟩⟩, .regular ⟨.polynomial 57,[36, 173, 12],⟨areaIndex (0,8,9),true,(277777/500000)⟩⟩,
   .regular ⟨.polynomial 58,[16, 166, 156],⟨areaIndex (1,2,5),true,(109547/250000)⟩⟩, .regular ⟨.polynomial 31,[8, 152, 37],⟨areaIndex (2,5,9),true,(78063/200000)⟩⟩,
   .regular ⟨.polynomial 59,[154, 153, 15],⟨areaIndex (2,8,9),true,(309119/1000000)⟩⟩, .regular ⟨.polynomial 33,[150, 11, 142],⟨areaIndex (3,5,9),true,(93033/200000)⟩⟩,
   .regular ⟨.polynomial 60,[85, 35, 37, 15, 131],⟨areaIndex (0,2,6),true,(346993/1000000)⟩⟩, .regular ⟨.polynomial 2,[167, 3, 165, 164, 85],⟨areaIndex (2,4,9),true,(134647/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[165, 158, 164, 52, 10],⟨areaIndex (2,5,7),true,(146287/1000000)⟩⟩, .regular ⟨.polynomial 39,[88, 21, 16, 0, 22],⟨areaIndex (2,5,8),true,(6721/40000)⟩⟩,
   .regular ⟨.polynomial 40,[167, 155, 0, 158, 88],⟨areaIndex (4,5,8),true,(24543/250000)⟩⟩, .regular ⟨.polynomial 10,[165, 33, 7, 34, 127],⟨areaIndex (5,6,9),true,(10981/62500)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(10981/62500)⟩, ⟨areaIndex (4,5,8),true,(24543/250000)⟩, ⟨areaIndex (2,5,8),true,(6721/40000)⟩,
   ⟨areaIndex (2,5,7),true,(146287/1000000)⟩, ⟨areaIndex (2,4,9),true,(134647/1000000)⟩, ⟨areaIndex (0,2,6),true,(346993/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(93033/200000)⟩, ⟨areaIndex (2,8,9),true,(309119/1000000)⟩, ⟨areaIndex (2,5,9),true,(78063/200000)⟩,
   ⟨areaIndex (1,2,5),true,(109547/250000)⟩, ⟨areaIndex (0,8,9),true,(277777/500000)⟩, ⟨areaIndex (2,3,5),true,(709851/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 61,[184, 27, 10, 148, 32],⟨areaIndex (7,8,9),true,(31139/250000)⟩⟩, .regular ⟨.polynomial 62,[34, 44, 163, 42, 13, 185, 16],⟨areaIndex (2,6,7),true,(106037/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[199, 168, 190, 11, 197, 171, 146],⟨areaIndex (1,4,6),true,(85577/500000)⟩⟩, .regular ⟨.polynomial 63,[31, 5, 157, 14, 162, 169, 131],⟨areaIndex (3,6,8),true,(26749/250000)⟩⟩,
   .regular ⟨.polynomial 16,[152, 48, 188, 16, 45, 166, 17],⟨areaIndex (0,6,7),true,(247259/1000000)⟩⟩, .regular ⟨.polynomial 43,[11, 172, 13, 164, 175, 6, 95],⟨areaIndex (4,8,9),true,(280713/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[174, 155, 168, 40, 173, 52, 131],⟨areaIndex (4,7,8),true,(43397/200000)⟩⟩, .regular ⟨.polynomial 45,[200, 31, 196, 169, 98, 0, 135],⟨areaIndex (0,7,8),true,(345023/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[99, 156, 174, 192, 29, 169, 30],⟨areaIndex (5,7,9),true,(153929/1000000)⟩⟩, .regular ⟨.polynomial 48,[100, 147, 11],⟨areaIndex (0,2,8),true,(563357/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[101, 147, 18],⟨areaIndex (0,2,9),true,(41037/200000)⟩⟩, .regular ⟨.polynomial 20,[36, 6, 27],⟨areaIndex (0,5,6),false,(261907/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,6),false,(261907/1000000)⟩, ⟨areaIndex (0,2,9),true,(41037/200000)⟩, ⟨areaIndex (0,2,8),true,(563357/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(153929/1000000)⟩, ⟨areaIndex (0,7,8),true,(345023/1000000)⟩, ⟨areaIndex (4,7,8),true,(43397/200000)⟩,
   ⟨areaIndex (4,8,9),true,(280713/1000000)⟩, ⟨areaIndex (0,6,7),true,(247259/1000000)⟩, ⟨areaIndex (3,6,8),true,(26749/250000)⟩,
   ⟨areaIndex (1,4,6),true,(85577/500000)⟩, ⟨areaIndex (2,6,7),true,(106037/1000000)⟩, ⟨areaIndex (7,8,9),true,(31139/250000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 23,[7, 196, 160],⟨areaIndex (0,6,9),true,(433259/1000000)⟩⟩, .regular ⟨.polynomial 50,[5, 197, 12],⟨areaIndex (0,8,9),true,(562579/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[104, 143, 22],⟨areaIndex (3,5,9),false,(673607/1000000)⟩⟩, .regular ⟨.polynomial 64,[144, 22, 33],⟨areaIndex (2,3,8),true,(215681/500000)⟩⟩,
   .regular ⟨.polynomial 52,[144, 142, 24],⟨areaIndex (4,5,9),false,(347737/500000)⟩⟩, .regular ⟨.polynomial 53,[15, 178, 165],⟨areaIndex (2,6,9),true,(292037/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[175, 14, 169],⟨areaIndex (3,5,6),true,(73249/250000)⟩⟩, .regular ⟨.polynomial 55,[20, 173, 170],⟨areaIndex (4,5,6),true,(71043/250000)⟩⟩,
   .regular ⟨.polynomial 56,[21, 14, 169],⟨areaIndex (4,5,9),true,(94377/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[165, 187, 42, 26, 13, 183, 45],⟨areaIndex (6,7,8),true,(131129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,0,9, true⟩,[162, 2, 43, 210, 161, 159],⟨areaIndex (0,6,9),false,(550179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,3, false⟩,[163, 3, 44, 211, 221, 203, 202],⟨areaIndex (1,3,6),true,(122979/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,6),true,(122979/500000)⟩, ⟨areaIndex (0,6,9),false,(550179/1000000)⟩, ⟨areaIndex (6,7,8),true,(131129/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(94377/200000)⟩, ⟨areaIndex (4,5,6),true,(71043/250000)⟩, ⟨areaIndex (3,5,6),true,(73249/250000)⟩,
   ⟨areaIndex (2,6,9),true,(292037/1000000)⟩, ⟨areaIndex (4,5,9),false,(347737/500000)⟩, ⟨areaIndex (2,3,8),true,(215681/500000)⟩,
   ⟨areaIndex (3,5,9),false,(673607/1000000)⟩, ⟨areaIndex (0,8,9),true,(562579/1000000)⟩, ⟨areaIndex (0,6,9),true,(433259/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 6,2,4, false⟩,[49, 40, 19, 45, 217, 193, 192],⟨areaIndex (2,4,6),true,(500427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,8,9, true⟩,[50, 41, 20, 46, 11, 174, 24],⟨areaIndex (6,8,9),true,(188951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[163, 26, 13, 47, 225, 35, 207],⟨areaIndex (1,2,6),true,(263117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,0,5, false⟩,[4, 175, 211, 22, 15, 164],⟨areaIndex (0,5,7),false,(626193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[5, 176, 212, 23, 47, 179, 177],⟨areaIndex (5,7,8),true,(111609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,8,9, true⟩,[6, 177, 213, 24, 15, 3],⟨areaIndex (7,8,9),true,(25407/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 6,0,2, true⟩,[165, 11, 206, 6, 229, 176, 174],⟨areaIndex (0,2,6),false,(67087/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,0,5, true⟩,[165, 11, 207, 28, 227, 220],⟨areaIndex (0,5,6),true,(103941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[122, 189, 34, 16, 204, 160],⟨areaIndex (2,4,8),false,(150053/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[161, 34, 35, 200, 124, 222],⟨areaIndex (0,5,8),true,(105541/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[162, 35, 36, 201, 204, 192, 40],⟨areaIndex (3,8,9),true,(14211/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[2, 28, 197, 203, 204, 37],⟨areaIndex (2,5,7),true,(2967/20000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(2967/20000)⟩, ⟨areaIndex (3,8,9),true,(14211/50000)⟩, ⟨areaIndex (0,5,8),true,(105541/500000)⟩,
   ⟨areaIndex (2,4,8),false,(150053/250000)⟩, ⟨areaIndex (0,5,6),true,(103941/1000000)⟩, ⟨areaIndex (0,2,6),false,(67087/125000)⟩,
   ⟨areaIndex (7,8,9),true,(25407/200000)⟩, ⟨areaIndex (5,7,8),true,(111609/1000000)⟩, ⟨areaIndex (0,5,7),false,(626193/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(263117/1000000)⟩, ⟨areaIndex (6,8,9),true,(188951/1000000)⟩, ⟨areaIndex (2,4,6),true,(500427/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,5,6, false⟩,[3, 29, 198, 204, 202, 16, 187],⟨areaIndex (5,6,7),true,(122621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,9, true⟩,[22, 186, 2, 194, 178, 174],⟨areaIndex (0,8,9),false,(739261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[23, 187, 3, 195, 210, 166, 42],⟨areaIndex (2,4,8),false,(14943/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,9, true⟩,[24, 188, 4, 196, 168, 164],⟨areaIndex (2,8,9),false,(211969/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,6, true⟩,[23, 189, 34, 41, 15, 206, 22],⟨areaIndex (2,6,8),true,(175577/1000000)⟩⟩, .regular ⟨.polynomial 65,[13, 36, 4],⟨areaIndex (0,5,6),false,(256313/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[34, 226, 12],⟨areaIndex (0,8,9),true,(282529/500000)⟩⟩, .regular ⟨.polynomial 58,[16, 219, 209],⟨areaIndex (1,2,5),true,(449117/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 205, 35],⟨areaIndex (2,5,9),true,(395279/1000000)⟩⟩, .regular ⟨.polynomial 59,[207, 206, 15],⟨areaIndex (2,8,9),true,(62607/200000)⟩⟩,
   .regular ⟨.polynomial 33,[203, 11, 195],⟨areaIndex (3,5,9),true,(23511/50000)⟩⟩, .regular ⟨.polynomial 60,[138, 34, 36, 15, 184],⟨areaIndex (0,2,6),true,(366281/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(366281/1000000)⟩, ⟨areaIndex (3,5,9),true,(23511/50000)⟩, ⟨areaIndex (2,8,9),true,(62607/200000)⟩,
   ⟨areaIndex (2,5,9),true,(395279/1000000)⟩, ⟨areaIndex (1,2,5),true,(449117/1000000)⟩, ⟨areaIndex (0,8,9),true,(282529/500000)⟩,
   ⟨areaIndex (0,5,6),false,(256313/1000000)⟩, ⟨areaIndex (2,6,8),true,(175577/1000000)⟩, ⟨areaIndex (2,8,9),false,(211969/500000)⟩,
   ⟨areaIndex (2,4,8),false,(14943/25000)⟩, ⟨areaIndex (0,8,9),false,(739261/1000000)⟩, ⟨areaIndex (5,6,7),true,(122621/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 66,[237, 35, 187, 6, 185],⟨areaIndex (0,4,6),true,(94911/1000000)⟩⟩, .regular ⟨.polynomial 36,[218, 211, 217, 51, 10],⟨areaIndex (2,5,7),true,(148969/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[141, 21, 16, 0, 22],⟨areaIndex (2,5,8),true,(17391/100000)⟩⟩, .regular ⟨.polynomial 40,[220, 208, 0, 211, 141],⟨areaIndex (4,5,8),true,(3951/40000)⟩⟩,
   .regular ⟨.polynomial 10,[218, 31, 7, 32, 180],⟨areaIndex (5,6,9),true,(89243/500000)⟩⟩, .regular ⟨.polynomial 61,[237, 27, 10, 201, 30],⟨areaIndex (7,8,9),true,(63727/500000)⟩⟩,
   .regular ⟨.polynomial 62,[32, 43, 216, 41, 13, 238, 16],⟨areaIndex (2,6,7),true,(112987/1000000)⟩⟩, .regular ⟨.polynomial 16,[203, 45, 239, 14, 42, 217, 15],⟨areaIndex (0,6,7),true,(51429/200000)⟩⟩,
   .regular ⟨.polynomial 43,[9, 223, 11, 215, 226, 4, 146],⟨areaIndex (4,8,9),true,(28379/100000)⟩⟩, .regular ⟨.polynomial 18,[225, 206, 219, 36, 224, 48, 182],⟨areaIndex (4,7,8),true,(219091/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[251, 29, 247, 220, 149, 0, 186],⟨areaIndex (0,7,8),true,(348143/1000000)⟩⟩, .regular ⟨.polynomial 46,[150, 207, 225, 243, 27, 220, 28],⟨areaIndex (5,7,9),true,(9649/62500)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(9649/62500)⟩, ⟨areaIndex (0,7,8),true,(348143/1000000)⟩, ⟨areaIndex (4,7,8),true,(219091/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(28379/100000)⟩, ⟨areaIndex (0,6,7),true,(51429/200000)⟩, ⟨areaIndex (2,6,7),true,(112987/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(63727/500000)⟩, ⟨areaIndex (5,6,9),true,(89243/500000)⟩, ⟨areaIndex (4,5,8),true,(3951/40000)⟩,
   ⟨areaIndex (2,5,8),true,(17391/100000)⟩, ⟨areaIndex (2,5,7),true,(148969/1000000)⟩, ⟨areaIndex (0,4,6),true,(94911/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 48,[151, 198, 9],⟨areaIndex (0,2,8),true,(284621/500000)⟩⟩, .regular ⟨.polynomial 49,[152, 198, 16],⟨areaIndex (0,2,9),true,(210149/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[34, 6, 25],⟨areaIndex (0,5,6),false,(246427/1000000)⟩⟩, .regular ⟨.polynomial 23,[7, 247, 211],⟨areaIndex (0,6,9),true,(88629/200000)⟩⟩,
   .regular ⟨.polynomial 50,[5, 248, 10],⟨areaIndex (0,8,9),true,(568597/1000000)⟩⟩, .regular ⟨.polynomial 51,[155, 194, 20],⟨areaIndex (3,5,9),false,(668643/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[195, 20, 31],⟨areaIndex (2,3,8),true,(440333/1000000)⟩⟩, .regular ⟨.polynomial 52,[195, 193, 22],⟨areaIndex (4,5,9),false,(69051/100000)⟩⟩,
   .regular ⟨.polynomial 53,[13, 229, 216],⟨areaIndex (2,6,9),true,(298987/1000000)⟩⟩, .regular ⟨.polynomial 55,[17, 223, 220],⟨areaIndex (4,5,6),true,(11391/40000)⟩⟩,
   .regular ⟨.polynomial 56,[18, 13, 219],⟨areaIndex (4,5,9),true,(95113/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[215, 237, 39, 23, 12, 233, 42],⟨areaIndex (6,7,8),true,(66349/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(66349/500000)⟩, ⟨areaIndex (4,5,9),true,(95113/200000)⟩, ⟨areaIndex (4,5,6),true,(11391/40000)⟩,
   ⟨areaIndex (2,6,9),true,(298987/1000000)⟩, ⟨areaIndex (4,5,9),false,(69051/100000)⟩, ⟨areaIndex (2,3,8),true,(440333/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(668643/1000000)⟩, ⟨areaIndex (0,8,9),true,(568597/1000000)⟩, ⟨areaIndex (0,6,9),true,(88629/200000)⟩,
   ⟨areaIndex (0,5,6),false,(246427/1000000)⟩, ⟨areaIndex (0,2,9),true,(210149/1000000)⟩, ⟨areaIndex (0,2,8),true,(284621/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 6,0,9, true⟩,[212, 2, 40, 23, 211, 209],⟨areaIndex (0,6,9),false,(109897/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,2,4, false⟩,[45, 36, 17, 41, 266, 242, 241],⟨areaIndex (2,4,6),true,(257677/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,8,9, true⟩,[46, 37, 18, 42, 9, 223, 20],⟨areaIndex (6,8,9),true,(3837/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[212, 22, 11, 43, 274, 31, 256],⟨areaIndex (1,2,6),true,(68127/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,1,4, false⟩,[213, 23, 12, 44, 273, 253, 209],⟨areaIndex (1,4,6),true,(176771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,0,5, false⟩,[4, 225, 261, 21, 14, 214],⟨areaIndex (0,5,7),false,(311627/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,0,6, false⟩,[5, 226, 262, 22, 5],⟨areaIndex (0,6,7),false,(72697/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[6, 227, 263, 23, 45, 230, 228],⟨areaIndex (5,7,8),true,(22597/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,8,9, true⟩,[7, 228, 264, 24, 15, 5],⟨areaIndex (7,8,9),true,(25741/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,0,5, true⟩,[215, 11, 257, 4, 277, 270],⟨areaIndex (0,5,6),true,(20801/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[172, 239, 31, 15, 254, 210],⟨areaIndex (2,4,8),false,(148431/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[173, 240, 32, 16, 212, 208],⟨areaIndex (2,8,9),false,(211137/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(211137/500000)⟩, ⟨areaIndex (2,4,8),false,(148431/250000)⟩, ⟨areaIndex (0,5,6),true,(20801/200000)⟩,
   ⟨areaIndex (7,8,9),true,(25741/200000)⟩, ⟨areaIndex (5,7,8),true,(22597/200000)⟩, ⟨areaIndex (0,6,7),false,(72697/200000)⟩,
   ⟨areaIndex (0,5,7),false,(311627/500000)⟩, ⟨areaIndex (1,4,6),true,(176771/1000000)⟩, ⟨areaIndex (1,2,6),true,(68127/250000)⟩,
   ⟨areaIndex (6,8,9),true,(3837/20000)⟩, ⟨areaIndex (2,4,6),true,(257677/500000)⟩, ⟨areaIndex (0,6,9),false,(109897/200000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[212, 32, 33, 251, 175, 273],⟨areaIndex (0,5,8),true,(216227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[213, 33, 34, 252, 255, 243, 38],⟨areaIndex (3,8,9),true,(286817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[3, 28, 248, 254, 255, 35],⟨areaIndex (2,5,7),true,(150893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,5,6, false⟩,[4, 29, 249, 255, 253, 17, 238],⟨areaIndex (5,6,7),true,(123039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,9, true⟩,[22, 237, 2, 245, 229, 225],⟨areaIndex (0,8,9),false,(369111/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,6, true⟩,[21, 238, 32, 37, 15, 255, 20],⟨areaIndex (2,6,8),true,(179349/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[8, 34, 2],⟨areaIndex (0,5,7),true,(484189/1000000)⟩⟩, .regular ⟨.polynomial 65,[13, 35, 3],⟨areaIndex (0,5,6),false,(24307/100000)⟩⟩,
   .regular ⟨.polynomial 57,[33, 276, 11],⟨areaIndex (0,8,9),true,(71231/125000)⟩⟩, .regular ⟨.polynomial 58,[17, 269, 259],⟨areaIndex (1,2,5),true,(114627/250000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 255, 34],⟨areaIndex (2,5,9),true,(398277/1000000)⟩⟩, .regular ⟨.polynomial 59,[257, 256, 14],⟨areaIndex (2,8,9),true,(62941/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(62941/200000)⟩, ⟨areaIndex (2,5,9),true,(398277/1000000)⟩, ⟨areaIndex (1,2,5),true,(114627/250000)⟩,
   ⟨areaIndex (0,8,9),true,(71231/125000)⟩, ⟨areaIndex (0,5,6),false,(24307/100000)⟩, ⟨areaIndex (0,5,7),true,(484189/1000000)⟩,
   ⟨areaIndex (2,6,8),true,(179349/1000000)⟩, ⟨areaIndex (0,8,9),false,(369111/500000)⟩, ⟨areaIndex (5,6,7),true,(123039/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(150893/1000000)⟩, ⟨areaIndex (3,8,9),true,(286817/1000000)⟩, ⟨areaIndex (0,5,8),true,(216227/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 33,[253, 10, 245],⟨areaIndex (3,5,9),true,(472817/1000000)⟩⟩, .regular ⟨.polynomial 60,[188, 33, 35, 15, 234],⟨areaIndex (0,2,6),true,(374687/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[287, 34, 237, 6, 235],⟨areaIndex (0,4,6),true,(115483/1000000)⟩⟩, .regular ⟨.polynomial 39,[190, 19, 14, 12, 21],⟨areaIndex (2,5,8),true,(178159/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[269, 257, 0, 260, 190],⟨areaIndex (4,5,8),true,(99211/1000000)⟩⟩, .regular ⟨.polynomial 10,[267, 30, 6, 31, 229],⟨areaIndex (5,6,9),true,(1441/8000)⟩⟩,
   .regular ⟨.polynomial 67,[11, 250, 286, 14, 23],⟨areaIndex (5,7,9),true,(155363/1000000)⟩⟩, .regular ⟨.polynomial 61,[287, 28, 10, 251, 30],⟨areaIndex (7,8,9),true,(32229/250000)⟩⟩,
   .regular ⟨.polynomial 68,[7, 297, 9, 218, 274, 293, 194],⟨areaIndex (0,4,9),true,(70371/125000)⟩⟩, .regular ⟨.polynomial 69,[274, 41, 35, 43, 271, 0, 242],⟨areaIndex (2,4,6),true,(10511/20000)⟩⟩,
   .regular ⟨.polynomial 62,[34, 44, 268, 42, 16, 290, 17],⟨areaIndex (2,6,7),true,(23239/200000)⟩⟩, .regular ⟨.polynomial 70,[5, 304, 43, 284, 15, 240, 244],⟨areaIndex (1,4,6),true,(94997/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,4,6),true,(94997/500000)⟩, ⟨areaIndex (2,6,7),true,(23239/200000)⟩, ⟨areaIndex (2,4,6),true,(10511/20000)⟩,
   ⟨areaIndex (0,4,9),true,(70371/125000)⟩, ⟨areaIndex (7,8,9),true,(32229/250000)⟩, ⟨areaIndex (5,7,9),true,(155363/1000000)⟩,
   ⟨areaIndex (5,6,9),true,(1441/8000)⟩, ⟨areaIndex (4,5,8),true,(99211/1000000)⟩, ⟨areaIndex (2,5,8),true,(178159/1000000)⟩,
   ⟨areaIndex (0,4,6),true,(115483/1000000)⟩, ⟨areaIndex (0,2,6),true,(374687/1000000)⟩, ⟨areaIndex (3,5,9),true,(472817/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 16,[256, 47, 292, 18, 44, 270, 24],⟨areaIndex (0,6,7),true,(262463/1000000)⟩⟩, .regular ⟨.polynomial 43,[12, 276, 14, 268, 279, 8, 199],⟨areaIndex (4,8,9),true,(28543/100000)⟩⟩,
   .regular ⟨.polynomial 18,[278, 259, 272, 39, 277, 7, 235],⟨areaIndex (4,7,8),true,(220867/1000000)⟩⟩, .regular ⟨.polynomial 45,[304, 31, 300, 273, 202, 0, 239],⟨areaIndex (0,7,8),true,(350793/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[203, 250, 12],⟨areaIndex (0,2,8),true,(573491/1000000)⟩⟩, .regular ⟨.polynomial 49,[204, 250, 18],⟨areaIndex (0,2,9),true,(213147/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[36, 5, 26],⟨areaIndex (0,5,6),false,(29719/125000)⟩⟩, .regular ⟨.polynomial 20,[33, 6, 27],⟨areaIndex (0,5,7),true,(489507/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[0, 300, 13],⟨areaIndex (0,5,9),true,(73787/100000)⟩⟩, .regular ⟨.polynomial 23,[8, 301, 265],⟨areaIndex (0,6,9),true,(448463/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[6, 302, 14],⟨areaIndex (0,8,9),true,(572709/1000000)⟩⟩, .regular ⟨.polynomial 51,[209, 248, 24],⟨areaIndex (3,5,9),false,(133129/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(133129/200000)⟩, ⟨areaIndex (0,8,9),true,(572709/1000000)⟩, ⟨areaIndex (0,6,9),true,(448463/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(73787/100000)⟩, ⟨areaIndex (0,5,7),true,(489507/1000000)⟩, ⟨areaIndex (0,5,6),false,(29719/125000)⟩,
   ⟨areaIndex (0,2,9),true,(213147/1000000)⟩, ⟨areaIndex (0,2,8),true,(573491/1000000)⟩, ⟨areaIndex (0,7,8),true,(350793/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(220867/1000000)⟩, ⟨areaIndex (4,8,9),true,(28543/100000)⟩, ⟨areaIndex (0,6,7),true,(262463/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 64,[249, 24, 34],⟨areaIndex (2,3,8),true,(2223/5000)⟩⟩, .regular ⟨.polynomial 52,[249, 247, 26],⟨areaIndex (4,5,9),false,(85939/125000)⟩⟩,
   .regular ⟨.polynomial 53,[15, 283, 270],⟨areaIndex (2,6,9),true,(60439/200000)⟩⟩, .regular ⟨.polynomial 55,[22, 277, 274],⟨areaIndex (4,5,6),true,(285211/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[23, 14, 273],⟨areaIndex (4,5,9),true,(477641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[269, 291, 43, 27, 13, 287, 45],⟨areaIndex (6,7,8),true,(133891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,0,9, true⟩,[266, 2, 44, 27, 265, 263],⟨areaIndex (0,6,9),false,(109797/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,8,9, true⟩,[49, 39, 18, 45, 8, 276, 23],⟨areaIndex (6,8,9),true,(96847/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[265, 26, 10, 46, 327, 34, 309],⟨areaIndex (1,2,6),true,(279453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,0,5, false⟩,[2, 277, 313, 20, 14, 266],⟨areaIndex (0,5,7),false,(621551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,0,6, false⟩,[3, 278, 314, 21, 3],⟨areaIndex (0,6,7),false,(72597/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[4, 279, 315, 22, 46, 282, 280],⟨areaIndex (5,7,8),true,(911/8000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(911/8000)⟩, ⟨areaIndex (0,6,7),false,(72597/200000)⟩, ⟨areaIndex (0,5,7),false,(621551/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(279453/1000000)⟩, ⟨areaIndex (6,8,9),true,(96847/500000)⟩, ⟨areaIndex (0,6,9),false,(109797/200000)⟩,
   ⟨areaIndex (6,7,8),true,(133891/1000000)⟩, ⟨areaIndex (4,5,9),true,(477641/1000000)⟩, ⟨areaIndex (4,5,6),true,(285211/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(60439/200000)⟩, ⟨areaIndex (4,5,9),false,(85939/125000)⟩, ⟨areaIndex (2,3,8),true,(2223/5000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,6), 7,5,9, true⟩,[5, 280, 316, 23, 15, 30],⟨areaIndex (5,7,9),true,(155511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,8,9, true⟩,[6, 281, 317, 24, 14, 5],⟨areaIndex (7,8,9),true,(129831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,0,5, true⟩,[268, 10, 310, 26, 330, 323],⟨areaIndex (0,5,6),true,(104051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[225, 292, 35, 14, 307, 263],⟨areaIndex (2,4,8),false,(589039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[226, 293, 36, 15, 265, 261],⟨areaIndex (2,8,9),false,(210203/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[265, 36, 37, 304, 228, 326],⟨areaIndex (0,5,8),true,(109971/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[266, 37, 38, 305, 308, 296, 41],⟨areaIndex (3,8,9),true,(36019/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[3, 28, 301, 307, 308, 39],⟨areaIndex (2,5,7),true,(38191/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,5,6, false⟩,[4, 29, 302, 308, 306, 16, 291],⟨areaIndex (5,6,7),true,(123347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,9, true⟩,[21, 290, 2, 298, 282, 278],⟨areaIndex (0,8,9),false,(184397/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,6, true⟩,[20, 291, 32, 41, 36, 308, 19],⟨areaIndex (2,6,8),true,(90849/500000)⟩⟩, .regular ⟨.polynomial 65,[8, 34, 2],⟨areaIndex (0,5,7),true,(489861/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(489861/1000000)⟩, ⟨areaIndex (2,6,8),true,(90849/500000)⟩, ⟨areaIndex (0,8,9),false,(184397/250000)⟩,
   ⟨areaIndex (5,6,7),true,(123347/1000000)⟩, ⟨areaIndex (2,5,7),true,(38191/250000)⟩, ⟨areaIndex (3,8,9),true,(36019/125000)⟩,
   ⟨areaIndex (0,5,8),true,(109971/500000)⟩, ⟨areaIndex (2,8,9),false,(210203/500000)⟩, ⟨areaIndex (2,4,8),false,(589039/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(104051/1000000)⟩, ⟨areaIndex (7,8,9),true,(129831/1000000)⟩, ⟨areaIndex (5,7,9),true,(155511/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 65,[14, 35, 3],⟨areaIndex (0,5,6),false,(235741/1000000)⟩⟩, .regular ⟨.polynomial 57,[33, 329, 11],⟨areaIndex (0,8,9),true,(71703/125000)⟩⟩,
   .regular ⟨.polynomial 58,[17, 322, 312],⟨areaIndex (1,2,5),true,(465453/1000000)⟩⟩, .regular ⟨.polynomial 31,[7, 308, 14],⟨areaIndex (2,5,9),true,(16051/40000)⟩⟩,
   .regular ⟨.polynomial 59,[310, 309, 14],⟨areaIndex (2,8,9),true,(315831/1000000)⟩⟩, .regular ⟨.polynomial 33,[306, 10, 298],⟨areaIndex (3,5,9),true,(59269/125000)⟩⟩,
   .regular ⟨.polynomial 60,[241, 32, 36, 15, 287],⟨areaIndex (0,2,6),true,(379251/1000000)⟩⟩, .regular ⟨.polynomial 66,[340, 33, 290, 6, 288],⟨areaIndex (0,4,6),true,(126747/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[324, 4, 322, 321, 242],⟨areaIndex (2,4,9),true,(27231/200000)⟩⟩, .regular ⟨.polynomial 71,[322, 311, 0, 313, 31],⟨areaIndex (2,3,4),true,(62601/500000)⟩⟩,
   .regular ⟨.polynomial 39,[245, 22, 16, 14, 24],⟨areaIndex (2,5,8),true,(36241/200000)⟩⟩, .regular ⟨.polynomial 40,[324, 312, 0, 315, 245],⟨areaIndex (4,5,8),true,(99523/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(99523/1000000)⟩, ⟨areaIndex (2,5,8),true,(36241/200000)⟩, ⟨areaIndex (2,3,4),true,(62601/500000)⟩,
   ⟨areaIndex (2,4,9),true,(27231/200000)⟩, ⟨areaIndex (0,4,6),true,(126747/1000000)⟩, ⟨areaIndex (0,2,6),true,(379251/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(59269/125000)⟩, ⟨areaIndex (2,8,9),true,(315831/1000000)⟩, ⟨areaIndex (2,5,9),true,(16051/40000)⟩,
   ⟨areaIndex (1,2,5),true,(465453/1000000)⟩, ⟨areaIndex (0,8,9),true,(71703/125000)⟩, ⟨areaIndex (0,5,6),false,(235741/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 10,[322, 31, 8, 32, 284],⟨areaIndex (5,6,9),true,(181521/1000000)⟩⟩, .regular ⟨.polynomial 67,[13, 305, 341, 16, 26],⟨areaIndex (5,7,9),true,(157109/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[342, 30, 12, 306, 31],⟨areaIndex (7,8,9),true,(64993/500000)⟩⟩, .regular ⟨.polynomial 68,[9, 352, 11, 273, 329, 348, 249],⟨areaIndex (0,4,9),true,(112947/200000)⟩⟩,
   .regular ⟨.polynomial 69,[329, 42, 36, 46, 326, 0, 297],⟨areaIndex (2,4,6),true,(531589/1000000)⟩⟩, .regular ⟨.polynomial 62,[35, 47, 323, 43, 18, 345, 19],⟨areaIndex (2,6,7),true,(59073/500000)⟩⟩,
   .regular ⟨.polynomial 70,[5, 359, 44, 339, 17, 295, 299],⟨areaIndex (1,4,6),true,(201251/1000000)⟩⟩, .regular ⟨.polynomial 16,[311, 50, 347, 20, 45, 325, 26],⟨areaIndex (0,6,7),true,(53253/200000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 331, 16, 323, 334, 8, 254],⟨areaIndex (4,8,9),true,(286431/1000000)⟩⟩, .regular ⟨.polynomial 18,[333, 314, 327, 40, 332, 7, 290],⟨areaIndex (4,7,8),true,(55657/250000)⟩⟩,
   .regular ⟨.polynomial 45,[359, 34, 355, 328, 257, 0, 294],⟨areaIndex (0,7,8),true,(11031/31250)⟩⟩, .regular ⟨.polynomial 48,[258, 305, 12],⟨areaIndex (0,2,8),true,(576537/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(576537/1000000)⟩, ⟨areaIndex (0,7,8),true,(11031/31250)⟩, ⟨areaIndex (4,7,8),true,(55657/250000)⟩,
   ⟨areaIndex (4,8,9),true,(286431/1000000)⟩, ⟨areaIndex (0,6,7),true,(53253/200000)⟩, ⟨areaIndex (1,4,6),true,(201251/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(59073/500000)⟩, ⟨areaIndex (2,4,6),true,(531589/1000000)⟩, ⟨areaIndex (0,4,9),true,(112947/200000)⟩,
   ⟨areaIndex (7,8,9),true,(64993/500000)⟩, ⟨areaIndex (5,7,9),true,(157109/1000000)⟩, ⟨areaIndex (5,6,9),true,(181521/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 49,[259, 305, 20],⟨areaIndex (0,2,9),true,(43229/200000)⟩⟩, .regular ⟨.polynomial 20,[39, 5, 28],⟨areaIndex (0,5,6),false,(231939/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[6, 354, 318],⟨areaIndex (0,6,9),true,(90453/200000)⟩⟩, .regular ⟨.polynomial 50,[4, 355, 12],⟨areaIndex (0,8,9),true,(287989/500000)⟩⟩,
   .regular ⟨.polynomial 51,[262, 301, 24],⟨areaIndex (3,5,9),false,(662647/1000000)⟩⟩, .regular ⟨.polynomial 64,[302, 24, 34],⟨areaIndex (2,3,8),true,(447061/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[302, 300, 26],⟨areaIndex (4,5,9),false,(342257/500000)⟩⟩, .regular ⟨.polynomial 53,[13, 336, 323],⟨areaIndex (2,6,9),true,(152073/500000)⟩⟩,
   .regular ⟨.polynomial 55,[20, 330, 327],⟨areaIndex (4,5,6),true,(285523/1000000)⟩⟩, .regular ⟨.polynomial 56,[21, 12, 326],⟨areaIndex (4,5,9),true,(239477/500000)⟩⟩,
   .regular ⟨.polynomial 72,[24],⟨areaIndex (2,4,5),false,(437399/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[323, 345, 44, 28, 12, 341, 47],⟨areaIndex (6,7,8),true,(67357/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(67357/500000)⟩, ⟨areaIndex (2,4,5),false,(437399/500000)⟩, ⟨areaIndex (4,5,9),true,(239477/500000)⟩,
   ⟨areaIndex (4,5,6),true,(285523/1000000)⟩, ⟨areaIndex (2,6,9),true,(152073/500000)⟩, ⟨areaIndex (4,5,9),false,(342257/500000)⟩,
   ⟨areaIndex (2,3,8),true,(447061/1000000)⟩, ⟨areaIndex (3,5,9),false,(662647/1000000)⟩, ⟨areaIndex (0,8,9),true,(287989/500000)⟩,
   ⟨areaIndex (0,6,9),true,(90453/200000)⟩, ⟨areaIndex (0,5,6),false,(231939/1000000)⟩, ⟨areaIndex (0,2,9),true,(43229/200000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 6,0,9, true⟩,[320, 3, 45, 28, 319, 317],⟨areaIndex (0,6,9),false,(274313/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,8,9, true⟩,[51, 40, 17, 46, 9, 330, 22],⟨areaIndex (6,8,9),true,(97519/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[319, 25, 11, 47, 381, 35, 363],⟨areaIndex (1,2,6),true,(142303/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,0,5, false⟩,[2, 331, 367, 19, 13, 320],⟨areaIndex (0,5,7),false,(620397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,0,6, false⟩,[3, 332, 368, 20, 3],⟨areaIndex (0,6,7),false,(181313/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,2,5, false⟩,[4, 333, 369, 21, 276, 351, 310],⟨areaIndex (2,5,7),false,(233909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,4,5, false⟩,[5, 334, 370, 22, 375, 9, 8],⟨areaIndex (4,5,7),true,(448643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[6, 335, 371, 23, 49, 338, 336],⟨areaIndex (5,7,8),true,(57259/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,8,9, true⟩,[7, 336, 372, 24, 16, 6],⟨areaIndex (7,8,9),true,(65349/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,0,5, true⟩,[323, 12, 365, 26, 385, 378],⟨areaIndex (0,5,6),true,(26021/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[280, 347, 35, 16, 36, 11],⟨areaIndex (2,4,8),false,(117063/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[281, 348, 36, 17, 320, 316],⟨areaIndex (2,8,9),false,(209533/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(209533/500000)⟩, ⟨areaIndex (2,4,8),false,(117063/200000)⟩, ⟨areaIndex (0,5,6),true,(26021/250000)⟩,
   ⟨areaIndex (7,8,9),true,(65349/500000)⟩, ⟨areaIndex (5,7,8),true,(57259/500000)⟩, ⟨areaIndex (4,5,7),true,(448643/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(233909/1000000)⟩, ⟨areaIndex (0,6,7),false,(181313/500000)⟩, ⟨areaIndex (0,5,7),false,(620397/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(142303/500000)⟩, ⟨areaIndex (6,8,9),true,(97519/500000)⟩, ⟨areaIndex (0,6,9),false,(274313/500000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[13, 36, 37, 359, 283, 381],⟨areaIndex (0,5,8),true,(55677/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[14, 37, 38, 360, 363, 351, 43],⟨areaIndex (3,8,9),true,(288929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[3, 28, 356, 362, 363, 39],⟨areaIndex (2,5,7),true,(7711/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,5,6, false⟩,[4, 29, 357, 363, 361, 18, 346],⟨areaIndex (5,6,7),true,(123589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,9, true⟩,[23, 345, 2, 353, 337, 333],⟨areaIndex (0,8,9),false,(736947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,6, true⟩,[22, 346, 32, 41, 36, 363, 21],⟨areaIndex (2,6,8),true,(91643/500000)⟩⟩,
   .regular ⟨.polynomial 65,[8, 34, 2],⟨areaIndex (0,5,7),true,(246969/500000)⟩⟩, .regular ⟨.polynomial 65,[15, 35, 3],⟨areaIndex (0,5,6),false,(230543/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[33, 384, 11],⟨areaIndex (0,8,9),true,(57669/100000)⟩⟩, .regular ⟨.polynomial 58,[18, 377, 367],⟨areaIndex (1,2,5),true,(235303/500000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 363, 44],⟨areaIndex (2,5,9),true,(404329/1000000)⟩⟩, .regular ⟨.polynomial 59,[365, 364, 14],⟨areaIndex (2,8,9),true,(158349/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(158349/500000)⟩, ⟨areaIndex (2,5,9),true,(404329/1000000)⟩, ⟨areaIndex (1,2,5),true,(235303/500000)⟩,
   ⟨areaIndex (0,8,9),true,(57669/100000)⟩, ⟨areaIndex (0,5,6),false,(230543/1000000)⟩, ⟨areaIndex (0,5,7),true,(246969/500000)⟩,
   ⟨areaIndex (2,6,8),true,(91643/500000)⟩, ⟨areaIndex (0,8,9),false,(736947/1000000)⟩, ⟨areaIndex (5,6,7),true,(123589/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(7711/50000)⟩, ⟨areaIndex (3,8,9),true,(288929/1000000)⟩, ⟨areaIndex (0,5,8),true,(55677/250000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 33,[361, 10, 353],⟨areaIndex (3,5,9),true,(474929/1000000)⟩⟩, .regular ⟨.polynomial 66,[394, 34, 344, 5, 342],⟨areaIndex (0,4,6),true,(3369/25000)⟩⟩,
   .regular ⟨.polynomial 2,[52, 3, 376, 375, 296],⟨areaIndex (2,4,9),true,(34189/250000)⟩⟩, .regular ⟨.polynomial 4,[400, 367, 396, 53, 28],⟨areaIndex (0,3,4),true,(183249/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[377, 366, 1, 368, 33],⟨areaIndex (2,3,4),true,(15729/125000)⟩⟩, .regular ⟨.polynomial 39,[300, 21, 16, 14, 25],⟨areaIndex (2,5,8),true,(36693/200000)⟩⟩,
   .regular ⟨.polynomial 40,[379, 367, 0, 370, 300],⟨areaIndex (4,5,8),true,(19951/200000)⟩⟩, .regular ⟨.polynomial 10,[377, 33, 8, 34, 32],⟨areaIndex (5,6,9),true,(36577/200000)⟩⟩,
   .regular ⟨.polynomial 67,[13, 360, 396, 16, 27],⟨areaIndex (5,7,9),true,(39593/250000)⟩⟩, .regular ⟨.polynomial 73,[381, 25, 375, 26, 27],⟨areaIndex (4,7,8),true,(223907/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[398, 32, 13, 362, 33],⟨areaIndex (7,8,9),true,(65409/500000)⟩⟩, .regular ⟨.polynomial 68,[10, 408, 12, 7, 385, 404, 305],⟨areaIndex (0,4,9),true,(8847/15625)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(8847/15625)⟩, ⟨areaIndex (7,8,9),true,(65409/500000)⟩, ⟨areaIndex (4,7,8),true,(223907/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(39593/250000)⟩, ⟨areaIndex (5,6,9),true,(36577/200000)⟩, ⟨areaIndex (4,5,8),true,(19951/200000)⟩,
   ⟨areaIndex (2,5,8),true,(36693/200000)⟩, ⟨areaIndex (2,3,4),true,(15729/125000)⟩, ⟨areaIndex (0,3,4),true,(183249/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(34189/250000)⟩, ⟨areaIndex (0,4,6),true,(3369/25000)⟩, ⟨areaIndex (3,5,9),true,(474929/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 69,[385, 45, 39, 47, 382, 0, 353],⟨areaIndex (2,4,6),true,(33513/62500)⟩⟩, .regular ⟨.polynomial 62,[37, 48, 379, 46, 19, 401, 20],⟨areaIndex (2,6,7),true,(23943/200000)⟩⟩,
   .regular ⟨.polynomial 70,[6, 415, 47, 395, 18, 351, 355],⟨areaIndex (1,4,6),true,(209339/1000000)⟩⟩, .regular ⟨.polynomial 16,[367, 51, 403, 21, 48, 381, 27],⟨areaIndex (0,6,7),true,(268989/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 387, 17, 379, 390, 9, 310],⟨areaIndex (4,8,9),true,(287153/1000000)⟩⟩, .regular ⟨.polynomial 45,[414, 33, 410, 383, 312, 7, 42],⟨areaIndex (0,7,8),true,(354751/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[313, 360, 12],⟨areaIndex (0,2,8),true,(578797/1000000)⟩⟩, .regular ⟨.polynomial 49,[314, 360, 20],⟨areaIndex (0,2,9),true,(219199/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[40, 4, 28],⟨areaIndex (0,5,6),false,(227819/1000000)⟩⟩, .regular ⟨.polynomial 23,[5, 409, 373],⟨areaIndex (0,6,9),true,(454989/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[4, 410, 11],⟨areaIndex (0,8,9),true,(578569/1000000)⟩⟩, .regular ⟨.polynomial 64,[356, 23, 33],⟨areaIndex (2,3,8),true,(89741/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(89741/200000)⟩, ⟨areaIndex (0,8,9),true,(578569/1000000)⟩, ⟨areaIndex (0,6,9),true,(454989/1000000)⟩,
   ⟨areaIndex (0,5,6),false,(227819/1000000)⟩, ⟨areaIndex (0,2,9),true,(219199/1000000)⟩, ⟨areaIndex (0,2,8),true,(578797/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(354751/1000000)⟩, ⟨areaIndex (4,8,9),true,(287153/1000000)⟩, ⟨areaIndex (0,6,7),true,(268989/1000000)⟩,
   ⟨areaIndex (1,4,6),true,(209339/1000000)⟩, ⟨areaIndex (2,6,7),true,(23943/200000)⟩, ⟨areaIndex (2,4,6),true,(33513/62500)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 52,[49, 354, 25],⟨areaIndex (4,5,9),false,(681053/1000000)⟩⟩, .regular ⟨.polynomial 53,[11, 390, 377],⟨areaIndex (2,6,9),true,(61143/200000)⟩⟩,
   .regular ⟨.polynomial 55,[19, 384, 381],⟨areaIndex (4,5,6),true,(57151/200000)⟩⟩, .regular ⟨.polynomial 56,[20, 10, 380],⟨areaIndex (4,5,9),true,(119977/250000)⟩⟩,
   .regular ⟨.polynomial 72,[23],⟨areaIndex (2,4,5),false,(109271/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,0,9, true⟩,[373, 2, 43, 27, 372, 370],⟨areaIndex (0,6,9),false,(13709/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,8,9, true⟩,[50, 38, 14, 44, 7, 383, 19],⟨areaIndex (6,8,9),true,(98037/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[372, 23, 9, 45, 434, 33, 416],⟨areaIndex (1,2,6),true,(288427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,0,5, false⟩,[2, 384, 420, 16, 11, 373],⟨areaIndex (0,5,7),false,(619573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,0,6, false⟩,[3, 385, 421, 17, 3],⟨areaIndex (0,6,7),false,(9059/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,2,5, false⟩,[4, 386, 422, 18, 329, 404, 363],⟨areaIndex (2,5,7),false,(29219/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,4,5, false⟩,[5, 387, 423, 19, 428, 8, 7],⟨areaIndex (4,5,7),true,(45023/100000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(45023/100000)⟩, ⟨areaIndex (2,5,7),false,(29219/125000)⟩, ⟨areaIndex (0,6,7),false,(9059/25000)⟩,
   ⟨areaIndex (0,5,7),false,(619573/1000000)⟩, ⟨areaIndex (1,2,6),true,(288427/1000000)⟩, ⟨areaIndex (6,8,9),true,(98037/500000)⟩,
   ⟨areaIndex (0,6,9),false,(13709/25000)⟩, ⟨areaIndex (2,4,5),false,(109271/125000)⟩, ⟨areaIndex (4,5,9),true,(119977/250000)⟩,
   ⟨areaIndex (4,5,6),true,(57151/200000)⟩, ⟨areaIndex (2,6,9),true,(61143/200000)⟩, ⟨areaIndex (4,5,9),false,(681053/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[6, 388, 424, 20, 47, 391, 389],⟨areaIndex (5,7,8),true,(57499/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,8,9, true⟩,[7, 389, 425, 21, 14, 6],⟨areaIndex (7,8,9),true,(8211/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,0,5, true⟩,[376, 11, 418, 23, 438, 431],⟨areaIndex (0,5,6),true,(104109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[333, 400, 33, 15, 34, 10],⟨areaIndex (2,4,8),false,(291129/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[334, 401, 34, 16, 373, 369],⟨areaIndex (2,8,9),false,(418073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[12, 34, 35, 412, 336, 434],⟨areaIndex (0,5,8),true,(224847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[13, 35, 36, 413, 416, 404, 41],⟨areaIndex (3,8,9),true,(28947/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[3, 33, 409, 415, 416, 37],⟨areaIndex (2,5,7),true,(155391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,5,6, false⟩,[4, 34, 410, 416, 414, 17, 399],⟨areaIndex (5,6,7),true,(123787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,6, true⟩,[20, 398, 28, 38, 32, 415, 19],⟨areaIndex (2,6,8),true,(92339/500000)⟩⟩,
   .regular ⟨.polynomial 65,[7, 30, 1],⟨areaIndex (0,5,7),true,(99377/200000)⟩⟩, .regular ⟨.polynomial 65,[14, 31, 2],⟨areaIndex (0,5,6),false,(226797/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,5,6),false,(226797/1000000)⟩, ⟨areaIndex (0,5,7),true,(99377/200000)⟩, ⟨areaIndex (2,6,8),true,(92339/500000)⟩,
   ⟨areaIndex (5,6,7),true,(123787/1000000)⟩, ⟨areaIndex (2,5,7),true,(155391/1000000)⟩, ⟨areaIndex (3,8,9),true,(28947/100000)⟩,
   ⟨areaIndex (0,5,8),true,(224847/1000000)⟩, ⟨areaIndex (2,8,9),false,(418073/1000000)⟩, ⟨areaIndex (2,4,8),false,(291129/500000)⟩,
   ⟨areaIndex (0,5,6),true,(104109/1000000)⟩, ⟨areaIndex (7,8,9),true,(8211/62500)⟩, ⟨areaIndex (5,7,8),true,(57499/500000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 57,[30, 436, 10],⟨areaIndex (0,8,9),true,(579127/1000000)⟩⟩, .regular ⟨.polynomial 58,[17, 429, 419],⟨areaIndex (1,2,5),true,(474427/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[6, 415, 41],⟨areaIndex (2,5,9),true,(406763/1000000)⟩⟩, .regular ⟨.polynomial 59,[417, 416, 13],⟨areaIndex (2,8,9),true,(4959/15625)⟩⟩,
   .regular ⟨.polynomial 33,[413, 9, 405],⟨areaIndex (3,5,9),true,(47547/100000)⟩⟩, .regular ⟨.polynomial 66,[446, 31, 396, 5, 394],⟨areaIndex (0,4,6),true,(70261/500000)⟩⟩,
   .regular ⟨.polynomial 2,[49, 3, 428, 427, 348],⟨areaIndex (2,4,9),true,(1099/8000)⟩⟩, .regular ⟨.polynomial 4,[452, 419, 448, 50, 26],⟨areaIndex (0,3,4),true,(183881/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[429, 418, 1, 420, 31],⟨areaIndex (2,3,4),true,(31639/250000)⟩⟩, .regular ⟨.polynomial 39,[352, 20, 15, 13, 24],⟨areaIndex (2,5,8),true,(46301/250000)⟩⟩,
   .regular ⟨.polynomial 40,[431, 419, 0, 422, 352],⟨areaIndex (4,5,8),true,(99933/1000000)⟩⟩, .regular ⟨.polynomial 10,[429, 31, 8, 32, 30],⟨areaIndex (5,6,9),true,(184021/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(184021/1000000)⟩, ⟨areaIndex (4,5,8),true,(99933/1000000)⟩, ⟨areaIndex (2,5,8),true,(46301/250000)⟩,
   ⟨areaIndex (2,3,4),true,(31639/250000)⟩, ⟨areaIndex (0,3,4),true,(183881/1000000)⟩, ⟨areaIndex (2,4,9),true,(1099/8000)⟩,
   ⟨areaIndex (0,4,6),true,(70261/500000)⟩, ⟨areaIndex (3,5,9),true,(47547/100000)⟩, ⟨areaIndex (2,8,9),true,(4959/15625)⟩,
   ⟨areaIndex (2,5,9),true,(406763/1000000)⟩, ⟨areaIndex (1,2,5),true,(474427/1000000)⟩, ⟨areaIndex (0,8,9),true,(579127/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 67,[13, 412, 448, 15, 26],⟨areaIndex (5,7,9),true,(31859/200000)⟩⟩, .regular ⟨.polynomial 73,[433, 24, 427, 25, 26],⟨areaIndex (4,7,8),true,(2811/12500)⟩⟩,
   .regular ⟨.polynomial 61,[450, 31, 13, 414, 32],⟨areaIndex (7,8,9),true,(131471/1000000)⟩⟩, .regular ⟨.polynomial 68,[10, 460, 12, 7, 437, 456, 357],⟨areaIndex (0,4,9),true,(283727/500000)⟩⟩,
   .regular ⟨.polynomial 69,[437, 42, 37, 44, 434, 0, 405],⟨areaIndex (2,4,6),true,(134959/250000)⟩⟩, .regular ⟨.polynomial 74,[435, 453, 20, 45, 21, 43, 406],⟨areaIndex (2,6,7),true,(30281/250000)⟩⟩,
   .regular ⟨.polynomial 70,[6, 467, 44, 447, 18, 403, 407],⟨areaIndex (1,4,6),true,(53797/250000)⟩⟩, .regular ⟨.polynomial 16,[419, 48, 455, 21, 45, 433, 26],⟨areaIndex (0,6,7),true,(135523/500000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 439, 17, 431, 442, 9, 362],⟨areaIndex (4,8,9),true,(287689/1000000)⟩⟩, .regular ⟨.polynomial 45,[466, 32, 462, 435, 364, 7, 40],⟨areaIndex (0,7,8),true,(89053/250000)⟩⟩,
   .regular ⟨.polynomial 48,[365, 412, 12],⟨areaIndex (0,2,8),true,(72567/125000)⟩⟩, .regular ⟨.polynomial 49,[366, 412, 20],⟨areaIndex (0,2,9),true,(221633/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(221633/1000000)⟩, ⟨areaIndex (0,2,8),true,(72567/125000)⟩, ⟨areaIndex (0,7,8),true,(89053/250000)⟩,
   ⟨areaIndex (4,8,9),true,(287689/1000000)⟩, ⟨areaIndex (0,6,7),true,(135523/500000)⟩, ⟨areaIndex (1,4,6),true,(53797/250000)⟩,
   ⟨areaIndex (2,6,7),true,(30281/250000)⟩, ⟨areaIndex (2,4,6),true,(134959/250000)⟩, ⟨areaIndex (0,4,9),true,(283727/500000)⟩,
   ⟨areaIndex (7,8,9),true,(131471/1000000)⟩, ⟨areaIndex (4,7,8),true,(2811/12500)⟩, ⟨areaIndex (5,7,9),true,(31859/200000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 20,[39, 4, 27],⟨areaIndex (0,5,6),false,(11237/50000)⟩⟩, .regular ⟨.polynomial 23,[5, 461, 425],⟨areaIndex (0,6,9),true,(228523/500000)⟩⟩,
   .regular ⟨.polynomial 50,[4, 462, 11],⟨areaIndex (0,8,9),true,(580683/1000000)⟩⟩, .regular ⟨.polynomial 64,[408, 23, 32],⟨areaIndex (2,3,8),true,(112481/250000)⟩⟩,
   .regular ⟨.polynomial 52,[47, 406, 25],⟨areaIndex (4,5,9),false,(677989/1000000)⟩⟩, .regular ⟨.polynomial 53,[11, 442, 429],⟨areaIndex (2,6,9),true,(76781/250000)⟩⟩,
   .regular ⟨.polynomial 55,[19, 436, 433],⟨areaIndex (4,5,6),true,(285933/1000000)⟩⟩, .regular ⟨.polynomial 56,[20, 10, 432],⟨areaIndex (4,5,9),true,(240311/500000)⟩⟩,
   .regular ⟨.polynomial 72,[23],⟨areaIndex (2,4,5),false,(218361/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,0,9, true⟩,[425, 2, 42, 27, 424, 422],⟨areaIndex (0,6,9),false,(109631/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,8,9, true⟩,[49, 37, 14, 43, 7, 435, 19],⟨areaIndex (6,8,9),true,(1969/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[424, 23, 9, 44, 486, 33, 468],⟨areaIndex (1,2,6),true,(291297/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(291297/1000000)⟩, ⟨areaIndex (6,8,9),true,(1969/10000)⟩, ⟨areaIndex (0,6,9),false,(109631/200000)⟩,
   ⟨areaIndex (2,4,5),false,(218361/250000)⟩, ⟨areaIndex (4,5,9),true,(240311/500000)⟩, ⟨areaIndex (4,5,6),true,(285933/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(76781/250000)⟩, ⟨areaIndex (4,5,9),false,(677989/1000000)⟩, ⟨areaIndex (2,3,8),true,(112481/250000)⟩,
   ⟨areaIndex (0,8,9),true,(580683/1000000)⟩, ⟨areaIndex (0,6,9),true,(228523/500000)⟩, ⟨areaIndex (0,5,6),false,(11237/50000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 6,4,5, true⟩,[425, 24, 10, 45, 428, 7],⟨areaIndex (4,5,6),false,(358583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,0,5, false⟩,[3, 437, 473, 17, 12, 426],⟨areaIndex (0,5,7),false,(618953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,0,6, false⟩,[4, 438, 474, 18, 4],⟨areaIndex (0,6,7),false,(72431/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,2,5, false⟩,[5, 439, 475, 19, 382, 457, 416],⟨areaIndex (2,5,7),false,(7301/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,4,5, false⟩,[6, 440, 476, 20, 481, 9, 8],⟨areaIndex (4,5,7),true,(451433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[7, 441, 477, 21, 47, 444, 442],⟨areaIndex (5,7,8),true,(115369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,8,9, true⟩,[8, 442, 478, 22, 15, 7],⟨areaIndex (7,8,9),true,(32981/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,0,5, true⟩,[429, 12, 471, 24, 491, 484],⟨areaIndex (0,5,6),true,(1627/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[386, 453, 34, 16, 35, 11],⟨areaIndex (2,4,8),false,(579691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[387, 454, 35, 17, 426, 422],⟨areaIndex (2,8,9),false,(104327/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[13, 35, 36, 465, 389, 487],⟨areaIndex (0,5,8),true,(226557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[14, 36, 37, 466, 469, 457, 42],⟨areaIndex (3,8,9),true,(289911/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(289911/1000000)⟩, ⟨areaIndex (0,5,8),true,(226557/1000000)⟩, ⟨areaIndex (2,8,9),false,(104327/250000)⟩,
   ⟨areaIndex (2,4,8),false,(579691/1000000)⟩, ⟨areaIndex (0,5,6),true,(1627/15625)⟩, ⟨areaIndex (7,8,9),true,(32981/250000)⟩,
   ⟨areaIndex (5,7,8),true,(115369/1000000)⟩, ⟨areaIndex (4,5,7),true,(451433/1000000)⟩, ⟨areaIndex (2,5,7),false,(7301/31250)⟩,
   ⟨areaIndex (0,6,7),false,(72431/200000)⟩, ⟨areaIndex (0,5,7),false,(618953/1000000)⟩, ⟨areaIndex (4,5,6),false,(358583/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[3, 34, 462, 468, 469, 38],⟨areaIndex (2,5,7),true,(78179/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,5,6, false⟩,[4, 35, 463, 469, 467, 18, 452],⟨areaIndex (5,6,7),true,(7747/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,0,1, false⟩,[13, 453, 456, 39, 499, 498, 497],⟨areaIndex (0,1,8),true,(58873/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,6, true⟩,[22, 452, 30, 40, 34, 469, 21],⟨areaIndex (2,6,8),true,(185853/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[8, 32, 2],⟨areaIndex (0,5,7),true,(249563/500000)⟩⟩, .regular ⟨.polynomial 65,[15, 33, 3],⟨areaIndex (0,5,6),false,(44791/200000)⟩⟩,
   .regular ⟨.polynomial 57,[32, 490, 11],⟨areaIndex (0,8,9),true,(36321/62500)⟩⟩, .regular ⟨.polynomial 58,[19, 483, 473],⟨areaIndex (1,2,5),true,(477297/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 469, 43],⟨areaIndex (2,5,9),true,(408653/1000000)⟩⟩, .regular ⟨.polynomial 59,[471, 470, 14],⟨areaIndex (2,8,9),true,(79481/250000)⟩⟩,
   .regular ⟨.polynomial 33,[467, 10, 459],⟨areaIndex (3,5,9),true,(475911/1000000)⟩⟩, .regular ⟨.polynomial 66,[500, 33, 450, 5, 448],⟨areaIndex (0,4,6),true,(28977/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(28977/200000)⟩, ⟨areaIndex (3,5,9),true,(475911/1000000)⟩, ⟨areaIndex (2,8,9),true,(79481/250000)⟩,
   ⟨areaIndex (2,5,9),true,(408653/1000000)⟩, ⟨areaIndex (1,2,5),true,(477297/1000000)⟩, ⟨areaIndex (0,8,9),true,(36321/62500)⟩,
   ⟨areaIndex (0,5,6),false,(44791/200000)⟩, ⟨areaIndex (0,5,7),true,(249563/500000)⟩, ⟨areaIndex (2,6,8),true,(185853/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(58873/500000)⟩, ⟨areaIndex (5,6,7),true,(7747/62500)⟩, ⟨areaIndex (2,5,7),true,(78179/500000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 2,[51, 3, 482, 481, 402],⟨areaIndex (2,4,9),true,(137963/1000000)⟩⟩, .regular ⟨.polynomial 4,[506, 473, 502, 52, 28],⟨areaIndex (0,3,4),true,(5769/31250)⟩⟩,
   .regular ⟨.polynomial 71,[483, 472, 1, 474, 33],⟨areaIndex (2,3,4),true,(15901/125000)⟩⟩, .regular ⟨.polynomial 39,[406, 21, 16, 14, 25],⟨areaIndex (2,5,8),true,(186589/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[485, 473, 0, 476, 406],⟨areaIndex (4,5,8),true,(4003/40000)⟩⟩, .regular ⟨.polynomial 10,[483, 33, 8, 34, 32],⟨areaIndex (5,6,9),true,(23119/125000)⟩⟩,
   .regular ⟨.polynomial 67,[13, 466, 502, 16, 27],⟨areaIndex (5,7,9),true,(40001/250000)⟩⟩, .regular ⟨.polynomial 73,[487, 25, 481, 26, 27],⟨areaIndex (4,7,8),true,(112811/500000)⟩⟩,
   .regular ⟨.polynomial 61,[504, 33, 13, 468, 34],⟨areaIndex (7,8,9),true,(132001/1000000)⟩⟩, .regular ⟨.polynomial 68,[10, 514, 12, 7, 491, 510, 411],⟨areaIndex (0,4,9),true,(568549/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[491, 44, 39, 46, 488, 0, 459],⟨areaIndex (2,4,6),true,(271317/500000)⟩⟩, .regular ⟨.polynomial 74,[489, 507, 21, 47, 22, 45, 460],⟨areaIndex (2,6,7),true,(979/8000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(979/8000)⟩, ⟨areaIndex (2,4,6),true,(271317/500000)⟩, ⟨areaIndex (0,4,9),true,(568549/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(132001/1000000)⟩, ⟨areaIndex (4,7,8),true,(112811/500000)⟩, ⟨areaIndex (5,7,9),true,(40001/250000)⟩,
   ⟨areaIndex (5,6,9),true,(23119/125000)⟩, ⟨areaIndex (4,5,8),true,(4003/40000)⟩, ⟨areaIndex (2,5,8),true,(186589/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(15901/125000)⟩, ⟨areaIndex (0,3,4),true,(5769/31250)⟩, ⟨areaIndex (2,4,9),true,(137963/1000000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 70,[6, 521, 46, 501, 18, 457, 461],⟨areaIndex (1,4,6),true,(13727/62500)⟩⟩, .regular ⟨.polynomial 16,[473, 50, 509, 21, 47, 487, 27],⟨areaIndex (0,6,7),true,(272651/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 493, 17, 485, 496, 9, 416],⟨areaIndex (4,8,9),true,(72029/250000)⟩⟩, .regular ⟨.polynomial 45,[520, 33, 516, 489, 418, 7, 42],⟨areaIndex (0,7,8),true,(357433/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[419, 466, 12],⟨areaIndex (0,2,8),true,(581921/1000000)⟩⟩, .regular ⟨.polynomial 49,[420, 466, 20],⟨areaIndex (0,2,9),true,(223523/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[40, 4, 28],⟨areaIndex (0,5,6),false,(4447/20000)⟩⟩, .regular ⟨.polynomial 23,[5, 515, 479],⟨areaIndex (0,6,9),true,(458651/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[4, 516, 11],⟨areaIndex (0,8,9),true,(291217/500000)⟩⟩, .regular ⟨.polynomial 64,[462, 23, 33],⟨areaIndex (2,3,8),true,(450913/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[49, 460, 25],⟨areaIndex (4,5,9),false,(5403/8000)⟩⟩, .regular ⟨.polynomial 53,[11, 496, 483],⟨areaIndex (2,6,9),true,(2467/8000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,6,9),true,(2467/8000)⟩, ⟨areaIndex (4,5,9),false,(5403/8000)⟩, ⟨areaIndex (2,3,8),true,(450913/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(291217/500000)⟩, ⟨areaIndex (0,6,9),true,(458651/1000000)⟩, ⟨areaIndex (0,5,6),false,(4447/20000)⟩,
   ⟨areaIndex (0,2,9),true,(223523/1000000)⟩, ⟨areaIndex (0,2,8),true,(581921/1000000)⟩, ⟨areaIndex (0,7,8),true,(357433/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(72029/250000)⟩, ⟨areaIndex (0,6,7),true,(272651/1000000)⟩, ⟨areaIndex (1,4,6),true,(13727/62500)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 55,[19, 490, 487],⟨areaIndex (4,5,6),true,(11443/40000)⟩⟩, .regular ⟨.polynomial 56,[20, 10, 486],⟨areaIndex (4,5,9),true,(481191/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[23],⟨areaIndex (2,4,5),false,(109099/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,0,9, true⟩,[479, 2, 43, 27, 478, 476],⟨areaIndex (0,6,9),false,(68499/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,8,9, true⟩,[50, 38, 14, 44, 7, 489, 19],⟨areaIndex (6,8,9),true,(7903/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[478, 23, 9, 45, 540, 33, 522],⟨areaIndex (1,2,6),true,(293491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,0,5, false⟩,[2, 490, 526, 16, 11, 479],⟨areaIndex (0,5,7),false,(61847/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,0,6, false⟩,[3, 491, 527, 17, 3],⟨areaIndex (0,6,7),false,(45249/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,2,5, false⟩,[4, 492, 528, 18, 435, 510, 469],⟨areaIndex (2,5,7),false,(3649/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,4,5, false⟩,[5, 493, 529, 19, 534, 8, 7],⟨areaIndex (4,5,7),true,(452383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[6, 494, 530, 20, 47, 497, 495],⟨areaIndex (5,7,8),true,(57833/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,8,9, true⟩,[7, 495, 531, 21, 14, 6],⟨areaIndex (7,8,9),true,(1059/8000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(1059/8000)⟩, ⟨areaIndex (5,7,8),true,(57833/500000)⟩, ⟨areaIndex (4,5,7),true,(452383/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(3649/15625)⟩, ⟨areaIndex (0,6,7),false,(45249/125000)⟩, ⟨areaIndex (0,5,7),false,(61847/100000)⟩,
   ⟨areaIndex (1,2,6),true,(293491/1000000)⟩, ⟨areaIndex (6,8,9),true,(7903/40000)⟩, ⟨areaIndex (0,6,9),false,(68499/125000)⟩,
   ⟨areaIndex (2,4,5),false,(109099/125000)⟩, ⟨areaIndex (4,5,9),true,(481191/1000000)⟩, ⟨areaIndex (4,5,6),true,(11443/40000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 6,0,5, true⟩,[482, 11, 524, 23, 544, 537],⟨areaIndex (0,5,6),true,(104143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[439, 506, 33, 15, 34, 10],⟨areaIndex (2,4,8),false,(577579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[440, 507, 34, 16, 479, 475],⟨areaIndex (2,8,9),false,(416699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[12, 5, 50, 519, 521, 509, 40],⟨areaIndex (3,7,9),true,(669/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[13, 35, 36, 519, 443, 541],⟨areaIndex (0,5,8),true,(11397/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[14, 36, 37, 520, 523, 511, 42],⟨areaIndex (3,8,9),true,(58057/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[4, 34, 516, 522, 553, 551, 51],⟨areaIndex (0,1,7),true,(112347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[5, 35, 517, 523, 524, 39],⟨areaIndex (2,5,7),true,(157153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,5,6, false⟩,[6, 36, 518, 524, 522, 19, 507],⟨areaIndex (5,6,7),true,(15511/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,6, true⟩,[22, 506, 30, 40, 34, 523, 21],⟨areaIndex (2,6,8),true,(46707/250000)⟩⟩,
   .regular ⟨.polynomial 65,[9, 32, 1],⟨areaIndex (0,5,7),true,(250441/500000)⟩⟩, .regular ⟨.polynomial 65,[16, 33, 2],⟨areaIndex (0,5,6),false,(221731/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,5,6),false,(221731/1000000)⟩, ⟨areaIndex (0,5,7),true,(250441/500000)⟩, ⟨areaIndex (2,6,8),true,(46707/250000)⟩,
   ⟨areaIndex (5,6,7),true,(15511/125000)⟩, ⟨areaIndex (2,5,7),true,(157153/1000000)⟩, ⟨areaIndex (0,1,7),true,(112347/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(58057/200000)⟩, ⟨areaIndex (0,5,8),true,(11397/50000)⟩, ⟨areaIndex (3,7,9),true,(669/5000)⟩,
   ⟨areaIndex (2,8,9),false,(416699/1000000)⟩, ⟨areaIndex (2,4,8),false,(577579/1000000)⟩, ⟨areaIndex (0,5,6),true,(104143/1000000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 75,[1, 544, 41],⟨areaIndex (0,5,9),true,(376943/500000)⟩⟩, .regular ⟨.polynomial 57,[33, 545, 13],⟨areaIndex (0,8,9),true,(72851/125000)⟩⟩,
   .regular ⟨.polynomial 58,[20, 538, 528],⟨areaIndex (1,2,5),true,(479491/1000000)⟩⟩, .regular ⟨.polynomial 31,[7, 524, 44],⟨areaIndex (2,5,9),true,(410157/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[526, 525, 16],⟨areaIndex (2,8,9),true,(2547/8000)⟩⟩, .regular ⟨.polynomial 33,[522, 11, 514],⟨areaIndex (3,5,9),true,(95257/200000)⟩⟩,
   .regular ⟨.polynomial 66,[555, 34, 505, 6, 503],⟨areaIndex (0,4,6),true,(18537/125000)⟩⟩, .regular ⟨.polynomial 2,[52, 3, 537, 536, 457],⟨areaIndex (2,4,9),true,(34617/250000)⟩⟩,
   .regular ⟨.polynomial 4,[561, 528, 557, 53, 29],⟨areaIndex (0,3,4),true,(37053/200000)⟩⟩, .regular ⟨.polynomial 71,[538, 527, 1, 529, 34],⟨areaIndex (2,3,4),true,(12777/100000)⟩⟩,
   .regular ⟨.polynomial 39,[461, 23, 17, 14, 27],⟨areaIndex (2,5,8),true,(187711/1000000)⟩⟩, .regular ⟨.polynomial 40,[540, 528, 0, 531, 461],⟨areaIndex (4,5,8),true,(10019/100000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(10019/100000)⟩, ⟨areaIndex (2,5,8),true,(187711/1000000)⟩, ⟨areaIndex (2,3,4),true,(12777/100000)⟩,
   ⟨areaIndex (0,3,4),true,(37053/200000)⟩, ⟨areaIndex (2,4,9),true,(34617/250000)⟩, ⟨areaIndex (0,4,6),true,(18537/125000)⟩,
   ⟨areaIndex (3,5,9),true,(95257/200000)⟩, ⟨areaIndex (2,8,9),true,(2547/8000)⟩, ⟨areaIndex (2,5,9),true,(410157/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(479491/1000000)⟩, ⟨areaIndex (0,8,9),true,(72851/125000)⟩, ⟨areaIndex (0,5,9),true,(376943/500000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 10,[538, 34, 8, 35, 33],⟨areaIndex (5,6,9),true,(18571/100000)⟩⟩, .regular ⟨.polynomial 67,[14, 521, 557, 16, 29],⟨areaIndex (5,7,9),true,(80281/500000)⟩⟩,
   .regular ⟨.polynomial 73,[542, 27, 536, 28, 29],⟨areaIndex (4,7,8),true,(226211/1000000)⟩⟩, .regular ⟨.polynomial 61,[559, 34, 13, 523, 35],⟨areaIndex (7,8,9),true,(132439/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[10, 569, 12, 7, 546, 565, 466],⟨areaIndex (0,4,9),true,(284739/500000)⟩⟩, .regular ⟨.polynomial 69,[546, 45, 40, 47, 543, 0, 514],⟨areaIndex (2,4,6),true,(21793/40000)⟩⟩,
   .regular ⟨.polynomial 74,[544, 562, 21, 48, 22, 46, 515],⟨areaIndex (2,6,7),true,(7711/62500)⟩⟩, .regular ⟨.polynomial 16,[527, 50, 563, 21, 47, 541, 28],⟨areaIndex (0,6,7),true,(136967/500000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 547, 16, 539, 550, 8, 470],⟨areaIndex (4,8,9),true,(72117/250000)⟩⟩, .regular ⟨.polynomial 76,[579, 7, 559, 20, 26, 15, 513],⟨areaIndex (0,3,7),true,(80479/500000)⟩⟩,
   .regular ⟨.polynomial 77,[473, 39, 26],⟨areaIndex (0,2,7),true,(232683/1000000)⟩⟩, .regular ⟨.polynomial 49,[474, 520, 19],⟨areaIndex (0,2,9),true,(225027/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(225027/1000000)⟩, ⟨areaIndex (0,2,7),true,(232683/1000000)⟩, ⟨areaIndex (0,3,7),true,(80479/500000)⟩,
   ⟨areaIndex (4,8,9),true,(72117/250000)⟩, ⟨areaIndex (0,6,7),true,(136967/500000)⟩, ⟨areaIndex (2,6,7),true,(7711/62500)⟩,
   ⟨areaIndex (2,4,6),true,(21793/40000)⟩, ⟨areaIndex (0,4,9),true,(284739/500000)⟩, ⟨areaIndex (7,8,9),true,(132439/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(226211/1000000)⟩, ⟨areaIndex (5,7,9),true,(80281/500000)⟩, ⟨areaIndex (5,6,9),true,(18571/100000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 78,[2, 568, 32],⟨areaIndex (0,3,9),true,(193879/500000)⟩⟩, .regular ⟨.polynomial 20,[42, 5, 28],⟨areaIndex (0,5,6),false,(6889/31250)⟩⟩,
   .regular ⟨.polynomial 20,[37, 6, 29],⟨areaIndex (0,5,7),true,(100433/200000)⟩⟩, .regular ⟨.polynomial 23,[7, 571, 535],⟨areaIndex (0,6,9),true,(229967/500000)⟩⟩,
   .regular ⟨.polynomial 51,[478, 517, 24],⟨areaIndex (3,5,9),false,(130753/200000)⟩⟩, .regular ⟨.polynomial 64,[518, 24, 35],⟨areaIndex (2,3,8),true,(225869/500000)⟩⟩,
   .regular ⟨.polynomial 52,[51, 516, 26],⟨areaIndex (4,5,9),false,(673219/1000000)⟩⟩, .regular ⟨.polynomial 79,[35, 552, 17],⟨areaIndex (2,5,9),true,(82143/200000)⟩⟩,
   .regular ⟨.polynomial 53,[13, 553, 540],⟨areaIndex (2,6,9),true,(4834/15625)⟩⟩, .regular ⟨.polynomial 24,[555, 554, 17],⟨areaIndex (2,8,9),true,(318439/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[22, 548, 545],⟨areaIndex (4,5,6),true,(28619/100000)⟩⟩, .regular ⟨.polynomial 56,[23, 14, 544],⟨areaIndex (4,5,9),true,(240829/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(240829/500000)⟩, ⟨areaIndex (4,5,6),true,(28619/100000)⟩, ⟨areaIndex (2,8,9),true,(318439/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(4834/15625)⟩, ⟨areaIndex (2,5,9),true,(82143/200000)⟩, ⟨areaIndex (4,5,9),false,(673219/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(225869/500000)⟩, ⟨areaIndex (3,5,9),false,(130753/200000)⟩, ⟨areaIndex (0,6,9),true,(229967/500000)⟩,
   ⟨areaIndex (0,5,7),true,(100433/200000)⟩, ⟨areaIndex (0,5,6),false,(6889/31250)⟩, ⟨areaIndex (0,3,9),true,(193879/500000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 72,[26],⟨areaIndex (2,4,5),false,(87223/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,0,9, true⟩,[537, 2, 48, 30, 536, 534],⟨areaIndex (0,6,9),false,(27393/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,0,2, false⟩,[535, 25, 10, 49, 489, 14],⟨areaIndex (0,2,6),true,(48717/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[536, 26, 11, 50, 598, 36, 580],⟨areaIndex (1,2,6),true,(369/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,3,5, true⟩,[537, 27, 12, 51, 542, 11],⟨areaIndex (3,5,6),false,(392499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,4,5, true⟩,[538, 28, 13, 52, 541, 10],⟨areaIndex (4,5,6),false,(355487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,4,5, false⟩,[4, 550, 586, 22, 591, 7, 6],⟨areaIndex (4,5,7),true,(453151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[493, 560, 32, 13, 33, 6],⟨areaIndex (2,4,8),false,(287919/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[7, 32, 33, 571, 495, 593],⟨areaIndex (0,5,8),true,(229071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[1, 30, 567, 573, 574, 34],⟨areaIndex (2,5,7),true,(157809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,6, true⟩,[15, 555, 25, 34, 28, 572, 13],⟨areaIndex (2,6,8),true,(187617/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(187617/1000000)⟩, ⟨areaIndex (2,5,7),true,(157809/1000000)⟩, ⟨areaIndex (0,5,8),true,(229071/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(287919/500000)⟩, ⟨areaIndex (4,5,7),true,(453151/1000000)⟩, ⟨areaIndex (4,5,6),false,(355487/1000000)⟩,
   ⟨areaIndex (3,5,6),false,(392499/1000000)⟩, ⟨areaIndex (1,2,6),true,(369/1250)⟩, ⟨areaIndex (0,2,6),true,(48717/125000)⟩,
   ⟨areaIndex (0,6,9),false,(27393/50000)⟩, ⟨areaIndex (2,4,5),false,(87223/100000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(347/500)⟩,
   ⟨areaIndex (0,2,6),true,(48717/125000)⟩, ⟨areaIndex (0,2,7),true,(232683/1000000)⟩, ⟨areaIndex (0,2,9),true,(225027/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(193879/500000)⟩, ⟨areaIndex (0,4,5),true,(347/500)⟩, ⟨areaIndex (0,5,6),false,(6889/31250)⟩,
   ⟨areaIndex (0,5,7),true,(100433/200000)⟩, ⟨areaIndex (0,5,8),true,(229071/1000000)⟩, ⟨areaIndex (0,6,9),true,(229967/500000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(479491/1000000)⟩, ⟨areaIndex (1,2,6),true,(369/1250)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(157809/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(187711/1000000)⟩, ⟨areaIndex (2,5,9),true,(82143/200000)⟩, ⟨areaIndex (2,6,8),true,(187617/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(4834/15625)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(318439/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,5,6),false,(392499/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(95257/200000)⟩, ⟨areaIndex (4,5,6),true,(28619/100000)⟩, ⟨areaIndex (4,5,6),false,(355487/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(453151/1000000)⟩, ⟨areaIndex (4,5,8),true,(10019/100000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  have hb7 := replayFast_sound hs hx hr hb6 steps6_checked
  have hb8 := replayFast_sound hs hx hr hb7 steps7_checked
  have hb9 := replayFast_sound hs hx hr hb8 steps8_checked
  have hb10 := replayFast_sound hs hx hr hb9 steps9_checked
  have hb11 := replayFast_sound hs hx hr hb10 steps10_checked
  have hb12 := replayFast_sound hs hx hr hb11 steps11_checked
  have hb13 := replayFast_sound hs hx hr hb12 steps12_checked
  have hb14 := replayFast_sound hs hx hr hb13 steps13_checked
  have hb15 := replayFast_sound hs hx hr hb14 steps14_checked
  have hb16 := replayFast_sound hs hx hr hb15 steps15_checked
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  have hb19 := replayFast_sound hs hx hr hb18 steps18_checked
  have hb20 := replayFast_sound hs hx hr hb19 steps19_checked
  have hb21 := replayFast_sound hs hx hr hb20 steps20_checked
  have hb22 := replayFast_sound hs hx hr hb21 steps21_checked
  have hb23 := replayFast_sound hs hx hr hb22 steps22_checked
  have hb24 := replayFast_sound hs hx hr hb23 steps23_checked
  have hb25 := replayFast_sound hs hx hr hb24 steps24_checked
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hb29 := replayFast_sound hs hx hr hb28 steps28_checked
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hb37 := replayFast_sound hs hx hr hb36 steps36_checked
  have hb38 := replayFast_sound hs hx hr hb37 steps37_checked
  have hb39 := replayFast_sound hs hx hr hb38 steps38_checked
  have hb40 := replayFast_sound hs hx hr hb39 steps39_checked
  have hb41 := replayFast_sound hs hx hr hb40 steps40_checked
  have hb42 := replayFast_sound hs hx hr hb41 steps41_checked
  have hb43 := replayFast_sound hs hx hr hb42 steps42_checked
  have hb44 := replayFast_sound hs hx hr hb43 steps43_checked
  have hsub : exported.all (state43.contains) = true := by decide +kernel
  intro e he
  exact hb44 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllpmpStage0
