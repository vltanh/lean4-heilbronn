module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmpmmmpppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmpppmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((131833/500000),(158789/250000)), ((126301/1000000),(180567/500000)), ((248693/500000),(730227/1000000)), ((710201/1000000),(907/1000)), ((304999/1000000),(686911/1000000)), ((808983/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((110271/200000),(398467/500000)), ((10523/40000),(257987/500000)), ((156391/1000000),(525483/1000000)), ((853/2000),(789953/1000000)), ((112999/125000),(1)), ((78929/200000),(587669/1000000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,7) true,
   Bracket.fact (1,2,7) true, Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true,
   Bracket.fact (3,4,7) true, Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false,
   Bracket.fact (2,5,7) false, Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true,
   Bracket.fact (1,2,8) true, Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true,
   Bracket.fact (3,4,8) true, Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false,
   Bracket.fact (2,5,8) false, Bracket.fact (2,3,8) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(237815164959/500000000000)⟩, ⟨areaIndex (3,7,9),false,(9194620359/40000000000)⟩, ⟨areaIndex (3,4,9),false,(73003196271/200000000000)⟩,
   ⟨areaIndex (2,7,9),false,(24431338327/100000000000)⟩, ⟨areaIndex (2,5,9),false,(397456166617/500000000000)⟩, ⟨areaIndex (2,5,7),false,(139046560991/250000000000)⟩,
   ⟨areaIndex (2,4,9),false,(615673875903/1000000000000)⟩, ⟨areaIndex (2,3,9),false,(25751679597/100000000000)⟩, ⟨areaIndex (2,3,5),false,(476871551/500000000)⟩,
   ⟨areaIndex (1,5,9),false,(947922182369/1000000000000)⟩, ⟨areaIndex (1,4,9),false,(80317672779/100000000000)⟩, ⟨areaIndex (1,4,5),false,(686911/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(89528810229/200000000000)⟩, ⟨areaIndex (1,3,5),false,(988254007/1000000000)⟩, ⟨areaIndex (1,3,4),false,(373393750851/500000000000)⟩,
   ⟨areaIndex (1,2,9),false,(177454294247/500000000000)⟩, ⟨areaIndex (1,2,7),false,(77902528481/250000000000)⟩, ⟨areaIndex (1,2,4),false,(301963/500000)⟩,
   ⟨areaIndex (1,2,3),false,(273880441/500000000)⟩, ⟨areaIndex (0,5,9),false,(368167/500000)⟩, ⟨areaIndex (0,5,7),false,(146702399989/250000000000)⟩,
   ⟨areaIndex (0,4,9),false,(696385535979/1000000000000)⟩, ⟨areaIndex (0,4,8),false,(84316698039/250000000000)⟩, ⟨areaIndex (0,4,5),false,(252897962137/500000000000)⟩,
   ⟨areaIndex (0,3,9),false,(102471/200000)⟩, ⟨areaIndex (0,3,5),false,(368167/500000)⟩, ⟨areaIndex (0,3,4),false,(120028254307/200000000000)⟩,
   ⟨areaIndex (0,2,9),false,(305768315509/500000000000)⟩, ⟨areaIndex (0,2,5),false,(268845483909/500000000000)⟩, ⟨areaIndex (0,2,4),false,(89850755443/125000000000)⟩,
   ⟨areaIndex (0,2,3),false,(208415957147/250000000000)⟩, ⟨areaIndex (0,1,9),false,(629158344413/1000000000000)⟩, ⟨areaIndex (0,1,5),false,(66478810689/250000000000)⟩,
   ⟨areaIndex (0,1,4),false,(142013304053/250000000000)⟩, ⟨areaIndex (0,1,3),false,(91666013887/125000000000)⟩, ⟨areaIndex (0,1,2),false,(47948402807/125000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(125760542669/1000000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(73813722987/500000000000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(119658660937/1000000000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(304999/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(368424858243/500000000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(193327365303/250000000000)⟩, ⟨areaIndex (1,3,4),true,(343386261/1000000000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(344299544761/1000000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(48576625751/100000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(36290034309/250000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,3),true,(64012763407/200000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (237815164959/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,7,9) true false
      [((1),[8, 13]), ((-1),[3, 8]), ((-1),[13]), ((-1),[9, 12]), ((1),[9]), ((1),[3, 12])] (9194620359/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (73003196271/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,7,9) false false
      [((-1),[8, 13]), ((1),[2, 13]), ((1),[9, 12]), ((-1),[2, 9])] (24431338327/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (397456166617/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (139046560991/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (615673875903/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (25751679597/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (476871551/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (947922182369/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (80317672779/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (686911/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (89528810229/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (988254007/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (373393750851/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (177454294247/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,7) true false
      [((1),[2, 9]), ((-1),[1, 9])] (77902528481/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (301963/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (273880441/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (368167/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (146702399989/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (696385535979/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,8) false false
      [((-1),[4, 11]), ((1),[0, 4]), ((1),[10]), ((-1),[0, 10])] (84316698039/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (252897962137/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (102471/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (368167/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (120028254307/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (305768315509/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (268845483909/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (89850755443/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (208415957147/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (629158344413/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (66478810689/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (142013304053/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (91666013887/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (47948402807/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (125760542669/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (73813722987/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (119658660937/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (304999/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (368424858243/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (193327365303/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (343386261/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (344299544761/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (48576625751/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (36290034309/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (64012763407/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(5,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 9 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,1,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,3,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,3,4) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,3,5,7,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,1,2,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨9,0,1,3,4⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨9,0,2,5,7⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 0 3 2 5 7 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 0 7 1 3 5 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 0 8 1 3 5 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 9 1 5 7 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 0 9 2 3 4 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 5 1 3 4 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 5 7 0 3 4 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 7 8 1 3 5 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 7 9 0 1 3 4

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,3,4,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,3,5,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,5,8,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (1,2,3,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,4,7,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,3,4,7)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,3,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (2,5,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (2,5,7,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (2,7,8,9)

def clause36 : Clause := [(relation36.index facts false).getD []]

def terms37 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms38 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((-1),[(1,3,9),(0,1,9)]), ((1156/625),[(1,3,9)]), ((-1156/625),[(0,3,9)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 9) (b := 3)
        (c := 4) (d := 0) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((1),[(5,7,8)]), ((1),[(7,8,9)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation43 : Relation := .fan (0,3,4) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (0,3,5) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (0,5,9) 8

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (1,2,3) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (2,5,7) 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 0 8 1 2 3 5

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 2 5 0 1 7 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 2 5 0 3 8 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 2 7 0 1 5 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 4 8 1 2 3 5

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,1,7,9)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (1,4,5,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (1,5,7,8)

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (2,4,5,8)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (0,5,7) 8

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .fan (2,4,5) 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨5,0,2,7,8⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (0,5,7,8)

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .affine (0,2,4,8)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 7 9 0 2 3 4

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (0,2,7,9)

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .affine (1,2,5,9)

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (2,3,5,7)

def clause69 : Clause := [(relation69.index facts true).getD []]

def terms70 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause70 : Clause := [(terms70.index facts).getD []]

theorem clause70_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause70).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms70 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms70,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation71 : Relation := .fan (0,1,4) 8

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .six 2 5 1 3 4 8

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (0,2,3,7)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (0,4,8,9)

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (2,3,5,9)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (2,4,7,9)

def clause78 : Clause := [(relation78.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   clause70_holds S hs,
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 39],⟨areaIndex (7,8,9),false,(195063/1000000)⟩⟩, .regular ⟨.polynomial 1,[76, 64, 56],⟨areaIndex (0,1,9),true,(8279/25000)⟩⟩,
   .regular ⟨.polynomial 1,[33, 65, 57],⟨areaIndex (0,1,7),false,(443159/1000000)⟩⟩, .regular ⟨.polynomial 2,[15, 62, 46],⟨areaIndex (1,7,9),false,(52329/200000)⟩⟩,
   .regular ⟨.polynomial 3,[57, 54, 49],⟨areaIndex (2,3,4),true,(152829/500000)⟩⟩, .regular ⟨.polynomial 4,[84, 76, 81, 78, 39],⟨areaIndex (0,2,5),true,(48493/500000)⟩⟩,
   .regular ⟨.polynomial 5,[85, 66, 82, 68, 40],⟨areaIndex (1,2,5),true,(33363/250000)⟩⟩, .regular ⟨.polynomial 6,[67, 62, 66, 63, 19],⟨areaIndex (1,5,7),true,(304839/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[81, 57, 2, 61, 16],⟨areaIndex (0,2,7),true,(151559/1000000)⟩⟩, .regular ⟨.polynomial 8,[71, 58, 2, 62, 17],⟨areaIndex (1,2,7),true,(94629/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[63, 57, 62, 59, 18],⟨areaIndex (2,7,9),true,(94877/1000000)⟩⟩, .regular ⟨.polynomial 10,[89, 64, 84, 70, 29],⟨areaIndex (0,3,7),true,(27363/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(27363/200000)⟩, ⟨areaIndex (2,7,9),true,(94877/1000000)⟩, ⟨areaIndex (1,2,7),true,(94629/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(151559/1000000)⟩, ⟨areaIndex (1,5,7),true,(304839/1000000)⟩, ⟨areaIndex (1,2,5),true,(33363/250000)⟩,
   ⟨areaIndex (0,2,5),true,(48493/500000)⟩, ⟨areaIndex (2,3,4),true,(152829/500000)⟩, ⟨areaIndex (1,7,9),false,(52329/200000)⟩,
   ⟨areaIndex (0,1,7),false,(443159/1000000)⟩, ⟨areaIndex (0,1,9),true,(8279/25000)⟩, ⟨areaIndex (7,8,9),false,(195063/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[72, 65, 71, 66, 30],⟨areaIndex (3,5,7),true,(128199/500000)⟩⟩, .regular ⟨.polynomial 12,[73, 57, 71, 59, 27],⟨areaIndex (3,5,9),true,(131047/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[7, 51, 70, 62, 18],⟨areaIndex (1,5,8),true,(48403/500000)⟩⟩, .regular ⟨.polynomial 14,[69, 54, 63, 2, 20],⟨areaIndex (3,5,8),true,(166081/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[64, 54, 63, 55, 21],⟨areaIndex (5,8,9),true,(65797/500000)⟩⟩, .regular ⟨.polynomial 16,[15, 61, 84, 75, 27],⟨areaIndex (0,3,9),true,(19743/125000)⟩⟩,
   .regular ⟨.polynomial 17,[82, 7, 81, 65, 45],⟨areaIndex (5,7,9),true,(74413/500000)⟩⟩, .regular ⟨.polynomial 18,[68, 89, 58, 92, 67, 7, 44],⟨areaIndex (2,7,8),true,(11387/100000)⟩⟩,
   .regular ⟨.polynomial 19,[80, 83, 6, 95, 78, 86, 29],⟨areaIndex (0,3,7),true,(89027/500000)⟩⟩, .regular ⟨.polynomial 20,[7, 95, 77, 91, 79, 86, 34],⟨areaIndex (0,8,9),true,(12987/125000)⟩⟩,
   .regular ⟨.polynomial 21,[14, 0, 61, 20, 7, 85, 41],⟨areaIndex (1,7,8),true,(19413/200000)⟩⟩, .regular ⟨.polynomial 22,[18, 86, 73, 5, 76, 90, 50],⟨areaIndex (3,4,7),true,(61431/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(61431/500000)⟩, ⟨areaIndex (1,7,8),true,(19413/200000)⟩, ⟨areaIndex (0,8,9),true,(12987/125000)⟩,
   ⟨areaIndex (0,3,7),true,(89027/500000)⟩, ⟨areaIndex (2,7,8),true,(11387/100000)⟩, ⟨areaIndex (5,7,9),true,(74413/500000)⟩,
   ⟨areaIndex (0,3,9),true,(19743/125000)⟩, ⟨areaIndex (5,8,9),true,(65797/500000)⟩, ⟨areaIndex (3,5,8),true,(166081/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(48403/500000)⟩, ⟨areaIndex (3,5,9),true,(131047/1000000)⟩, ⟨areaIndex (3,5,7),true,(128199/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[85, 73, 0, 17, 83, 75, 32],⟨areaIndex (1,4,7),true,(147383/1000000)⟩⟩, .regular ⟨.polynomial 24,[97, 64, 93, 12, 95, 67, 45],⟨areaIndex (3,4,8),true,(13531/125000)⟩⟩,
   .regular ⟨.polynomial 25,[86, 62, 12, 3, 84, 65, 35],⟨areaIndex (3,7,8),true,(5833/50000)⟩⟩, .regular ⟨.polynomial 26,[88, 90, 99, 82, 104, 70, 61],⟨areaIndex (4,7,9),true,(14289/125000)⟩⟩,
   .regular ⟨.polynomial 27,[98, 96, 2],⟨areaIndex (0,3,4),true,(36781/125000)⟩⟩, .regular ⟨.polynomial 28,[99, 94, 13],⟨areaIndex (0,3,5),true,(352081/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[95, 8, 13],⟨areaIndex (0,5,9),true,(32849/100000)⟩⟩, .regular ⟨.polynomial 30,[21, 90, 84],⟨areaIndex (1,2,3),true,(280629/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 87, 4],⟨areaIndex (1,4,9),true,(70939/200000)⟩⟩, .regular ⟨.polynomial 32,[86, 83, 9],⟨areaIndex (2,3,4),true,(154431/500000)⟩⟩,
   .regular ⟨.polynomial 33,[87, 14, 7],⟨areaIndex (2,3,8),true,(32353/100000)⟩⟩, .regular ⟨.polynomial 34,[83, 15, 74],⟨areaIndex (2,5,7),true,(29987/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(29987/100000)⟩, ⟨areaIndex (2,3,8),true,(32353/100000)⟩, ⟨areaIndex (2,3,4),true,(154431/500000)⟩,
   ⟨areaIndex (1,4,9),true,(70939/200000)⟩, ⟨areaIndex (1,2,3),true,(280629/1000000)⟩, ⟨areaIndex (0,5,9),true,(32849/100000)⟩,
   ⟨areaIndex (0,3,5),true,(352081/1000000)⟩, ⟨areaIndex (0,3,4),true,(36781/125000)⟩, ⟨areaIndex (4,7,9),true,(14289/125000)⟩,
   ⟨areaIndex (3,7,8),true,(5833/50000)⟩, ⟨areaIndex (3,4,8),true,(13531/125000)⟩, ⟨areaIndex (1,4,7),true,(147383/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[40, 25, 17],⟨areaIndex (2,5,7),false,(55121/100000)⟩⟩, .regular ⟨.polynomial 36,[17, 26, 73],⟨areaIndex (2,8,9),true,(301747/1000000)⟩⟩,
   .support 37 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [104, 1] ⟨areaIndex (0,2,5),true,(12867/100000)⟩, .regular ⟨.polynomial 38,[7],⟨areaIndex (1,2,5),true,(280629/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[86],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[74, 98, 109, 115, 23, 99, 85],⟨areaIndex (3,8,9),true,(134083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[75, 99, 110, 116, 109, 9],⟨areaIndex (4,8,9),true,(114437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,0,4, false⟩,[74, 98, 106, 118, 76, 64],⟨areaIndex (0,4,7),false,(574479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,0,5, false⟩,[75, 99, 107, 119, 76, 63],⟨areaIndex (0,5,7),false,(557957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,1,5, false⟩,[76, 100, 108, 120, 121, 54],⟨areaIndex (1,5,7),false,(653939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[77, 101, 109, 121, 7, 6, 50],⟨areaIndex (2,5,7),false,(499409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[78, 102, 110, 122, 18, 108, 91],⟨areaIndex (3,4,7),true,(159759/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(159759/1000000)⟩, ⟨areaIndex (2,5,7),false,(499409/1000000)⟩, ⟨areaIndex (1,5,7),false,(653939/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(557957/1000000)⟩, ⟨areaIndex (0,4,7),false,(574479/1000000)⟩, ⟨areaIndex (4,8,9),true,(114437/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(134083/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(280629/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(12867/100000)⟩, ⟨areaIndex (2,8,9),true,(301747/1000000)⟩, ⟨areaIndex (2,5,7),false,(55121/100000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[79, 103, 111, 123, 18, 108, 34],⟨areaIndex (3,5,7),true,(8083/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[76, 38, 112, 40, 119, 14, 7],⟨areaIndex (3,7,8),true,(138239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[77, 39, 113, 41, 19, 97],⟨areaIndex (5,7,9),true,(19563/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[77, 25, 119, 121, 72, 95],⟨areaIndex (4,8,9),false,(233073/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[77, 36, 117, 122, 131, 20, 12],⟨areaIndex (1,2,8),true,(28079/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[78, 37, 118, 123, 51, 111, 109],⟨areaIndex (1,8,9),true,(343179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[79, 38, 119, 124, 117, 97, 3],⟨areaIndex (7,8,9),true,(5051/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[76, 12, 33, 123, 82, 61],⟨areaIndex (2,8,9),false,(532773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[67, 97, 41, 113, 46, 106, 20],⟨areaIndex (2,7,8),true,(30307/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[16, 8, 21, 110, 25, 17],⟨areaIndex (1,2,7),true,(24311/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[17, 9, 22, 111, 110, 105],⟨areaIndex (2,7,9),true,(101907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[65, 31, 0, 109, 6, 116, 5],⟨areaIndex (1,7,8),true,(13959/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(13959/100000)⟩, ⟨areaIndex (2,7,9),true,(101907/1000000)⟩, ⟨areaIndex (1,2,7),true,(24311/200000)⟩,
   ⟨areaIndex (2,7,8),true,(30307/250000)⟩, ⟨areaIndex (2,8,9),false,(532773/1000000)⟩, ⟨areaIndex (7,8,9),true,(5051/50000)⟩,
   ⟨areaIndex (1,8,9),true,(343179/1000000)⟩, ⟨areaIndex (1,2,8),true,(28079/200000)⟩, ⟨areaIndex (4,8,9),false,(233073/500000)⟩,
   ⟨areaIndex (5,7,9),true,(19563/125000)⟩, ⟨areaIndex (3,7,8),true,(138239/1000000)⟩, ⟨areaIndex (3,5,7),true,(8083/31250)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[13, 99, 3, 108, 26, 106, 12],⟨areaIndex (3,4,8),true,(145629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[14, 100, 4, 109, 115, 12],⟨areaIndex (3,5,8),true,(185383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[15, 101, 5, 110, 109, 11],⟨areaIndex (5,8,9),true,(7919/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[67, 12, 4, 27, 142, 139, 61],⟨areaIndex (0,1,7),true,(91421/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[68, 1, 26, 112, 143, 140, 62],⟨areaIndex (0,1,8),true,(120863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[9, 10, 6, 8, 112, 2],⟨areaIndex (5,7,9),true,(40471/250000)⟩⟩,
   .support 40 ⟨areaIndex (1,3,9), areaIndex (0,1,9), areaIndex (0,3,9), (1156/625)⟩ [124, 97] ⟨areaIndex (0,3,9),true,(36819/200000)⟩, .regular ⟨.polynomial 41,[106, 12],⟨areaIndex (1,5,9),true,(70087/100000)⟩⟩,
   .regular ⟨.polynomial 42,[18, 107],⟨areaIndex (2,3,5),true,(738089/1000000)⟩⟩, .regular ⟨.polynomial 0,[108, 14],⟨areaIndex (2,5,9),true,(70087/100000)⟩⟩,
   .regular ⟨.polynomial 1,[6, 133, 125],⟨areaIndex (0,1,9),true,(184421/500000)⟩⟩, .regular ⟨.polynomial 43,[141, 139, 10],⟨areaIndex (0,3,4),true,(331629/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(331629/1000000)⟩, ⟨areaIndex (0,1,9),true,(184421/500000)⟩, ⟨areaIndex (2,5,9),true,(70087/100000)⟩,
   ⟨areaIndex (2,3,5),true,(738089/1000000)⟩, ⟨areaIndex (1,5,9),true,(70087/100000)⟩, ⟨areaIndex (0,3,9),true,(36819/200000)⟩,
   ⟨areaIndex (5,7,9),true,(40471/250000)⟩, ⟨areaIndex (0,1,8),true,(120863/1000000)⟩, ⟨areaIndex (0,1,7),true,(91421/500000)⟩,
   ⟨areaIndex (5,8,9),true,(7919/50000)⟩, ⟨areaIndex (3,5,8),true,(185383/1000000)⟩, ⟨areaIndex (3,4,8),true,(145629/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 44,[142, 137, 10],⟨areaIndex (0,3,5),true,(371383/1000000)⟩⟩, .regular ⟨.polynomial 45,[138, 51, 10],⟨areaIndex (0,5,9),true,(88819/250000)⟩⟩,
   .regular ⟨.polynomial 46,[16, 133, 127],⟨areaIndex (1,2,3),true,(61511/200000)⟩⟩, .regular ⟨.polynomial 3,[128, 125, 27],⟨areaIndex (2,3,4),true,(345759/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[124, 19, 115],⟨areaIndex (2,5,7),true,(76807/250000)⟩⟩, .regular ⟨.polynomial 8,[2, 0, 37, 130, 36],⟨areaIndex (1,2,7),true,(16619/125000)⟩⟩,
   .regular ⟨.polynomial 9,[131, 8, 130, 1, 37],⟨areaIndex (2,7,9),true,(51683/500000)⟩⟩, .regular ⟨.polynomial 48,[155, 10, 6, 39, 92],⟨areaIndex (0,2,5),true,(174917/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[40, 17, 12, 128, 84],⟨areaIndex (1,5,8),true,(13791/100000)⟩⟩, .regular ⟨.polynomial 14,[12, 120, 129, 32, 34],⟨areaIndex (3,5,8),true,(185613/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[130, 16, 12, 121, 35],⟨areaIndex (5,8,9),true,(80331/500000)⟩⟩, .regular ⟨.polynomial 18,[6, 153, 122, 156, 131, 62, 108],⟨areaIndex (2,7,8),true,(30661/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(30661/250000)⟩, ⟨areaIndex (5,8,9),true,(80331/500000)⟩, ⟨areaIndex (3,5,8),true,(185613/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(13791/100000)⟩, ⟨areaIndex (0,2,5),true,(174917/1000000)⟩, ⟨areaIndex (2,7,9),true,(51683/500000)⟩,
   ⟨areaIndex (1,2,7),true,(16619/125000)⟩, ⟨areaIndex (2,5,7),true,(76807/250000)⟩, ⟨areaIndex (2,3,4),true,(345759/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(61511/200000)⟩, ⟨areaIndex (0,5,9),true,(88819/250000)⟩, ⟨areaIndex (0,3,5),true,(371383/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 49,[9, 149, 15, 19, 44, 154, 97],⟨areaIndex (0,2,8),true,(145619/1000000)⟩⟩, .regular ⟨.polynomial 50,[140, 5, 148, 45, 14, 8, 89],⟨areaIndex (0,1,7),true,(3917/20000)⟩⟩,
   .regular ⟨.polynomial 51,[156, 16, 44, 6, 19, 134, 45],⟨areaIndex (0,8,9),true,(58299/500000)⟩⟩, .regular ⟨.polynomial 52,[163, 8, 13, 9, 16, 10, 96],⟨areaIndex (0,2,7),true,(35903/200000)⟩⟩,
   .regular ⟨.polynomial 53,[13, 129, 19, 145, 48, 27, 101],⟨areaIndex (2,4,8),true,(69877/500000)⟩⟩, .regular ⟨.polynomial 54,[3, 152, 144],⟨areaIndex (0,1,9),true,(7637/20000)⟩⟩,
   .regular ⟨.polynomial 28,[160, 155, 8],⟨areaIndex (0,3,5),true,(371613/1000000)⟩⟩, .regular ⟨.polynomial 29,[156, 4, 8],⟨areaIndex (0,5,9),true,(18513/50000)⟩⟩,
   .regular ⟨.polynomial 30,[14, 151, 145],⟨areaIndex (1,2,3),true,(39869/125000)⟩⟩, .regular ⟨.polynomial 55,[150, 12, 134],⟨areaIndex (1,4,5),true,(32391/100000)⟩⟩,
   .regular ⟨.polynomial 56,[13, 34, 133],⟨areaIndex (1,5,7),true,(741/2000)⟩⟩, .regular ⟨.polynomial 33,[148, 11, 45],⟨areaIndex (2,3,8),true,(353883/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(353883/1000000)⟩, ⟨areaIndex (1,5,7),true,(741/2000)⟩, ⟨areaIndex (1,4,5),true,(32391/100000)⟩,
   ⟨areaIndex (1,2,3),true,(39869/125000)⟩, ⟨areaIndex (0,5,9),true,(18513/50000)⟩, ⟨areaIndex (0,3,5),true,(371613/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(7637/20000)⟩, ⟨areaIndex (2,4,8),true,(69877/500000)⟩, ⟨areaIndex (0,2,7),true,(35903/200000)⟩,
   ⟨areaIndex (0,8,9),true,(58299/500000)⟩, ⟨areaIndex (0,1,7),true,(3917/20000)⟩, ⟨areaIndex (0,2,8),true,(145619/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 57,[7, 144, 137],⟨areaIndex (2,4,5),true,(162877/500000)⟩⟩, .regular ⟨.polynomial 34,[145, 13, 136],⟨areaIndex (2,5,7),true,(77161/250000)⟩⟩,
   .regular ⟨.polynomial 36,[14, 19, 43],⟨areaIndex (2,8,9),true,(32703/100000)⟩⟩, .regular ⟨.polynomial 38,[6],⟨areaIndex (1,2,5),true,(39869/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[133, 157, 168, 35, 33, 158, 144],⟨areaIndex (3,8,9),true,(27673/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[132, 156, 164, 15, 21, 1, 105],⟨areaIndex (2,5,7),false,(121727/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[129, 23, 165, 14, 30, 26, 146],⟨areaIndex (3,4,7),true,(171773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[130, 24, 166, 15, 12, 34, 89],⟨areaIndex (3,5,7),true,(10561/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[131, 25, 167, 16, 174, 8, 3],⟨areaIndex (3,7,8),true,(14599/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[132, 26, 168, 17, 13, 35],⟨areaIndex (5,7,9),true,(169169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[131, 24, 171, 176, 20, 165, 11],⟨areaIndex (1,7,8),true,(76987/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[132, 25, 172, 177, 170, 150, 1],⟨areaIndex (7,8,9),true,(5131/50000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(5131/50000)⟩, ⟨areaIndex (1,7,8),true,(76987/500000)⟩, ⟨areaIndex (5,7,9),true,(169169/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(14599/100000)⟩, ⟨areaIndex (3,5,7),true,(10561/40000)⟩, ⟨areaIndex (3,4,7),true,(171773/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(121727/250000)⟩, ⟨areaIndex (3,8,9),true,(27673/200000)⟩, ⟨areaIndex (1,2,5),true,(39869/125000)⟩,
   ⟨areaIndex (2,8,9),true,(32703/100000)⟩, ⟨areaIndex (2,5,7),true,(77161/250000)⟩, ⟨areaIndex (2,4,5),true,(162877/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[126, 161, 167, 30, 43, 23, 178],⟨areaIndex (0,7,8),true,(13333/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[127, 162, 168, 31, 15, 12, 155],⟨areaIndex (4,5,7),true,(171721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[121, 151, 29, 167, 17, 34, 41],⟨areaIndex (2,3,8),true,(9527/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[122, 152, 30, 168, 33, 161, 13],⟨areaIndex (2,7,8),true,(31901/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[71, 8, 14, 165, 19, 12],⟨areaIndex (1,2,7),true,(3531/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[72, 9, 15, 166, 165, 43],⟨areaIndex (2,7,9),true,(103511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[12, 153, 2, 162, 38, 160, 11],⟨areaIndex (3,4,8),true,(156323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[13, 154, 3, 163, 18, 5],⟨areaIndex (4,5,8),true,(47509/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[14, 155, 4, 164, 46, 10],⟨areaIndex (5,8,9),true,(83089/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[121, 11, 3, 19, 196, 193, 27],⟨areaIndex (0,1,7),true,(205153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[122, 1, 19, 166, 197, 194, 28],⟨areaIndex (0,1,8),true,(126793/1000000)⟩⟩, .regular ⟨.polynomial 41,[158, 11],⟨areaIndex (1,5,9),true,(70247/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(70247/100000)⟩, ⟨areaIndex (0,1,8),true,(126793/1000000)⟩, ⟨areaIndex (0,1,7),true,(205153/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(83089/500000)⟩, ⟨areaIndex (4,5,8),true,(47509/500000)⟩, ⟨areaIndex (3,4,8),true,(156323/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(103511/1000000)⟩, ⟨areaIndex (1,2,7),true,(3531/25000)⟩, ⟨areaIndex (2,7,8),true,(31901/250000)⟩,
   ⟨areaIndex (2,3,8),true,(9527/25000)⟩, ⟨areaIndex (4,5,7),true,(171721/1000000)⟩, ⟨areaIndex (0,7,8),true,(13333/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 42,[15, 159],⟨areaIndex (2,3,5),true,(9323/12500)⟩⟩, .regular ⟨.polynomial 0,[160, 13],⟨areaIndex (2,5,9),true,(70247/100000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 185, 177],⟨areaIndex (0,1,9),true,(391153/1000000)⟩⟩, .regular ⟨.polynomial 43,[193, 191, 8],⟨areaIndex (0,3,4),true,(342323/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[189, 15, 163],⟨areaIndex (0,5,7),true,(36583/125000)⟩⟩, .regular ⟨.polynomial 45,[190, 38, 8],⟨areaIndex (0,5,9),true,(11743/31250)⟩⟩,
   .regular ⟨.polynomial 46,[13, 185, 179],⟨areaIndex (1,2,3),true,(8181/25000)⟩⟩, .regular ⟨.polynomial 3,[180, 177, 24],⟨areaIndex (2,3,4),true,(357773/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[39, 176, 12],⟨areaIndex (2,4,5),true,(81943/250000)⟩⟩, .regular ⟨.polynomial 47,[177, 17, 168],⟨areaIndex (2,5,7),true,(78401/250000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 0, 30, 183, 89],⟨areaIndex (1,2,7),true,(2917/20000)⟩⟩, .regular ⟨.polynomial 9,[184, 9, 183, 1, 90],⟨areaIndex (2,7,9),true,(104183/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(104183/1000000)⟩, ⟨areaIndex (1,2,7),true,(2917/20000)⟩, ⟨areaIndex (2,5,7),true,(78401/250000)⟩,
   ⟨areaIndex (2,4,5),true,(81943/250000)⟩, ⟨areaIndex (2,3,4),true,(357773/1000000)⟩, ⟨areaIndex (1,2,3),true,(8181/25000)⟩,
   ⟨areaIndex (0,5,9),true,(11743/31250)⟩, ⟨areaIndex (0,5,7),true,(36583/125000)⟩, ⟨areaIndex (0,3,4),true,(342323/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(391153/1000000)⟩, ⟨areaIndex (2,5,9),true,(70247/100000)⟩, ⟨areaIndex (2,3,5),true,(9323/12500)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 60,[208, 10, 6, 32, 141],⟨areaIndex (0,2,5),true,(97679/500000)⟩⟩, .regular ⟨.polynomial 61,[0, 172, 8, 181, 31],⟨areaIndex (0,5,8),true,(23303/250000)⟩⟩,
   .regular ⟨.polynomial 13,[34, 17, 14, 182, 138],⟨areaIndex (1,5,8),true,(74431/500000)⟩⟩, .regular ⟨.polynomial 14,[14, 174, 183, 31, 33],⟨areaIndex (3,5,8),true,(38577/200000)⟩⟩,
   .regular ⟨.polynomial 62,[7, 175, 184, 26, 34],⟨areaIndex (4,5,8),true,(95403/1000000)⟩⟩, .regular ⟨.polynomial 15,[185, 31, 15, 176, 35],⟨areaIndex (5,8,9),true,(41621/250000)⟩⟩,
   .regular ⟨.polynomial 49,[11, 4, 17, 19, 38, 208, 151],⟨areaIndex (0,2,8),true,(156571/1000000)⟩⟩, .regular ⟨.polynomial 50,[194, 6, 202, 39, 16, 9, 143],⟨areaIndex (0,1,7),true,(107243/500000)⟩⟩,
   .regular ⟨.polynomial 51,[210, 18, 39, 7, 73, 188, 99],⟨areaIndex (0,8,9),true,(120707/1000000)⟩⟩, .regular ⟨.polynomial 52,[217, 9, 15, 10, 18, 11, 150],⟨areaIndex (0,2,7),true,(39489/200000)⟩⟩,
   .regular ⟨.polynomial 53,[15, 5, 21, 199, 42, 27, 155],⟨areaIndex (2,4,8),true,(15223/100000)⟩⟩, .regular ⟨.polynomial 54,[3, 206, 198],⟨areaIndex (0,1,9),true,(200243/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(200243/500000)⟩, ⟨areaIndex (2,4,8),true,(15223/100000)⟩, ⟨areaIndex (0,2,7),true,(39489/200000)⟩,
   ⟨areaIndex (0,8,9),true,(120707/1000000)⟩, ⟨areaIndex (0,1,7),true,(107243/500000)⟩, ⟨areaIndex (0,2,8),true,(156571/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(41621/250000)⟩, ⟨areaIndex (4,5,8),true,(95403/1000000)⟩, ⟨areaIndex (3,5,8),true,(38577/200000)⟩,
   ⟨areaIndex (1,5,8),true,(74431/500000)⟩, ⟨areaIndex (0,5,8),true,(23303/250000)⟩, ⟨areaIndex (0,2,5),true,(97679/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 28,[214, 10, 8],⟨areaIndex (0,3,5),true,(379097/1000000)⟩⟩, .regular ⟨.polynomial 63,[11, 36, 184],⟨areaIndex (0,5,7),true,(73219/250000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 5, 8],⟨areaIndex (0,5,9),true,(380403/1000000)⟩⟩, .regular ⟨.polynomial 30,[16, 206, 200],⟨areaIndex (1,2,3),true,(6637/20000)⟩⟩,
   .regular ⟨.polynomial 55,[205, 13, 11],⟨areaIndex (1,4,5),true,(67453/200000)⟩⟩, .regular ⟨.polynomial 56,[14, 42, 188],⟨areaIndex (1,5,7),true,(98959/250000)⟩⟩,
   .regular ⟨.polynomial 57,[7, 198, 13],⟨areaIndex (2,4,5),true,(340633/1000000)⟩⟩, .regular ⟨.polynomial 36,[39, 19, 43],⟨areaIndex (2,8,9),true,(334407/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[4],⟨areaIndex (1,2,5),true,(6637/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[184, 208, 216, 13, 20, 0, 157],⟨areaIndex (2,5,7),false,(24099/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[181, 22, 217, 12, 30, 26, 198],⟨areaIndex (3,4,7),true,(8787/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[182, 23, 218, 13, 10, 34, 141],⟨areaIndex (3,5,7),true,(667/2500)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(667/2500)⟩, ⟨areaIndex (3,4,7),true,(8787/50000)⟩, ⟨areaIndex (2,5,7),false,(24099/50000)⟩,
   ⟨areaIndex (1,2,5),true,(6637/20000)⟩, ⟨areaIndex (2,8,9),true,(334407/1000000)⟩, ⟨areaIndex (2,4,5),true,(340633/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(98959/250000)⟩, ⟨areaIndex (1,4,5),true,(67453/200000)⟩, ⟨areaIndex (1,2,3),true,(6637/20000)⟩,
   ⟨areaIndex (0,5,9),true,(380403/1000000)⟩, ⟨areaIndex (0,5,7),true,(73219/250000)⟩, ⟨areaIndex (0,3,5),true,(379097/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[183, 24, 219, 14, 226, 45, 55],⟨areaIndex (3,7,8),true,(4733/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[184, 25, 220, 15, 10, 35],⟨areaIndex (5,7,9),true,(34327/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[183, 22, 24, 228, 18, 217, 8],⟨areaIndex (1,7,8),true,(2548/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[184, 23, 25, 229, 222, 202, 1],⟨areaIndex (7,8,9),true,(102931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[178, 213, 219, 29, 41, 21, 230],⟨areaIndex (0,7,8),true,(10953/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[179, 214, 220, 30, 12, 10, 207],⟨areaIndex (4,5,7),true,(35303/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[173, 25, 27, 219, 14, 34, 41],⟨areaIndex (2,3,8),true,(393517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[174, 26, 28, 220, 32, 213, 33],⟨areaIndex (2,7,8),true,(130207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[123, 8, 34, 217, 16, 11],⟨areaIndex (1,2,7),true,(74383/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[11, 204, 1, 213, 32, 19],⟨areaIndex (0,5,8),true,(47103/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[12, 205, 2, 214, 38, 212, 11],⟨areaIndex (3,4,8),true,(80027/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[13, 206, 3, 215, 16, 5],⟨areaIndex (4,5,8),true,(19957/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(19957/200000)⟩, ⟨areaIndex (3,4,8),true,(80027/500000)⟩, ⟨areaIndex (0,5,8),true,(47103/500000)⟩,
   ⟨areaIndex (1,2,7),true,(74383/500000)⟩, ⟨areaIndex (2,7,8),true,(130207/1000000)⟩, ⟨areaIndex (2,3,8),true,(393517/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(35303/200000)⟩, ⟨areaIndex (0,7,8),true,(10953/100000)⟩, ⟨areaIndex (7,8,9),true,(102931/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(2548/15625)⟩, ⟨areaIndex (5,7,9),true,(34327/200000)⟩, ⟨areaIndex (3,7,8),true,(4733/31250)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[14, 207, 4, 216, 46, 10],⟨areaIndex (5,8,9),true,(84331/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[173, 0, 17, 217, 248, 245, 25],⟨areaIndex (0,1,8),true,(64487/500000)⟩⟩,
   .regular ⟨.polynomial 41,[209, 10],⟨areaIndex (1,5,9),true,(702781/1000000)⟩⟩, .regular ⟨.polynomial 42,[14, 210],⟨areaIndex (2,3,5),true,(375653/500000)⟩⟩,
   .regular ⟨.polynomial 0,[211, 12],⟨areaIndex (2,5,9),true,(702781/1000000)⟩⟩, .regular ⟨.polynomial 43,[243, 241, 6],⟨areaIndex (0,3,4),true,(173027/500000)⟩⟩,
   .regular ⟨.polynomial 58,[8, 13, 213],⟨areaIndex (0,5,7),true,(9273/31250)⟩⟩, .regular ⟨.polynomial 45,[9, 34, 6],⟨areaIndex (0,5,9),true,(15343/40000)⟩⟩,
   .regular ⟨.polynomial 46,[11, 235, 229],⟨areaIndex (1,2,3),true,(167383/500000)⟩⟩, .regular ⟨.polynomial 3,[230, 227, 22],⟨areaIndex (2,3,4),true,(18087/50000)⟩⟩,
   .regular ⟨.polynomial 59,[35, 226, 10],⟨areaIndex (2,4,5),true,(69003/200000)⟩⟩, .regular ⟨.polynomial 47,[227, 15, 218],⟨areaIndex (2,5,7),true,(316207/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(316207/1000000)⟩, ⟨areaIndex (2,4,5),true,(69003/200000)⟩, ⟨areaIndex (2,3,4),true,(18087/50000)⟩,
   ⟨areaIndex (1,2,3),true,(167383/500000)⟩, ⟨areaIndex (0,5,9),true,(15343/40000)⟩, ⟨areaIndex (0,5,7),true,(9273/31250)⟩,
   ⟨areaIndex (0,3,4),true,(173027/500000)⟩, ⟨areaIndex (2,5,9),true,(702781/1000000)⟩, ⟨areaIndex (2,3,5),true,(375653/500000)⟩,
   ⟨areaIndex (1,5,9),true,(702781/1000000)⟩, ⟨areaIndex (0,1,8),true,(64487/500000)⟩, ⟨areaIndex (5,8,9),true,(84331/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 8,[3, 0, 27, 233, 139],⟨areaIndex (1,2,7),true,(30147/200000)⟩⟩, .regular ⟨.polynomial 9,[234, 8, 233, 1, 140],⟨areaIndex (2,7,9),true,(52241/500000)⟩⟩,
   .regular ⟨.polynomial 60,[258, 9, 6, 29, 191],⟨areaIndex (0,2,5),true,(203231/1000000)⟩⟩, .regular ⟨.polynomial 61,[0, 222, 8, 231, 29],⟨areaIndex (0,5,8),true,(9647/100000)⟩⟩,
   .regular ⟨.polynomial 13,[31, 15, 13, 232, 188],⟨areaIndex (1,5,8),true,(19079/125000)⟩⟩, .regular ⟨.polynomial 14,[13, 224, 233, 29, 31],⟨areaIndex (3,5,8),true,(196447/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[7, 225, 234, 24, 32],⟨areaIndex (4,5,8),true,(100631/1000000)⟩⟩, .regular ⟨.polynomial 15,[235, 29, 14, 226, 33],⟨areaIndex (5,8,9),true,(84361/500000)⟩⟩,
   .regular ⟨.polynomial 49,[11, 4, 16, 18, 35, 258, 201],⟨areaIndex (0,2,8),true,(80979/500000)⟩⟩, .regular ⟨.polynomial 50,[244, 6, 252, 36, 45, 9, 193],⟨areaIndex (0,1,7),true,(22191/100000)⟩⟩,
   .regular ⟨.polynomial 51,[260, 17, 89, 7, 123, 238, 149],⟨areaIndex (0,8,9),true,(121939/1000000)⟩⟩, .regular ⟨.polynomial 52,[267, 9, 15, 10, 47, 11, 200],⟨areaIndex (0,2,7),true,(204839/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(204839/1000000)⟩, ⟨areaIndex (0,8,9),true,(121939/1000000)⟩, ⟨areaIndex (0,1,7),true,(22191/100000)⟩,
   ⟨areaIndex (0,2,8),true,(80979/500000)⟩, ⟨areaIndex (5,8,9),true,(84361/500000)⟩, ⟨areaIndex (4,5,8),true,(100631/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(196447/1000000)⟩, ⟨areaIndex (1,5,8),true,(19079/125000)⟩, ⟨areaIndex (0,5,8),true,(9647/100000)⟩,
   ⟨areaIndex (0,2,5),true,(203231/1000000)⟩, ⟨areaIndex (2,7,9),true,(52241/500000)⟩, ⟨areaIndex (1,2,7),true,(30147/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 53,[15, 5, 20, 249, 39, 25, 205],⟨areaIndex (2,4,8),true,(31707/200000)⟩⟩, .regular ⟨.polynomial 54,[3, 256, 248],⟨areaIndex (0,1,9),true,(40791/100000)⟩⟩,
   .regular ⟨.polynomial 28,[264, 10, 8],⟨areaIndex (0,3,5),true,(385917/1000000)⟩⟩, .regular ⟨.polynomial 63,[11, 34, 234],⟨areaIndex (0,5,7),true,(299/1000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 5, 8],⟨areaIndex (0,5,9),true,(387131/1000000)⟩⟩, .regular ⟨.polynomial 30,[16, 256, 250],⟨areaIndex (1,2,3),true,(67347/200000)⟩⟩,
   .regular ⟨.polynomial 55,[255, 13, 11],⟨areaIndex (1,4,5),true,(346263/1000000)⟩⟩, .regular ⟨.polynomial 56,[14, 40, 238],⟨areaIndex (1,5,7),true,(6386/15625)⟩⟩,
   .regular ⟨.polynomial 57,[7, 248, 13],⟨areaIndex (2,4,5),true,(176083/500000)⟩⟩, .regular ⟨.polynomial 36,[37, 19, 41],⟨areaIndex (2,8,9),true,(16881/50000)⟩⟩,
   .regular ⟨.polynomial 38,[4],⟨areaIndex (1,2,5),true,(67347/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[234, 258, 266, 13, 20, 0, 207],⟨areaIndex (2,5,7),false,(96019/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(96019/200000)⟩, ⟨areaIndex (1,2,5),true,(67347/200000)⟩, ⟨areaIndex (2,8,9),true,(16881/50000)⟩,
   ⟨areaIndex (2,4,5),true,(176083/500000)⟩, ⟨areaIndex (1,5,7),true,(6386/15625)⟩, ⟨areaIndex (1,4,5),true,(346263/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(67347/200000)⟩, ⟨areaIndex (0,5,9),true,(387131/1000000)⟩, ⟨areaIndex (0,5,7),true,(299/1000)⟩,
   ⟨areaIndex (0,3,5),true,(385917/1000000)⟩, ⟨areaIndex (0,1,9),true,(40791/100000)⟩, ⟨areaIndex (2,4,8),true,(31707/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[231, 22, 267, 12, 30, 26, 248],⟨areaIndex (3,4,7),true,(177103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[232, 23, 268, 13, 10, 33, 191],⟨areaIndex (3,5,7),true,(134459/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[233, 24, 269, 14, 276, 43, 105],⟨areaIndex (3,7,8),true,(19237/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[234, 25, 270, 15, 10, 34],⟨areaIndex (5,7,9),true,(86509/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[233, 22, 24, 278, 18, 267, 8],⟨areaIndex (1,7,8),true,(33453/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[234, 23, 25, 279, 272, 252, 1],⟨areaIndex (7,8,9),true,(51553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[228, 263, 269, 29, 40, 21, 280],⟨areaIndex (0,7,8),true,(22163/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[229, 264, 270, 30, 12, 10, 257],⟨areaIndex (4,5,7),true,(180001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[223, 25, 27, 269, 14, 34, 40],⟨areaIndex (2,3,8),true,(398419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[224, 26, 28, 270, 32, 263, 33],⟨areaIndex (2,7,8),true,(131677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[173, 8, 34, 267, 16, 11],⟨areaIndex (1,2,7),true,(151923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[11, 254, 1, 263, 32, 19],⟨areaIndex (0,5,8),true,(12161/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(12161/125000)⟩, ⟨areaIndex (1,2,7),true,(151923/1000000)⟩, ⟨areaIndex (2,7,8),true,(131677/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(398419/1000000)⟩, ⟨areaIndex (4,5,7),true,(180001/1000000)⟩, ⟨areaIndex (0,7,8),true,(22163/200000)⟩,
   ⟨areaIndex (7,8,9),true,(51553/500000)⟩, ⟨areaIndex (1,7,8),true,(33453/200000)⟩, ⟨areaIndex (5,7,9),true,(86509/500000)⟩,
   ⟨areaIndex (3,7,8),true,(19237/125000)⟩, ⟨areaIndex (3,5,7),true,(134459/500000)⟩, ⟨areaIndex (3,4,7),true,(177103/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[12, 255, 2, 264, 38, 262, 11],⟨areaIndex (3,4,8),true,(161349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[13, 256, 3, 265, 16, 5],⟨areaIndex (4,5,8),true,(51543/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[14, 257, 4, 266, 45, 10],⟨areaIndex (5,8,9),true,(42413/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[223, 0, 17, 267, 298, 295, 25],⟨areaIndex (0,1,8),true,(64921/500000)⟩⟩,
   .regular ⟨.polynomial 41,[259, 10],⟨areaIndex (1,5,9),true,(175739/250000)⟩⟩, .regular ⟨.polynomial 42,[14, 260],⟨areaIndex (2,3,5),true,(376873/500000)⟩⟩,
   .regular ⟨.polynomial 0,[261, 12],⟨areaIndex (2,5,9),true,(175739/250000)⟩⟩, .regular ⟨.polynomial 43,[293, 291, 6],⟨areaIndex (0,3,4),true,(347349/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[8, 13, 263],⟨areaIndex (0,5,7),true,(301103/1000000)⟩⟩, .regular ⟨.polynomial 45,[9, 34, 6],⟨areaIndex (0,5,9),true,(388879/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[11, 285, 279],⟨areaIndex (1,2,3),true,(337923/1000000)⟩⟩, .regular ⟨.polynomial 3,[280, 277, 22],⟨areaIndex (2,3,4),true,(363103/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(363103/1000000)⟩, ⟨areaIndex (1,2,3),true,(337923/1000000)⟩, ⟨areaIndex (0,5,9),true,(388879/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(301103/1000000)⟩, ⟨areaIndex (0,3,4),true,(347349/1000000)⟩, ⟨areaIndex (2,5,9),true,(175739/250000)⟩,
   ⟨areaIndex (2,3,5),true,(376873/500000)⟩, ⟨areaIndex (1,5,9),true,(175739/250000)⟩, ⟨areaIndex (0,1,8),true,(64921/500000)⟩,
   ⟨areaIndex (5,8,9),true,(42413/250000)⟩, ⟨areaIndex (4,5,8),true,(51543/500000)⟩, ⟨areaIndex (3,4,8),true,(161349/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 59,[35, 276, 10],⟨areaIndex (2,4,5),true,(354621/1000000)⟩⟩, .regular ⟨.polynomial 47,[277, 15, 268],⟨areaIndex (2,5,7),true,(317677/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 0, 27, 283, 189],⟨areaIndex (1,2,7),true,(30577/200000)⟩⟩, .regular ⟨.polynomial 9,[284, 8, 283, 1, 190],⟨areaIndex (2,7,9),true,(104651/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[308, 9, 6, 29, 241],⟨areaIndex (0,2,5),true,(207109/1000000)⟩⟩, .regular ⟨.polynomial 61,[0, 272, 8, 281, 29],⟨areaIndex (0,5,8),true,(49223/500000)⟩⟩,
   .regular ⟨.polynomial 13,[31, 15, 13, 282, 238],⟨areaIndex (1,5,8),true,(38527/250000)⟩⟩, .regular ⟨.polynomial 14,[13, 274, 283, 29, 31],⟨areaIndex (3,5,8),true,(198101/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[7, 275, 284, 24, 32],⟨areaIndex (4,5,8),true,(51781/500000)⟩⟩, .regular ⟨.polynomial 15,[285, 29, 14, 276, 33],⟨areaIndex (5,8,9),true,(84843/500000)⟩⟩,
   .regular ⟨.polynomial 49,[11, 4, 16, 18, 35, 308, 251],⟨areaIndex (0,2,8),true,(82191/500000)⟩⟩, .regular ⟨.polynomial 50,[294, 6, 302, 36, 45, 9, 243],⟨areaIndex (0,1,7),true,(113321/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(113321/500000)⟩, ⟨areaIndex (0,2,8),true,(82191/500000)⟩, ⟨areaIndex (5,8,9),true,(84843/500000)⟩,
   ⟨areaIndex (4,5,8),true,(51781/500000)⟩, ⟨areaIndex (3,5,8),true,(198101/1000000)⟩, ⟨areaIndex (1,5,8),true,(38527/250000)⟩,
   ⟨areaIndex (0,5,8),true,(49223/500000)⟩, ⟨areaIndex (0,2,5),true,(207109/1000000)⟩, ⟨areaIndex (2,7,9),true,(104651/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(30577/200000)⟩, ⟨areaIndex (2,5,7),true,(317677/1000000)⟩, ⟨areaIndex (2,4,5),true,(354621/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 51,[310, 17, 139, 7, 173, 288, 199],⟨areaIndex (0,8,9),true,(122549/1000000)⟩⟩, .regular ⟨.polynomial 52,[317, 9, 15, 10, 47, 11, 250],⟨areaIndex (0,2,7),true,(20969/100000)⟩⟩,
   .regular ⟨.polynomial 53,[15, 5, 20, 299, 39, 25, 255],⟨areaIndex (2,4,8),true,(161321/1000000)⟩⟩, .regular ⟨.polynomial 54,[3, 306, 298],⟨areaIndex (0,1,9),true,(206321/500000)⟩⟩,
   .regular ⟨.polynomial 28,[314, 10, 8],⟨areaIndex (0,3,5),true,(389547/1000000)⟩⟩, .regular ⟨.polynomial 63,[11, 34, 284],⟨areaIndex (0,5,7),true,(302261/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 5, 8],⟨areaIndex (0,5,9),true,(390681/1000000)⟩⟩, .regular ⟨.polynomial 30,[16, 306, 300],⟨areaIndex (1,2,3),true,(67777/200000)⟩⟩,
   .regular ⟨.polynomial 55,[305, 13, 11],⟨areaIndex (1,4,5),true,(35067/100000)⟩⟩, .regular ⟨.polynomial 56,[14, 40, 288],⟨areaIndex (1,5,7),true,(414373/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[7, 298, 13],⟨areaIndex (2,4,5),true,(357883/1000000)⟩⟩, .regular ⟨.polynomial 36,[37, 19, 41],⟨areaIndex (2,8,9),true,(169717/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(169717/500000)⟩, ⟨areaIndex (2,4,5),true,(357883/1000000)⟩, ⟨areaIndex (1,5,7),true,(414373/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(35067/100000)⟩, ⟨areaIndex (1,2,3),true,(67777/200000)⟩, ⟨areaIndex (0,5,9),true,(390681/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(302261/1000000)⟩, ⟨areaIndex (0,3,5),true,(389547/1000000)⟩, ⟨areaIndex (0,1,9),true,(206321/500000)⟩,
   ⟨areaIndex (2,4,8),true,(161321/1000000)⟩, ⟨areaIndex (0,2,7),true,(20969/100000)⟩, ⟨areaIndex (0,8,9),true,(122549/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 38,[4],⟨areaIndex (1,2,5),true,(67777/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[284, 308, 316, 13, 20, 0, 257],⟨areaIndex (2,5,7),false,(119801/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[281, 22, 317, 12, 30, 26, 298],⟨areaIndex (3,4,7),true,(88801/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[282, 23, 318, 13, 10, 33, 241],⟨areaIndex (3,5,7),true,(269981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[283, 24, 319, 14, 326, 43, 155],⟨areaIndex (3,7,8),true,(77501/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[284, 25, 320, 15, 10, 34],⟨areaIndex (5,7,9),true,(173759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[283, 22, 24, 328, 18, 317, 8],⟨areaIndex (1,7,8),true,(21193/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[284, 23, 25, 329, 322, 302, 1],⟨areaIndex (7,8,9),true,(103199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[278, 313, 319, 29, 40, 21, 330],⟨areaIndex (0,7,8),true,(55687/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[279, 314, 320, 30, 12, 10, 307],⟨areaIndex (4,5,7),true,(4543/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[273, 25, 27, 319, 14, 34, 40],⟨areaIndex (2,3,8),true,(80097/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[274, 26, 28, 320, 32, 313, 33],⟨areaIndex (2,7,8),true,(132447/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(132447/1000000)⟩, ⟨areaIndex (2,3,8),true,(80097/200000)⟩, ⟨areaIndex (4,5,7),true,(4543/25000)⟩,
   ⟨areaIndex (0,7,8),true,(55687/500000)⟩, ⟨areaIndex (7,8,9),true,(103199/1000000)⟩, ⟨areaIndex (1,7,8),true,(21193/125000)⟩,
   ⟨areaIndex (5,7,9),true,(173759/1000000)⟩, ⟨areaIndex (3,7,8),true,(77501/500000)⟩, ⟨areaIndex (3,5,7),true,(269981/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(88801/500000)⟩, ⟨areaIndex (2,5,7),false,(119801/250000)⟩, ⟨areaIndex (1,2,5),true,(67777/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[223, 8, 34, 317, 16, 11],⟨areaIndex (1,2,7),true,(76721/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[11, 304, 1, 313, 32, 19],⟨areaIndex (0,5,8),true,(49427/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[12, 305, 2, 314, 38, 312, 11],⟨areaIndex (3,4,8),true,(80919/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[13, 306, 3, 315, 16, 5],⟨areaIndex (4,5,8),true,(104721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[14, 307, 4, 316, 45, 10],⟨areaIndex (5,8,9),true,(34029/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[273, 0, 17, 317, 348, 345, 25],⟨areaIndex (0,1,8),true,(32599/250000)⟩⟩,
   .regular ⟨.polynomial 41,[309, 10],⟨areaIndex (1,5,9),true,(703049/1000000)⟩⟩, .regular ⟨.polynomial 42,[14, 310],⟨areaIndex (2,3,5),true,(188713/250000)⟩⟩,
   .regular ⟨.polynomial 0,[311, 12],⟨areaIndex (2,5,9),true,(703049/1000000)⟩⟩, .regular ⟨.polynomial 43,[343, 341, 6],⟨areaIndex (0,3,4),true,(173919/500000)⟩⟩,
   .regular ⟨.polynomial 58,[8, 13, 313],⟨areaIndex (0,5,7),true,(75807/250000)⟩⟩, .regular ⟨.polynomial 45,[9, 34, 6],⟨areaIndex (0,5,9),true,(97887/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(97887/250000)⟩, ⟨areaIndex (0,5,7),true,(75807/250000)⟩, ⟨areaIndex (0,3,4),true,(173919/500000)⟩,
   ⟨areaIndex (2,5,9),true,(703049/1000000)⟩, ⟨areaIndex (2,3,5),true,(188713/250000)⟩, ⟨areaIndex (1,5,9),true,(703049/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(32599/250000)⟩, ⟨areaIndex (5,8,9),true,(34029/200000)⟩, ⟨areaIndex (4,5,8),true,(104721/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(80919/500000)⟩, ⟨areaIndex (0,5,8),true,(49427/500000)⟩, ⟨areaIndex (1,2,7),true,(76721/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 46,[11, 335, 329],⟨areaIndex (1,2,3),true,(169721/500000)⟩⟩, .regular ⟨.polynomial 3,[330, 327, 22],⟨areaIndex (2,3,4),true,(181801/500000)⟩⟩,
   .regular ⟨.polynomial 59,[35, 326, 10],⟨areaIndex (2,4,5),true,(179521/500000)⟩⟩, .regular ⟨.polynomial 47,[327, 15, 318],⟨areaIndex (2,5,7),true,(318447/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 0, 27, 333, 239],⟨areaIndex (1,2,7),true,(6157/40000)⟩⟩, .regular ⟨.polynomial 9,[334, 8, 333, 1, 240],⟨areaIndex (2,7,9),true,(104739/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[358, 9, 6, 29, 291],⟨areaIndex (0,2,5),true,(41791/200000)⟩⟩, .regular ⟨.polynomial 61,[0, 322, 8, 331, 29],⟨areaIndex (0,5,8),true,(497/5000)⟩⟩,
   .regular ⟨.polynomial 13,[31, 15, 13, 332, 288],⟨areaIndex (1,5,8),true,(38697/250000)⟩⟩, .regular ⟨.polynomial 14,[13, 324, 333, 29, 31],⟨areaIndex (3,5,8),true,(198891/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[7, 325, 334, 24, 32],⟨areaIndex (4,5,8),true,(52473/500000)⟩⟩, .regular ⟨.polynomial 15,[335, 29, 14, 326, 33],⟨areaIndex (5,8,9),true,(170163/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(170163/1000000)⟩, ⟨areaIndex (4,5,8),true,(52473/500000)⟩, ⟨areaIndex (3,5,8),true,(198891/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(38697/250000)⟩, ⟨areaIndex (0,5,8),true,(497/5000)⟩, ⟨areaIndex (0,2,5),true,(41791/200000)⟩,
   ⟨areaIndex (2,7,9),true,(104739/1000000)⟩, ⟨areaIndex (1,2,7),true,(6157/40000)⟩, ⟨areaIndex (2,5,7),true,(318447/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(179521/500000)⟩, ⟨areaIndex (2,3,4),true,(181801/500000)⟩, ⟨areaIndex (1,2,3),true,(169721/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 49,[11, 4, 16, 18, 35, 358, 301],⟨areaIndex (0,2,8),true,(2588/15625)⟩⟩, .regular ⟨.polynomial 50,[344, 6, 352, 36, 45, 9, 293],⟨areaIndex (0,1,7),true,(229401/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[360, 17, 189, 7, 223, 338, 249],⟨areaIndex (0,8,9),true,(3071/25000)⟩⟩, .regular ⟨.polynomial 52,[367, 9, 15, 10, 47, 11, 300],⟨areaIndex (0,2,7),true,(212479/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[15, 5, 20, 349, 39, 25, 305],⟨areaIndex (2,4,8),true,(81289/500000)⟩⟩, .regular ⟨.polynomial 54,[3, 356, 348],⟨areaIndex (0,1,9),true,(415401/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[364, 10, 8],⟨areaIndex (0,3,5),true,(391291/1000000)⟩⟩, .regular ⟨.polynomial 63,[11, 34, 334],⟨areaIndex (0,5,7),true,(151887/500000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 5, 8],⟨areaIndex (0,5,9),true,(392403/1000000)⟩⟩, .regular ⟨.polynomial 30,[16, 356, 350],⟨areaIndex (1,2,3),true,(13597/40000)⟩⟩,
   .regular ⟨.polynomial 55,[355, 13, 11],⟨areaIndex (1,4,5),true,(176367/500000)⟩⟩, .regular ⟨.polynomial 56,[14, 40, 338],⟨areaIndex (1,5,7),true,(104333/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(104333/250000)⟩, ⟨areaIndex (1,4,5),true,(176367/500000)⟩, ⟨areaIndex (1,2,3),true,(13597/40000)⟩,
   ⟨areaIndex (0,5,9),true,(392403/1000000)⟩, ⟨areaIndex (0,5,7),true,(151887/500000)⟩, ⟨areaIndex (0,3,5),true,(391291/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(415401/1000000)⟩, ⟨areaIndex (2,4,8),true,(81289/500000)⟩, ⟨areaIndex (0,2,7),true,(212479/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(3071/25000)⟩, ⟨areaIndex (0,1,7),true,(229401/1000000)⟩, ⟨areaIndex (0,2,8),true,(2588/15625)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 57,[7, 348, 13],⟨areaIndex (2,4,5),true,(90131/250000)⟩⟩, .regular ⟨.polynomial 36,[37, 19, 41],⟨areaIndex (2,8,9),true,(68077/200000)⟩⟩,
   .regular ⟨.polynomial 38,[4],⟨areaIndex (1,2,5),true,(13597/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[334, 358, 366, 13, 20, 0, 307],⟨areaIndex (2,5,7),false,(478777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[331, 22, 367, 12, 30, 26, 348],⟨areaIndex (3,4,7),true,(88899/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[332, 23, 368, 13, 10, 33, 291],⟨areaIndex (3,5,7),true,(54097/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[333, 24, 369, 14, 376, 43, 205],⟨areaIndex (3,7,8),true,(155523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[334, 25, 370, 15, 10, 34],⟨areaIndex (5,7,9),true,(43531/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[333, 22, 24, 378, 18, 367, 8],⟨areaIndex (1,7,8),true,(85403/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[334, 23, 25, 379, 372, 352, 1],⟨areaIndex (7,8,9),true,(51623/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[328, 363, 369, 29, 40, 21, 380],⟨areaIndex (0,7,8),true,(349/3125)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[329, 364, 370, 30, 12, 10, 357],⟨areaIndex (4,5,7),true,(91259/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(91259/500000)⟩, ⟨areaIndex (0,7,8),true,(349/3125)⟩, ⟨areaIndex (7,8,9),true,(51623/500000)⟩,
   ⟨areaIndex (1,7,8),true,(85403/500000)⟩, ⟨areaIndex (5,7,9),true,(43531/250000)⟩, ⟨areaIndex (3,7,8),true,(155523/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(54097/200000)⟩, ⟨areaIndex (3,4,7),true,(88899/500000)⟩, ⟨areaIndex (2,5,7),false,(478777/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(13597/40000)⟩, ⟨areaIndex (2,8,9),true,(68077/200000)⟩, ⟨areaIndex (2,4,5),true,(90131/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[323, 25, 27, 369, 14, 34, 40],⟨areaIndex (2,3,8),true,(100359/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[324, 26, 28, 370, 32, 363, 33],⟨areaIndex (2,7,8),true,(132831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[273, 8, 34, 367, 16, 11],⟨areaIndex (1,2,7),true,(154201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[11, 354, 1, 363, 32, 19],⟨areaIndex (0,5,8),true,(19919/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[12, 355, 2, 364, 38, 362, 11],⟨areaIndex (3,4,8),true,(81017/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[13, 356, 3, 365, 16, 5],⟨areaIndex (4,5,8),true,(105483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[14, 357, 4, 366, 45, 10],⟨areaIndex (5,8,9),true,(85193/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[323, 0, 17, 367, 398, 395, 25],⟨areaIndex (0,1,8),true,(65359/500000)⟩⟩,
   .regular ⟨.polynomial 41,[359, 10],⟨areaIndex (1,5,9),true,(87887/125000)⟩⟩, .regular ⟨.polynomial 42,[14, 360],⟨areaIndex (2,3,5),true,(755373/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[361, 12],⟨areaIndex (2,5,9),true,(87887/125000)⟩⟩, .regular ⟨.polynomial 43,[393, 391, 6],⟨areaIndex (0,3,4),true,(174017/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(174017/500000)⟩, ⟨areaIndex (2,5,9),true,(87887/125000)⟩, ⟨areaIndex (2,3,5),true,(755373/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(87887/125000)⟩, ⟨areaIndex (0,1,8),true,(65359/500000)⟩, ⟨areaIndex (5,8,9),true,(85193/500000)⟩,
   ⟨areaIndex (4,5,8),true,(105483/1000000)⟩, ⟨areaIndex (3,4,8),true,(81017/500000)⟩, ⟨areaIndex (0,5,8),true,(19919/200000)⟩,
   ⟨areaIndex (1,2,7),true,(154201/1000000)⟩, ⟨areaIndex (2,7,8),true,(132831/1000000)⟩, ⟨areaIndex (2,3,8),true,(100359/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 58,[8, 13, 363],⟨areaIndex (0,5,7),true,(12171/40000)⟩⟩, .regular ⟨.polynomial 45,[9, 34, 6],⟨areaIndex (0,5,9),true,(392821/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[11, 385, 379],⟨areaIndex (1,2,3),true,(340201/1000000)⟩⟩, .regular ⟨.polynomial 3,[380, 377, 22],⟨areaIndex (2,3,4),true,(181899/500000)⟩⟩,
   .regular ⟨.polynomial 59,[35, 376, 10],⟨areaIndex (2,4,5),true,(361061/1000000)⟩⟩, .regular ⟨.polynomial 47,[377, 15, 368],⟨areaIndex (2,5,7),true,(318831/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 0, 27, 383, 289],⟨areaIndex (1,2,7),true,(77221/500000)⟩⟩, .regular ⟨.polynomial 9,[384, 8, 383, 1, 290],⟨areaIndex (2,7,9),true,(6549/62500)⟩⟩,
   .regular ⟨.polynomial 60,[408, 9, 6, 29, 341],⟨areaIndex (0,2,5),true,(41969/200000)⟩⟩, .regular ⟨.polynomial 61,[0, 372, 8, 381, 29],⟨areaIndex (0,5,8),true,(19973/200000)⟩⟩,
   .regular ⟨.polynomial 13,[31, 15, 13, 382, 338],⟨areaIndex (1,5,8),true,(155119/1000000)⟩⟩, .regular ⟨.polynomial 14,[13, 374, 383, 29, 31],⟨areaIndex (3,5,8),true,(199267/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(199267/1000000)⟩, ⟨areaIndex (1,5,8),true,(155119/1000000)⟩, ⟨areaIndex (0,5,8),true,(19973/200000)⟩,
   ⟨areaIndex (0,2,5),true,(41969/200000)⟩, ⟨areaIndex (2,7,9),true,(6549/62500)⟩, ⟨areaIndex (1,2,7),true,(77221/500000)⟩,
   ⟨areaIndex (2,5,7),true,(318831/1000000)⟩, ⟨areaIndex (2,4,5),true,(361061/1000000)⟩, ⟨areaIndex (2,3,4),true,(181899/500000)⟩,
   ⟨areaIndex (1,2,3),true,(340201/1000000)⟩, ⟨areaIndex (0,5,9),true,(392821/1000000)⟩, ⟨areaIndex (0,5,7),true,(12171/40000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 62,[7, 375, 384, 24, 32],⟨areaIndex (4,5,8),true,(105587/1000000)⟩⟩, .regular ⟨.polynomial 15,[385, 29, 14, 376, 33],⟨areaIndex (5,8,9),true,(34079/200000)⟩⟩,
   .regular ⟨.polynomial 49,[11, 4, 16, 18, 35, 408, 351],⟨areaIndex (0,2,8),true,(166281/1000000)⟩⟩, .regular ⟨.polynomial 50,[394, 6, 402, 36, 45, 9, 343],⟨areaIndex (0,1,7),true,(57733/250000)⟩⟩,
   .regular ⟨.polynomial 51,[410, 17, 239, 7, 273, 388, 299],⟨areaIndex (0,8,9),true,(122981/1000000)⟩⟩, .regular ⟨.polynomial 52,[417, 9, 15, 10, 47, 11, 350],⟨areaIndex (0,2,7),true,(107/500)⟩⟩,
   .regular ⟨.polynomial 53,[15, 5, 20, 399, 39, 25, 355],⟨areaIndex (2,4,8),true,(81583/500000)⟩⟩, .regular ⟨.polynomial 54,[3, 406, 398],⟨areaIndex (0,1,9),true,(104233/250000)⟩⟩,
   .regular ⟨.polynomial 28,[414, 10, 8],⟨areaIndex (0,3,5),true,(98033/250000)⟩⟩, .regular ⟨.polynomial 63,[11, 34, 384],⟨areaIndex (0,5,7),true,(60909/200000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 5, 8],⟨areaIndex (0,5,9),true,(393241/1000000)⟩⟩, .regular ⟨.polynomial 30,[16, 406, 400],⟨areaIndex (1,2,3),true,(170221/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(170221/500000)⟩, ⟨areaIndex (0,5,9),true,(393241/1000000)⟩, ⟨areaIndex (0,5,7),true,(60909/200000)⟩,
   ⟨areaIndex (0,3,5),true,(98033/250000)⟩, ⟨areaIndex (0,1,9),true,(104233/250000)⟩, ⟨areaIndex (2,4,8),true,(81583/500000)⟩,
   ⟨areaIndex (0,2,7),true,(107/500)⟩, ⟨areaIndex (0,8,9),true,(122981/1000000)⟩, ⟨areaIndex (0,1,7),true,(57733/250000)⟩,
   ⟨areaIndex (0,2,8),true,(166281/1000000)⟩, ⟨areaIndex (5,8,9),true,(34079/200000)⟩, ⟨areaIndex (4,5,8),true,(105587/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 55,[405, 13, 11],⟨areaIndex (1,4,5),true,(176853/500000)⟩⟩, .regular ⟨.polynomial 56,[14, 40, 388],⟨areaIndex (1,5,7),true,(16757/40000)⟩⟩,
   .regular ⟨.polynomial 57,[7, 398, 13],⟨areaIndex (2,4,5),true,(361753/1000000)⟩⟩, .regular ⟨.polynomial 36,[37, 19, 41],⟨areaIndex (2,8,9),true,(340861/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[4],⟨areaIndex (1,2,5),true,(170221/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[384, 408, 416, 13, 20, 0, 357],⟨areaIndex (2,5,7),false,(478569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[381, 22, 417, 12, 30, 26, 398],⟨areaIndex (3,4,7),true,(4447/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[382, 23, 418, 13, 10, 33, 341],⟨areaIndex (3,5,7),true,(270727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[383, 24, 419, 14, 426, 43, 255],⟨areaIndex (3,7,8),true,(7789/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[384, 25, 420, 15, 10, 34],⟨areaIndex (5,7,9),true,(5447/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[383, 22, 24, 428, 18, 417, 8],⟨areaIndex (1,7,8),true,(171491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[384, 23, 25, 429, 422, 402, 1],⟨areaIndex (7,8,9),true,(25817/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(25817/250000)⟩, ⟨areaIndex (1,7,8),true,(171491/1000000)⟩, ⟨areaIndex (5,7,9),true,(5447/31250)⟩,
   ⟨areaIndex (3,7,8),true,(7789/50000)⟩, ⟨areaIndex (3,5,7),true,(270727/1000000)⟩, ⟨areaIndex (3,4,7),true,(4447/25000)⟩,
   ⟨areaIndex (2,5,7),false,(478569/1000000)⟩, ⟨areaIndex (1,2,5),true,(170221/500000)⟩, ⟨areaIndex (2,8,9),true,(340861/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(361753/1000000)⟩, ⟨areaIndex (1,5,7),true,(16757/40000)⟩, ⟨areaIndex (1,4,5),true,(176853/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[378, 413, 419, 29, 40, 21, 430],⟨areaIndex (0,7,8),true,(22369/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[379, 414, 420, 30, 12, 10, 407],⟨areaIndex (4,5,7),true,(45723/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[373, 25, 27, 419, 14, 34, 40],⟨areaIndex (2,3,8),true,(401893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[374, 26, 28, 420, 32, 413, 33],⟨areaIndex (2,7,8),true,(133019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[323, 8, 34, 417, 16, 11],⟨areaIndex (1,2,7),true,(7729/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[11, 404, 1, 413, 32, 19],⟨areaIndex (0,5,8),true,(99961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[12, 405, 2, 414, 38, 412, 11],⟨areaIndex (3,4,8),true,(81059/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[13, 406, 3, 415, 16, 5],⟨areaIndex (4,5,8),true,(1323/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[14, 407, 4, 416, 45, 10],⟨areaIndex (5,8,9),true,(21313/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[373, 0, 17, 417, 448, 445, 25],⟨areaIndex (0,1,8),true,(65449/500000)⟩⟩,
   .regular ⟨.polynomial 41,[409, 10],⟨areaIndex (1,5,9),true,(351559/500000)⟩⟩, .regular ⟨.polynomial 42,[14, 410],⟨areaIndex (2,3,5),true,(75563/100000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(75563/100000)⟩, ⟨areaIndex (1,5,9),true,(351559/500000)⟩, ⟨areaIndex (0,1,8),true,(65449/500000)⟩,
   ⟨areaIndex (5,8,9),true,(21313/125000)⟩, ⟨areaIndex (4,5,8),true,(1323/12500)⟩, ⟨areaIndex (3,4,8),true,(81059/500000)⟩,
   ⟨areaIndex (0,5,8),true,(99961/1000000)⟩, ⟨areaIndex (1,2,7),true,(7729/50000)⟩, ⟨areaIndex (2,7,8),true,(133019/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(401893/1000000)⟩, ⟨areaIndex (4,5,7),true,(45723/250000)⟩, ⟨areaIndex (0,7,8),true,(22369/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 0,[411, 12],⟨areaIndex (2,5,9),true,(351559/500000)⟩⟩, .regular ⟨.polynomial 43,[443, 441, 6],⟨areaIndex (0,3,4),true,(174059/500000)⟩⟩,
   .regular ⟨.polynomial 58,[8, 13, 413],⟨areaIndex (0,5,7),true,(152403/500000)⟩⟩, .regular ⟨.polynomial 45,[9, 34, 6],⟨areaIndex (0,5,9),true,(196723/500000)⟩⟩,
   .regular ⟨.polynomial 46,[11, 435, 429],⟨areaIndex (1,2,3),true,(17029/50000)⟩⟩, .regular ⟨.polynomial 3,[430, 427, 22],⟨areaIndex (2,3,4),true,(9097/25000)⟩⟩,
   .regular ⟨.polynomial 59,[35, 426, 10],⟨areaIndex (2,4,5),true,(181003/500000)⟩⟩, .regular ⟨.polynomial 47,[427, 15, 418],⟨areaIndex (2,5,7),true,(319019/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 0, 27, 433, 339],⟨areaIndex (1,2,7),true,(154699/1000000)⟩⟩, .regular ⟨.polynomial 9,[434, 8, 433, 1, 340],⟨areaIndex (2,7,9),true,(20961/200000)⟩⟩,
   .regular ⟨.polynomial 60,[458, 9, 6, 29, 391],⟨areaIndex (0,2,5),true,(105143/500000)⟩⟩, .regular ⟨.polynomial 61,[0, 422, 8, 431, 29],⟨areaIndex (0,5,8),true,(100097/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(100097/1000000)⟩, ⟨areaIndex (0,2,5),true,(105143/500000)⟩, ⟨areaIndex (2,7,9),true,(20961/200000)⟩,
   ⟨areaIndex (1,2,7),true,(154699/1000000)⟩, ⟨areaIndex (2,5,7),true,(319019/1000000)⟩, ⟨areaIndex (2,4,5),true,(181003/500000)⟩,
   ⟨areaIndex (2,3,4),true,(9097/25000)⟩, ⟨areaIndex (1,2,3),true,(17029/50000)⟩, ⟨areaIndex (0,5,9),true,(196723/500000)⟩,
   ⟨areaIndex (0,5,7),true,(152403/500000)⟩, ⟨areaIndex (0,3,4),true,(174059/500000)⟩, ⟨areaIndex (2,5,9),true,(351559/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 13,[31, 15, 13, 432, 388],⟨areaIndex (1,5,8),true,(155283/1000000)⟩⟩, .regular ⟨.polynomial 14,[13, 424, 433, 29, 31],⟨areaIndex (3,5,8),true,(199451/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[7, 425, 434, 24, 32],⟨areaIndex (4,5,8),true,(105889/1000000)⟩⟩, .regular ⟨.polynomial 15,[435, 29, 14, 426, 33],⟨areaIndex (5,8,9),true,(42627/250000)⟩⟩,
   .regular ⟨.polynomial 49,[11, 4, 16, 18, 35, 458, 401],⟨areaIndex (0,2,8),true,(166619/1000000)⟩⟩, .regular ⟨.polynomial 50,[444, 6, 452, 36, 45, 9, 393],⟨areaIndex (0,1,7),true,(231757/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[460, 17, 289, 7, 323, 438, 349],⟨areaIndex (0,8,9),true,(2461/20000)⟩⟩, .regular ⟨.polynomial 52,[467, 9, 15, 10, 47, 11, 400],⟨areaIndex (0,2,7),true,(26851/125000)⟩⟩,
   .regular ⟨.polynomial 53,[15, 5, 20, 449, 39, 25, 405],⟨areaIndex (2,4,8),true,(20431/125000)⟩⟩, .regular ⟨.polynomial 54,[3, 456, 448],⟨areaIndex (0,1,9),true,(417757/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[5, 462, 1],⟨areaIndex (0,2,4),true,(423067/1000000)⟩⟩, .regular ⟨.polynomial 28,[465, 11, 9],⟨areaIndex (0,3,5),true,(98137/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(98137/250000)⟩, ⟨areaIndex (0,2,4),true,(423067/1000000)⟩, ⟨areaIndex (0,1,9),true,(417757/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(20431/125000)⟩, ⟨areaIndex (0,2,7),true,(26851/125000)⟩, ⟨areaIndex (0,8,9),true,(2461/20000)⟩,
   ⟨areaIndex (0,1,7),true,(231757/1000000)⟩, ⟨areaIndex (0,2,8),true,(166619/1000000)⟩, ⟨areaIndex (5,8,9),true,(42627/250000)⟩,
   ⟨areaIndex (4,5,8),true,(105889/1000000)⟩, ⟨areaIndex (3,5,8),true,(199451/1000000)⟩, ⟨areaIndex (1,5,8),true,(155283/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 63,[12, 35, 435],⟨areaIndex (0,5,7),true,(152471/500000)⟩⟩, .regular ⟨.polynomial 29,[13, 6, 9],⟨areaIndex (0,5,9),true,(78731/200000)⟩⟩,
   .regular ⟨.polynomial 30,[17, 457, 451],⟨areaIndex (1,2,3),true,(340699/1000000)⟩⟩, .regular ⟨.polynomial 55,[456, 14, 12],⟨areaIndex (1,4,5),true,(88543/250000)⟩⟩,
   .regular ⟨.polynomial 56,[15, 41, 439],⟨areaIndex (1,5,7),true,(209887/500000)⟩⟩, .regular ⟨.polynomial 57,[8, 449, 14],⟨areaIndex (2,4,5),true,(362337/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[38, 20, 42],⟨areaIndex (2,8,9),true,(85273/250000)⟩⟩, .regular ⟨.polynomial 38,[4],⟨areaIndex (1,2,5),true,(340699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[435, 459, 467, 14, 21, 0, 408],⟨areaIndex (2,5,7),false,(239233/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[432, 23, 468, 13, 31, 27, 449],⟨areaIndex (3,4,7),true,(44479/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[433, 24, 469, 14, 10, 34, 392],⟨areaIndex (3,5,7),true,(270847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[434, 25, 470, 15, 477, 44, 306],⟨areaIndex (3,7,8),true,(15591/100000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(15591/100000)⟩, ⟨areaIndex (3,5,7),true,(270847/1000000)⟩, ⟨areaIndex (3,4,7),true,(44479/250000)⟩,
   ⟨areaIndex (2,5,7),false,(239233/500000)⟩, ⟨areaIndex (1,2,5),true,(340699/1000000)⟩, ⟨areaIndex (2,8,9),true,(85273/250000)⟩,
   ⟨areaIndex (2,4,5),true,(362337/1000000)⟩, ⟨areaIndex (1,5,7),true,(209887/500000)⟩, ⟨areaIndex (1,4,5),true,(88543/250000)⟩,
   ⟨areaIndex (1,2,3),true,(340699/1000000)⟩, ⟨areaIndex (0,5,9),true,(78731/200000)⟩, ⟨areaIndex (0,5,7),true,(152471/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[435, 26, 471, 16, 10, 35],⟨areaIndex (5,7,9),true,(174391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[434, 23, 25, 479, 19, 468, 8],⟨areaIndex (1,7,8),true,(171857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[435, 24, 26, 480, 473, 453, 1],⟨areaIndex (7,8,9),true,(103279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[429, 464, 470, 30, 41, 22, 481],⟨areaIndex (0,7,8),true,(111933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[430, 465, 471, 31, 12, 10, 458],⟨areaIndex (4,5,7),true,(18307/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[424, 26, 28, 470, 14, 35, 41],⟨areaIndex (2,3,8),true,(100529/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[425, 27, 29, 471, 33, 464, 34],⟨areaIndex (2,7,8),true,(133111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[374, 8, 35, 468, 16, 11],⟨areaIndex (1,2,7),true,(154767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[11, 455, 1, 464, 33, 19],⟨areaIndex (0,5,8),true,(20029/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[12, 456, 2, 465, 39, 463, 11],⟨areaIndex (3,4,8),true,(40539/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[13, 457, 3, 466, 16, 5],⟨areaIndex (4,5,8),true,(106011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[14, 458, 4, 467, 46, 10],⟨areaIndex (5,8,9),true,(85281/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(85281/500000)⟩, ⟨areaIndex (4,5,8),true,(106011/1000000)⟩, ⟨areaIndex (3,4,8),true,(40539/250000)⟩,
   ⟨areaIndex (0,5,8),true,(20029/200000)⟩, ⟨areaIndex (1,2,7),true,(154767/1000000)⟩, ⟨areaIndex (2,7,8),true,(133111/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(100529/250000)⟩, ⟨areaIndex (4,5,7),true,(18307/100000)⟩, ⟨areaIndex (0,7,8),true,(111933/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(103279/1000000)⟩, ⟨areaIndex (1,7,8),true,(171857/1000000)⟩, ⟨areaIndex (5,7,9),true,(174391/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[424, 0, 17, 468, 499, 496, 26],⟨areaIndex (0,1,8),true,(65497/500000)⟩⟩, .regular ⟨.polynomial 41,[460, 10],⟨areaIndex (1,5,9),true,(703129/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 461],⟨areaIndex (2,3,5),true,(9447/12500)⟩⟩, .regular ⟨.polynomial 0,[462, 12],⟨areaIndex (2,5,9),true,(703129/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[494, 492, 6],⟨areaIndex (0,3,4),true,(87039/250000)⟩⟩, .regular ⟨.polynomial 58,[8, 13, 464],⟨areaIndex (0,5,7),true,(152539/500000)⟩⟩,
   .regular ⟨.polynomial 45,[9, 35, 6],⟨areaIndex (0,5,9),true,(393757/1000000)⟩⟩, .regular ⟨.polynomial 46,[11, 486, 480],⟨areaIndex (1,2,3),true,(340767/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[481, 478, 22],⟨areaIndex (2,3,4),true,(90979/250000)⟩⟩, .regular ⟨.polynomial 59,[36, 477, 10],⟨areaIndex (2,4,5),true,(362459/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[478, 15, 469],⟨areaIndex (2,5,7),true,(319111/1000000)⟩⟩, .regular ⟨.polynomial 8,[3, 0, 27, 484, 390],⟨areaIndex (1,2,7),true,(77413/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(77413/500000)⟩, ⟨areaIndex (2,5,7),true,(319111/1000000)⟩, ⟨areaIndex (2,4,5),true,(362459/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(90979/250000)⟩, ⟨areaIndex (1,2,3),true,(340767/1000000)⟩, ⟨areaIndex (0,5,9),true,(393757/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(152539/500000)⟩, ⟨areaIndex (0,3,4),true,(87039/250000)⟩, ⟨areaIndex (2,5,9),true,(703129/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(9447/12500)⟩, ⟨areaIndex (1,5,9),true,(703129/1000000)⟩, ⟨areaIndex (0,1,8),true,(65497/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 9,[485, 8, 484, 1, 391],⟨areaIndex (2,7,9),true,(6551/62500)⟩⟩, .regular ⟨.polynomial 65,[5, 479, 493, 4, 392],⟨areaIndex (1,3,4),true,(5394/15625)⟩⟩,
   .regular ⟨.polynomial 60,[510, 10, 7, 30, 443],⟨areaIndex (0,2,5),true,(105253/500000)⟩⟩, .regular ⟨.polynomial 61,[0, 474, 9, 483, 30],⟨areaIndex (0,5,8),true,(50107/500000)⟩⟩,
   .regular ⟨.polynomial 13,[32, 16, 14, 484, 440],⟨areaIndex (1,5,8),true,(38841/250000)⟩⟩, .regular ⟨.polynomial 14,[14, 476, 485, 30, 32],⟨areaIndex (3,5,8),true,(99771/500000)⟩⟩,
   .regular ⟨.polynomial 62,[8, 477, 486, 25, 33],⟨areaIndex (4,5,8),true,(21207/200000)⟩⟩, .regular ⟨.polynomial 15,[487, 30, 15, 478, 34],⟨areaIndex (5,8,9),true,(42641/250000)⟩⟩,
   .regular ⟨.polynomial 49,[12, 4, 17, 19, 36, 510, 453],⟨areaIndex (0,2,8),true,(166793/1000000)⟩⟩, .regular ⟨.polynomial 50,[496, 6, 504, 37, 47, 10, 445],⟨areaIndex (0,1,7),true,(3628/15625)⟩⟩,
   .regular ⟨.polynomial 51,[512, 18, 341, 7, 375, 490, 401],⟨areaIndex (0,8,9),true,(24617/200000)⟩⟩, .regular ⟨.polynomial 23,[9, 12, 37, 39, 502, 13, 402],⟨areaIndex (1,4,7),true,(225453/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(225453/1000000)⟩, ⟨areaIndex (0,8,9),true,(24617/200000)⟩, ⟨areaIndex (0,1,7),true,(3628/15625)⟩,
   ⟨areaIndex (0,2,8),true,(166793/1000000)⟩, ⟨areaIndex (5,8,9),true,(42641/250000)⟩, ⟨areaIndex (4,5,8),true,(21207/200000)⟩,
   ⟨areaIndex (3,5,8),true,(99771/500000)⟩, ⟨areaIndex (1,5,8),true,(38841/250000)⟩, ⟨areaIndex (0,5,8),true,(50107/500000)⟩,
   ⟨areaIndex (0,2,5),true,(105253/500000)⟩, ⟨areaIndex (1,3,4),true,(5394/15625)⟩, ⟨areaIndex (2,7,9),true,(6551/62500)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 52,[520, 11, 17, 12, 50, 13, 453],⟨areaIndex (0,2,7),true,(215231/1000000)⟩⟩, .regular ⟨.polynomial 53,[17, 6, 22, 502, 41, 27, 458],⟨areaIndex (2,4,8),true,(81793/500000)⟩⟩,
   .regular ⟨.polynomial 66,[17, 509, 21, 13, 51, 489, 476],⟨areaIndex (4,7,9),true,(26313/200000)⟩⟩, .regular ⟨.polynomial 54,[5, 510, 502],⟨areaIndex (0,1,9),true,(26137/62500)⟩⟩,
   .regular ⟨.polynomial 64,[7, 516, 2],⟨areaIndex (0,2,4),true,(423379/1000000)⟩⟩, .regular ⟨.polynomial 67,[4, 512, 16],⟨areaIndex (0,2,9),true,(413047/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[520, 14, 12],⟨areaIndex (0,3,5),true,(98189/250000)⟩⟩, .regular ⟨.polynomial 63,[15, 39, 490],⟨areaIndex (0,5,7),true,(305147/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[16, 9, 12],⟨areaIndex (0,5,9),true,(393863/1000000)⟩⟩, .regular ⟨.polynomial 30,[21, 512, 506],⟨areaIndex (1,2,3),true,(170413/500000)⟩⟩,
   .regular ⟨.polynomial 68,[50, 463, 30],⟨areaIndex (1,2,9),true,(19181/200000)⟩⟩, .regular ⟨.polynomial 55,[512, 18, 16],⟨areaIndex (1,4,5),true,(354399/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(354399/1000000)⟩, ⟨areaIndex (1,2,9),true,(19181/200000)⟩, ⟨areaIndex (1,2,3),true,(170413/500000)⟩,
   ⟨areaIndex (0,5,9),true,(393863/1000000)⟩, ⟨areaIndex (0,5,7),true,(305147/1000000)⟩, ⟨areaIndex (0,3,5),true,(98189/250000)⟩,
   ⟨areaIndex (0,2,9),true,(413047/1000000)⟩, ⟨areaIndex (0,2,4),true,(423379/1000000)⟩, ⟨areaIndex (0,1,9),true,(26137/62500)⟩,
   ⟨areaIndex (4,7,9),true,(26313/200000)⟩, ⟨areaIndex (2,4,8),true,(81793/500000)⟩, ⟨areaIndex (0,2,7),true,(215231/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 31,[12, 511, 9],⟨areaIndex (1,4,9),true,(225009/500000)⟩⟩, .regular ⟨.polynomial 56,[20, 47, 496],⟨areaIndex (1,5,7),true,(420221/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[417, 511, 27],⟨areaIndex (3,5,7),false,(494889/1000000)⟩⟩, .regular ⟨.polynomial 57,[13, 507, 20],⟨areaIndex (2,4,5),true,(362621/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[45, 27, 49],⟨areaIndex (2,8,9),true,(170603/500000)⟩⟩, .regular ⟨.polynomial 38,[7],⟨areaIndex (1,2,5),true,(170413/500000)⟩⟩,
   .regular ⟨.polynomial 70,[33],⟨areaIndex (2,4,5),false,(159021/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[494, 518, 526, 21, 28, 1, 467],⟨areaIndex (2,5,7),false,(239207/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[491, 31, 527, 19, 39, 35, 508],⟨areaIndex (3,4,7),true,(44483/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[492, 32, 528, 20, 14, 42, 451],⟨areaIndex (3,5,7),true,(270907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[493, 33, 529, 21, 536, 52, 365],⟨areaIndex (3,7,8),true,(6239/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[494, 34, 530, 22, 14, 43],⟨areaIndex (5,7,9),true,(43609/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(43609/250000)⟩, ⟨areaIndex (3,7,8),true,(6239/40000)⟩, ⟨areaIndex (3,5,7),true,(270907/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(44483/250000)⟩, ⟨areaIndex (2,5,7),false,(239207/500000)⟩, ⟨areaIndex (2,4,5),false,(159021/250000)⟩,
   ⟨areaIndex (1,2,5),true,(170413/500000)⟩, ⟨areaIndex (2,8,9),true,(170603/500000)⟩, ⟨areaIndex (2,4,5),true,(362621/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(494889/1000000)⟩, ⟨areaIndex (1,5,7),true,(420221/1000000)⟩, ⟨areaIndex (1,4,9),true,(225009/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[493, 30, 32, 538, 26, 527, 10],⟨areaIndex (1,7,8),true,(10753/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[494, 31, 33, 539, 532, 512, 1],⟨areaIndex (7,8,9),true,(20657/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[488, 523, 529, 38, 49, 29, 540],⟨areaIndex (0,7,8),true,(111979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[489, 524, 530, 39, 15, 11, 517],⟨areaIndex (4,5,7),true,(183157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[483, 33, 35, 529, 18, 43, 49],⟨areaIndex (2,3,8),true,(16089/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[484, 34, 36, 530, 41, 523, 42],⟨areaIndex (2,7,8),true,(33289/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[428, 513, 5, 37, 17, 514, 27],⟨areaIndex (4,8,9),true,(173253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[434, 9, 44, 528, 21, 13],⟨areaIndex (1,2,7),true,(7743/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[12, 515, 2, 524, 41, 24],⟨areaIndex (0,5,8),true,(50119/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,9, true⟩,[13, 516, 3, 525, 27, 496, 540],⟨areaIndex (0,8,9),false,(43961/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,3, true⟩,[14, 517, 4, 526, 24, 491, 537],⟨areaIndex (1,3,8),false,(64963/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,9, true⟩,[15, 518, 5, 527, 24, 488, 475],⟨areaIndex (1,8,9),false,(152901/250000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(152901/250000)⟩, ⟨areaIndex (1,3,8),false,(64963/125000)⟩, ⟨areaIndex (0,8,9),false,(43961/125000)⟩,
   ⟨areaIndex (0,5,8),true,(50119/500000)⟩, ⟨areaIndex (1,2,7),true,(7743/50000)⟩, ⟨areaIndex (4,8,9),true,(173253/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(33289/250000)⟩, ⟨areaIndex (2,3,8),true,(16089/40000)⟩, ⟨areaIndex (4,5,7),true,(183157/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(111979/1000000)⟩, ⟨areaIndex (7,8,9),true,(20657/200000)⟩, ⟨areaIndex (1,7,8),true,(10753/62500)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[16, 519, 6, 528, 17, 530],⟨areaIndex (2,4,8),false,(185353/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[17, 520, 7, 529, 52, 527, 16],⟨areaIndex (3,4,8),true,(81087/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[18, 521, 8, 530, 22, 10],⟨areaIndex (4,5,8),true,(21219/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[19, 522, 9, 531, 59, 15],⟨areaIndex (5,8,9),true,(170591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[488, 0, 23, 532, 563, 560, 36],⟨areaIndex (0,1,8),true,(26209/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[489, 1, 24, 533, 444, 537],⟨areaIndex (2,3,8),false,(595361/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[525, 16],⟨areaIndex (1,5,9),true,(140627/200000)⟩⟩, .regular ⟨.polynomial 42,[20, 526],⟨areaIndex (2,3,5),true,(30233/40000)⟩⟩,
   .regular ⟨.polynomial 0,[527, 18],⟨areaIndex (2,5,9),true,(140627/200000)⟩⟩, .regular ⟨.polynomial 0,[493, 19],⟨areaIndex (5,7,8),false,(92389/500000)⟩⟩,
   .regular ⟨.polynomial 71,[5, 558, 547],⟨areaIndex (0,1,4),true,(63409/200000)⟩⟩, .regular ⟨.polynomial 43,[561, 559, 9],⟨areaIndex (0,3,4),true,(174087/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(174087/500000)⟩, ⟨areaIndex (0,1,4),true,(63409/200000)⟩, ⟨areaIndex (5,7,8),false,(92389/500000)⟩,
   ⟨areaIndex (2,5,9),true,(140627/200000)⟩, ⟨areaIndex (2,3,5),true,(30233/40000)⟩, ⟨areaIndex (1,5,9),true,(140627/200000)⟩,
   ⟨areaIndex (2,3,8),false,(595361/1000000)⟩, ⟨areaIndex (0,1,8),true,(26209/200000)⟩, ⟨areaIndex (5,8,9),true,(170591/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(21219/200000)⟩, ⟨areaIndex (3,4,8),true,(81087/500000)⟩, ⟨areaIndex (2,4,8),false,(185353/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 58,[15, 21, 531],⟨areaIndex (0,5,7),true,(305217/1000000)⟩⟩, .regular ⟨.polynomial 58,[448, 22, 532],⟨areaIndex (0,5,8),false,(176489/500000)⟩⟩,
   .regular ⟨.polynomial 45,[17, 51, 10],⟨areaIndex (0,5,9),true,(196957/500000)⟩⟩, .regular ⟨.polynomial 46,[19, 554, 548],⟨areaIndex (1,2,3),true,(17043/50000)⟩⟩,
   .regular ⟨.polynomial 3,[549, 546, 31],⟨areaIndex (2,3,4),true,(90983/250000)⟩⟩, .regular ⟨.polynomial 59,[51, 545, 14],⟨areaIndex (2,4,5),true,(362681/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[546, 24, 537],⟨areaIndex (2,5,7),true,(79789/250000)⟩⟩, .regular ⟨.polynomial 72,[575, 557, 51, 559, 508],⟨areaIndex (0,1,3),true,(368531/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[4, 2, 38, 3, 459],⟨areaIndex (1,2,4),true,(54611/200000)⟩⟩, .regular ⟨.polynomial 8,[5, 2, 39, 554, 460],⟨areaIndex (1,2,7),true,(154889/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[555, 13, 554, 3, 461],⟨areaIndex (2,7,9),true,(104821/1000000)⟩⟩, .regular ⟨.polynomial 65,[7, 549, 563, 6, 462],⟨areaIndex (1,3,4),true,(345239/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(345239/1000000)⟩, ⟨areaIndex (2,7,9),true,(104821/1000000)⟩, ⟨areaIndex (1,2,7),true,(154889/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(54611/200000)⟩, ⟨areaIndex (0,1,3),true,(368531/1000000)⟩, ⟨areaIndex (2,5,7),true,(79789/250000)⟩,
   ⟨areaIndex (2,4,5),true,(362681/1000000)⟩, ⟨areaIndex (2,3,4),true,(90983/250000)⟩, ⟨areaIndex (1,2,3),true,(17043/50000)⟩,
   ⟨areaIndex (0,5,9),true,(196957/500000)⟩, ⟨areaIndex (0,5,8),false,(176489/500000)⟩, ⟨areaIndex (0,5,7),true,(305217/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 11,[522, 45, 563, 16, 564],⟨areaIndex (2,3,7),false,(5193/20000)⟩⟩, .regular ⟨.polynomial 60,[581, 16, 10, 43, 514],⟨areaIndex (0,2,5),true,(26327/125000)⟩⟩,
   .regular ⟨.polynomial 61,[0, 545, 13, 554, 42],⟨areaIndex (0,5,8),true,(100273/1000000)⟩⟩, .regular ⟨.polynomial 13,[45, 23, 20, 555, 511],⟨areaIndex (1,5,8),true,(31081/200000)⟩⟩,
   .regular ⟨.polynomial 14,[20, 547, 556, 42, 44],⟨areaIndex (3,5,8),true,(49897/250000)⟩⟩, .regular ⟨.polynomial 62,[11, 548, 557, 37, 45],⟨areaIndex (4,5,8),true,(53053/500000)⟩⟩,
   .regular ⟨.polynomial 15,[558, 42, 21, 549, 46],⟨areaIndex (5,8,9),true,(170593/1000000)⟩⟩, .regular ⟨.polynomial 19,[571, 574, 497, 69, 569, 18, 520],⟨areaIndex (0,3,7),true,(98901/500000)⟩⟩,
   .regular ⟨.polynomial 49,[16, 5, 24, 27, 50, 582, 525],⟨areaIndex (0,2,8),true,(166883/1000000)⟩⟩, .regular ⟨.polynomial 50,[568, 7, 576, 51, 65, 14, 517],⟨areaIndex (0,1,7),true,(116209/500000)⟩⟩,
   .regular ⟨.polynomial 51,[584, 25, 413, 8, 447, 562, 473],⟨areaIndex (0,8,9),true,(61551/500000)⟩⟩, .regular ⟨.polynomial 23,[11, 16, 50, 53, 574, 17, 474],⟨areaIndex (1,4,7),true,(56383/250000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(56383/250000)⟩, ⟨areaIndex (0,8,9),true,(61551/500000)⟩, ⟨areaIndex (0,1,7),true,(116209/500000)⟩,
   ⟨areaIndex (0,2,8),true,(166883/1000000)⟩, ⟨areaIndex (0,3,7),true,(98901/500000)⟩, ⟨areaIndex (5,8,9),true,(170593/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(53053/500000)⟩, ⟨areaIndex (3,5,8),true,(49897/250000)⟩, ⟨areaIndex (1,5,8),true,(31081/200000)⟩,
   ⟨areaIndex (0,5,8),true,(100273/1000000)⟩, ⟨areaIndex (0,2,5),true,(26327/125000)⟩, ⟨areaIndex (2,3,7),false,(5193/20000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 74,[37, 53, 12, 564, 34, 54, 28],⟨areaIndex (1,4,8),false,(160881/500000)⟩⟩, .regular ⟨.polynomial 74,[13, 565, 35, 55, 574, 29, 54],⟨areaIndex (1,3,8),true,(247879/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[594, 15, 23, 16, 70, 19, 527],⟨areaIndex (0,2,7),true,(215449/1000000)⟩⟩, .regular ⟨.polynomial 53,[23, 9, 31, 576, 57, 37, 532],⟨areaIndex (2,4,8),true,(81827/500000)⟩⟩,
   .regular ⟨.polynomial 66,[23, 583, 28, 17, 71, 563, 550],⟨areaIndex (4,7,9),true,(65803/500000)⟩⟩, .regular ⟨.polynomial 54,[7, 584, 576],⟨areaIndex (0,1,9),true,(209209/500000)⟩⟩,
   .regular ⟨.polynomial 75,[3, 10, 575],⟨areaIndex (0,2,3),true,(506251/1000000)⟩⟩, .regular ⟨.polynomial 64,[10, 591, 3],⟨areaIndex (0,2,4),true,(423537/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[551, 587, 21],⟨areaIndex (0,2,7),false,(103429/250000)⟩⟩, .regular ⟨.polynomial 67,[6, 588, 22],⟨areaIndex (0,2,9),true,(41327/100000)⟩⟩,
   .regular ⟨.polynomial 28,[596, 19, 17],⟨areaIndex (0,3,5),true,(392861/1000000)⟩⟩, .regular ⟨.polynomial 76,[595, 12, 52],⟨areaIndex (0,4,9),true,(77871/200000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(77871/200000)⟩, ⟨areaIndex (0,3,5),true,(392861/1000000)⟩, ⟨areaIndex (0,2,9),true,(41327/100000)⟩,
   ⟨areaIndex (0,2,7),false,(103429/250000)⟩, ⟨areaIndex (0,2,4),true,(423537/1000000)⟩, ⟨areaIndex (0,2,3),true,(506251/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(209209/500000)⟩, ⟨areaIndex (4,7,9),true,(65803/500000)⟩, ⟨areaIndex (2,4,8),true,(81827/500000)⟩,
   ⟨areaIndex (0,2,7),true,(215449/1000000)⟩, ⟨areaIndex (1,3,8),true,(247879/1000000)⟩, ⟨areaIndex (1,4,8),false,(160881/500000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 63,[21, 57, 567],⟨areaIndex (0,5,7),true,(76313/250000)⟩⟩, .regular ⟨.polynomial 29,[22, 14, 18],⟨areaIndex (0,5,9),true,(24623/62500)⟩⟩,
   .regular ⟨.polynomial 30,[28, 589, 583],⟨areaIndex (1,2,3),true,(340889/1000000)⟩⟩, .regular ⟨.polynomial 68,[546, 540, 42],⟨areaIndex (1,2,5),false,(37481/62500)⟩⟩,
   .regular ⟨.polynomial 68,[70, 541, 43],⟨areaIndex (1,2,9),true,(48019/500000)⟩⟩, .regular ⟨.polynomial 55,[590, 25, 23],⟨areaIndex (1,4,5),true,(354511/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[18, 589, 13],⟨areaIndex (1,4,9),true,(225069/500000)⟩⟩, .regular ⟨.polynomial 56,[27, 66, 574],⟨areaIndex (1,5,7),true,(420453/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[495, 589, 37],⟨areaIndex (3,5,7),false,(123711/250000)⟩⟩, .regular ⟨.polynomial 77,[496, 544, 48],⟨areaIndex (3,5,9),false,(230691/500000)⟩⟩,
   .regular ⟨.polynomial 57,[18, 586, 28],⟨areaIndex (2,4,5),true,(9069/25000)⟩⟩, .regular ⟨.polynomial 78,[589, 36, 18],⟨areaIndex (2,4,9),true,(329427/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(329427/1000000)⟩, ⟨areaIndex (2,4,5),true,(9069/25000)⟩, ⟨areaIndex (3,5,9),false,(230691/500000)⟩,
   ⟨areaIndex (3,5,7),false,(123711/250000)⟩, ⟨areaIndex (1,5,7),true,(420453/1000000)⟩, ⟨areaIndex (1,4,9),true,(225069/500000)⟩,
   ⟨areaIndex (1,4,5),true,(354511/1000000)⟩, ⟨areaIndex (1,2,9),true,(48019/500000)⟩, ⟨areaIndex (1,2,5),false,(37481/62500)⟩,
   ⟨areaIndex (1,2,3),true,(340889/1000000)⟩, ⟨areaIndex (0,5,9),true,(24623/62500)⟩, ⟨areaIndex (0,5,7),true,(76313/250000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 35,[41, 544, 37],⟨areaIndex (5,7,9),false,(46367/125000)⟩⟩, .regular ⟨.polynomial 36,[67, 38, 71],⟨areaIndex (2,8,9),true,(170631/500000)⟩⟩,
   .regular ⟨.polynomial 38,[11],⟨areaIndex (1,2,5),true,(340889/1000000)⟩⟩, .regular ⟨.polynomial 39,[55],⟨areaIndex (3,4,5),false,(9767/40000)⟩⟩,
   .regular ⟨.polynomial 70,[47],⟨areaIndex (2,4,5),false,(159017/250000)⟩⟩, .regular ⟨.polynomial 70,[6],⟨areaIndex (2,3,4),false,(15931/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,1,4, false⟩,[577, 601, 609, 32, 55, 556],⟨areaIndex (1,4,7),false,(518867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,4, false⟩,[578, 602, 610, 33, 23, 46, 553],⟨areaIndex (2,4,7),false,(330693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[579, 603, 611, 34, 42, 5, 552],⟨areaIndex (2,5,7),false,(478389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[576, 46, 612, 30, 57, 52, 593],⟨areaIndex (3,4,7),true,(8897/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[577, 47, 613, 31, 23, 62, 536],⟨areaIndex (3,5,7),true,(270937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[578, 48, 614, 32, 621, 78, 450],⟨areaIndex (3,7,8),true,(19501/125000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(19501/125000)⟩, ⟨areaIndex (3,5,7),true,(270937/1000000)⟩, ⟨areaIndex (3,4,7),true,(8897/50000)⟩,
   ⟨areaIndex (2,5,7),false,(478389/1000000)⟩, ⟨areaIndex (2,4,7),false,(330693/1000000)⟩, ⟨areaIndex (1,4,7),false,(518867/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(15931/25000)⟩, ⟨areaIndex (2,4,5),false,(159017/250000)⟩, ⟨areaIndex (3,4,5),false,(9767/40000)⟩,
   ⟨areaIndex (1,2,5),true,(340889/1000000)⟩, ⟨areaIndex (2,8,9),true,(170631/500000)⟩, ⟨areaIndex (5,7,9),false,(46367/125000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[579, 49, 615, 33, 22, 63],⟨areaIndex (5,7,9),true,(87229/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[578, 44, 46, 623, 39, 612, 17],⟨areaIndex (1,7,8),true,(172147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[579, 45, 47, 624, 32, 612, 67],⟨areaIndex (1,8,9),true,(185179/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[580, 46, 48, 625, 618, 598, 2],⟨areaIndex (7,8,9),true,(12911/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[574, 609, 615, 54, 65, 32, 64],⟨areaIndex (0,4,7),true,(343927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[575, 610, 616, 55, 72, 44, 627],⟨areaIndex (0,7,8),true,(112003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[576, 611, 617, 56, 24, 19, 604],⟨areaIndex (4,5,7),true,(229/1250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[577, 612, 618, 57, 616, 39, 77],⟨areaIndex (4,7,8),true,(24911/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[571, 50, 52, 617, 29, 63, 72],⟨areaIndex (2,3,8),true,(402279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[572, 51, 53, 618, 59, 611, 62],⟨areaIndex (2,7,8),true,(66589/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,0,1, true⟩,[516, 601, 8, 54, 594, 559],⟨areaIndex (0,1,8),false,(333477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,1,5, false⟩,[517, 602, 9, 55, 517],⟨areaIndex (1,5,8),false,(48599/125000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(48599/125000)⟩, ⟨areaIndex (0,1,8),false,(333477/1000000)⟩, ⟨areaIndex (2,7,8),true,(66589/500000)⟩,
   ⟨areaIndex (2,3,8),true,(402279/1000000)⟩, ⟨areaIndex (4,7,8),true,(24911/200000)⟩, ⟨areaIndex (4,5,7),true,(229/1250)⟩,
   ⟨areaIndex (0,7,8),true,(112003/1000000)⟩, ⟨areaIndex (0,4,7),true,(343927/1000000)⟩, ⟨areaIndex (7,8,9),true,(12911/125000)⟩,
   ⟨areaIndex (1,8,9),true,(185179/500000)⟩, ⟨areaIndex (1,7,8),true,(172147/1000000)⟩, ⟨areaIndex (5,7,9),true,(87229/500000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,2,5, false⟩,[518, 603, 10, 56, 21, 15],⟨areaIndex (2,5,8),false,(117971/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[519, 604, 11, 57, 30, 605, 44],⟨areaIndex (4,8,9),true,(173281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,8, false⟩,[86, 10, 621, 12, 3, 88],⟨areaIndex (0,7,8),false,(9223/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[526, 16, 68, 620, 597, 40],⟨areaIndex (0,3,7),false,(414551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,9, false⟩,[527, 17, 69, 621, 595, 501, 38],⟨areaIndex (0,7,9),false,(228469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[528, 18, 70, 622, 38, 26],⟨areaIndex (1,2,7),true,(30981/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,3, false⟩,[529, 19, 71, 623, 588, 630],⟨areaIndex (1,3,7),false,(109779/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[530, 20, 72, 624, 25, 27],⟨areaIndex (3,4,7),false,(74541/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[531, 21, 73, 625, 27, 28],⟨areaIndex (4,5,7),false,(432949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[532, 64, 621, 12, 42, 30],⟨areaIndex (1,2,8),true,(93073/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[533, 65, 622, 13, 28, 30],⟨areaIndex (3,4,8),false,(198783/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[534, 66, 623, 14, 534],⟨areaIndex (3,5,8),false,(411721/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(411721/1000000)⟩, ⟨areaIndex (3,4,8),false,(198783/500000)⟩, ⟨areaIndex (1,2,8),true,(93073/500000)⟩,
   ⟨areaIndex (4,5,7),false,(432949/1000000)⟩, ⟨areaIndex (3,4,7),false,(74541/200000)⟩, ⟨areaIndex (1,3,7),false,(109779/500000)⟩,
   ⟨areaIndex (1,2,7),true,(30981/200000)⟩, ⟨areaIndex (0,7,9),false,(228469/1000000)⟩, ⟨areaIndex (0,3,7),false,(414551/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(9223/31250)⟩, ⟨areaIndex (4,8,9),true,(173281/1000000)⟩, ⟨areaIndex (2,5,8),false,(117971/500000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,4,5, true⟩,[535, 67, 624, 15, 31, 32],⟨areaIndex (4,5,8),false,(78443/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,5,9, false⟩,[536, 68, 625, 16, 581, 563],⟨areaIndex (5,8,9),false,(86851/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,8, true⟩,[92, 26, 16, 631, 97, 3],⟨areaIndex (4,7,8),false,(13137/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[30, 618, 17, 627, 607, 54],⟨areaIndex (0,2,8),false,(204531/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,3, true⟩,[31, 619, 18, 628, 57, 605, 68],⟨areaIndex (0,3,8),false,(12527/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[32, 620, 19, 629, 75, 52],⟨areaIndex (0,5,8),true,(50143/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,9, true⟩,[33, 621, 20, 630, 56, 601, 645],⟨areaIndex (0,8,9),false,(43953/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[34, 622, 21, 631, 51, 599],⟨areaIndex (1,2,8),false,(42711/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,3, true⟩,[35, 623, 22, 632, 53, 597, 643],⟨areaIndex (1,3,8),false,(519667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,7, true⟩,[36, 624, 23, 633, 15, 539],⟨areaIndex (1,7,8),false,(369571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,9, true⟩,[37, 625, 24, 634, 53, 595, 582],⟨areaIndex (1,8,9),false,(15289/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[38, 626, 25, 635, 42, 637],⟨areaIndex (2,4,8),false,(370683/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(370683/1000000)⟩, ⟨areaIndex (1,8,9),false,(15289/25000)⟩, ⟨areaIndex (1,7,8),false,(369571/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(519667/1000000)⟩, ⟨areaIndex (1,2,8),false,(42711/100000)⟩, ⟨areaIndex (0,8,9),false,(43953/125000)⟩,
   ⟨areaIndex (0,5,8),true,(50143/500000)⟩, ⟨areaIndex (0,3,8),false,(12527/40000)⟩, ⟨areaIndex (0,2,8),false,(204531/500000)⟩,
   ⟨areaIndex (4,7,8),false,(13137/40000)⟩, ⟨areaIndex (5,8,9),false,(86851/250000)⟩, ⟨areaIndex (4,5,8),false,(78443/250000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,2,7, true⟩,[39, 627, 26, 636, 39],⟨areaIndex (2,7,8),false,(292389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[40, 628, 27, 637, 92, 635, 39],⟨areaIndex (3,4,8),true,(81091/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[41, 629, 28, 638, 102, 39],⟨areaIndex (3,5,8),true,(39921/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,7, false⟩,[42, 630, 29, 639, 644, 54],⟨areaIndex (3,7,8),false,(284367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[43, 631, 30, 640, 53, 33],⟨areaIndex (4,5,8),true,(21227/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[44, 632, 31, 641, 104, 40],⟨areaIndex (5,8,9),true,(85303/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,9, false⟩,[598, 41, 91, 95, 600, 594],⟨areaIndex (4,7,9),false,(5469/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[599, 1, 53, 643, 674, 671, 73],⟨areaIndex (0,1,8),true,(131071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[600, 2, 54, 644, 53, 109],⟨areaIndex (1,5,8),true,(6217/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[601, 3, 55, 645, 556, 649],⟨areaIndex (2,3,8),false,(37209/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[602, 4, 56, 646, 602],⟨areaIndex (2,8,9),false,(531307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,9, false⟩,[603, 5, 57, 647, 606, 61],⟨areaIndex (3,8,9),false,(7273/20000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(7273/20000)⟩, ⟨areaIndex (2,8,9),false,(531307/1000000)⟩, ⟨areaIndex (2,3,8),false,(37209/62500)⟩,
   ⟨areaIndex (1,5,8),true,(6217/40000)⟩, ⟨areaIndex (0,1,8),true,(131071/1000000)⟩, ⟨areaIndex (4,7,9),false,(5469/15625)⟩,
   ⟨areaIndex (5,8,9),true,(85303/500000)⟩, ⟨areaIndex (4,5,8),true,(21227/200000)⟩, ⟨areaIndex (3,7,8),false,(284367/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(39921/200000)⟩, ⟨areaIndex (3,4,8),true,(81091/500000)⟩, ⟨areaIndex (2,7,8),false,(292389/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(47948402807/125000000000)⟩, ⟨areaIndex (0,1,3),true,(368531/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(91666013887/125000000000)⟩, ⟨areaIndex (0,1,4),true,(63409/200000)⟩, ⟨areaIndex (0,1,4),false,(142013304053/250000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(66478810689/250000000000)⟩, ⟨areaIndex (0,1,7),true,(116209/500000)⟩,
   ⟨areaIndex (0,1,7),false,(443159/1000000)⟩, ⟨areaIndex (0,1,8),true,(131071/1000000)⟩, ⟨areaIndex (0,1,8),false,(333477/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(209209/500000)⟩, ⟨areaIndex (0,1,9),false,(629158344413/1000000000000)⟩, ⟨areaIndex (0,2,3),true,(506251/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(208415957147/250000000000)⟩, ⟨areaIndex (0,2,4),true,(423537/1000000)⟩, ⟨areaIndex (0,2,4),false,(89850755443/125000000000)⟩,
   ⟨areaIndex (0,2,5),true,(26327/125000)⟩, ⟨areaIndex (0,2,5),false,(268845483909/500000000000)⟩, ⟨areaIndex (0,2,7),true,(215449/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(103429/250000)⟩, ⟨areaIndex (0,2,8),true,(166883/1000000)⟩, ⟨areaIndex (0,2,8),false,(204531/500000)⟩,
   ⟨areaIndex (0,2,9),true,(41327/100000)⟩, ⟨areaIndex (0,2,9),false,(305768315509/500000000000)⟩, ⟨areaIndex (0,3,4),true,(174087/500000)⟩,
   ⟨areaIndex (0,3,4),false,(120028254307/200000000000)⟩, ⟨areaIndex (0,3,5),true,(392861/1000000)⟩, ⟨areaIndex (0,3,5),false,(368167/500000)⟩,
   ⟨areaIndex (0,3,7),true,(98901/500000)⟩, ⟨areaIndex (0,3,7),false,(414551/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),false,(12527/40000)⟩, ⟨areaIndex (0,3,9),true,(36819/200000)⟩, ⟨areaIndex (0,3,9),false,(102471/200000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),false,(252897962137/500000000000)⟩, ⟨areaIndex (0,4,7),true,(343927/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(574479/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),false,(84316698039/250000000000)⟩,
   ⟨areaIndex (0,4,9),true,(77871/200000)⟩, ⟨areaIndex (0,4,9),false,(696385535979/1000000000000)⟩, ⟨areaIndex (0,5,7),true,(76313/250000)⟩,
   ⟨areaIndex (0,5,7),false,(557957/1000000)⟩, ⟨areaIndex (0,5,8),true,(50143/500000)⟩, ⟨areaIndex (0,5,8),false,(176489/500000)⟩,
   ⟨areaIndex (0,5,9),true,(24623/62500)⟩, ⟨areaIndex (0,5,9),false,(368167/500000)⟩, ⟨areaIndex (0,7,8),true,(112003/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(9223/31250)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),false,(228469/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(61551/500000)⟩, ⟨areaIndex (0,8,9),false,(43953/125000)⟩, ⟨areaIndex (1,2,3),true,(340889/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(273880441/500000000)⟩, ⟨areaIndex (1,2,4),true,(54611/200000)⟩, ⟨areaIndex (1,2,4),false,(301963/500000)⟩,
   ⟨areaIndex (1,2,5),true,(340889/1000000)⟩, ⟨areaIndex (1,2,5),false,(37481/62500)⟩, ⟨areaIndex (1,2,7),true,(30981/200000)⟩,
   ⟨areaIndex (1,2,7),false,(77902528481/250000000000)⟩, ⟨areaIndex (1,2,8),true,(93073/500000)⟩, ⟨areaIndex (1,2,8),false,(42711/100000)⟩,
   ⟨areaIndex (1,2,9),true,(48019/500000)⟩, ⟨areaIndex (1,2,9),false,(177454294247/500000000000)⟩, ⟨areaIndex (1,3,4),true,(345239/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(373393750851/500000000000)⟩, ⟨areaIndex (1,3,5),true,(193327365303/250000000000)⟩, ⟨areaIndex (1,3,5),false,(988254007/1000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),false,(109779/500000)⟩, ⟨areaIndex (1,3,8),true,(247879/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(519667/1000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,9),false,(89528810229/200000000000)⟩,
   ⟨areaIndex (1,4,5),true,(354511/1000000)⟩, ⟨areaIndex (1,4,5),false,(686911/1000000)⟩, ⟨areaIndex (1,4,7),true,(56383/250000)⟩,
   ⟨areaIndex (1,4,7),false,(518867/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),false,(160881/500000)⟩,
   ⟨areaIndex (1,4,9),true,(225069/500000)⟩, ⟨areaIndex (1,4,9),false,(80317672779/100000000000)⟩, ⟨areaIndex (1,5,7),true,(420453/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(653939/1000000)⟩, ⟨areaIndex (1,5,8),true,(6217/40000)⟩, ⟨areaIndex (1,5,8),false,(48599/125000)⟩,
   ⟨areaIndex (1,5,9),true,(140627/200000)⟩, ⟨areaIndex (1,5,9),false,(947922182369/1000000000000)⟩, ⟨areaIndex (1,7,8),true,(172147/1000000)⟩,
   ⟨areaIndex (1,7,8),false,(369571/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,9),false,(52329/200000)⟩,
   ⟨areaIndex (1,8,9),true,(185179/500000)⟩, ⟨areaIndex (1,8,9),false,(15289/25000)⟩, ⟨areaIndex (2,3,4),true,(90983/250000)⟩,
   ⟨areaIndex (2,3,4),false,(15931/25000)⟩, ⟨areaIndex (2,3,5),true,(30233/40000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,7),false,(5193/20000)⟩, ⟨areaIndex (2,3,8),true,(402279/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(37209/62500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(25751679597/100000000000)⟩,
   ⟨areaIndex (2,4,5),true,(9069/25000)⟩, ⟨areaIndex (2,4,5),false,(159017/250000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),false,(330693/1000000)⟩, ⟨areaIndex (2,4,8),true,(81827/500000)⟩, ⟨areaIndex (2,4,8),false,(370683/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(329427/1000000)⟩, ⟨areaIndex (2,4,9),false,(615673875903/1000000000000)⟩, ⟨areaIndex (2,5,7),true,(79789/250000)⟩,
   ⟨areaIndex (2,5,7),false,(478389/1000000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),false,(117971/500000)⟩,
   ⟨areaIndex (2,5,9),true,(140627/200000)⟩, ⟨areaIndex (2,5,9),false,(397456166617/500000000000)⟩, ⟨areaIndex (2,7,8),true,(66589/500000)⟩,
   ⟨areaIndex (2,7,8),false,(292389/1000000)⟩, ⟨areaIndex (2,7,9),true,(104821/1000000)⟩, ⟨areaIndex (2,7,9),false,(24431338327/100000000000)⟩,
   ⟨areaIndex (2,8,9),true,(170631/500000)⟩, ⟨areaIndex (2,8,9),false,(531307/1000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(9767/40000)⟩, ⟨areaIndex (3,4,7),true,(8897/50000)⟩, ⟨areaIndex (3,4,7),false,(74541/200000)⟩,
   ⟨areaIndex (3,4,8),true,(81091/500000)⟩, ⟨areaIndex (3,4,8),false,(198783/500000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),false,(73003196271/200000000000)⟩, ⟨areaIndex (3,5,7),true,(270937/1000000)⟩, ⟨areaIndex (3,5,7),false,(123711/250000)⟩,
   ⟨areaIndex (3,5,8),true,(39921/200000)⟩, ⟨areaIndex (3,5,8),false,(411721/1000000)⟩, ⟨areaIndex (3,5,9),true,(131047/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(230691/500000)⟩, ⟨areaIndex (3,7,8),true,(19501/125000)⟩, ⟨areaIndex (3,7,8),false,(284367/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),false,(9194620359/40000000000)⟩, ⟨areaIndex (3,8,9),true,(27673/200000)⟩,
   ⟨areaIndex (3,8,9),false,(7273/20000)⟩, ⟨areaIndex (4,5,7),true,(229/1250)⟩, ⟨areaIndex (4,5,7),false,(432949/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(21227/200000)⟩, ⟨areaIndex (4,5,8),false,(78443/250000)⟩, ⟨areaIndex (4,5,9),true,(125760542669/1000000000000)⟩,
   ⟨areaIndex (4,5,9),false,(237815164959/500000000000)⟩, ⟨areaIndex (4,7,8),true,(24911/200000)⟩, ⟨areaIndex (4,7,8),false,(13137/40000)⟩,
   ⟨areaIndex (4,7,9),true,(65803/500000)⟩, ⟨areaIndex (4,7,9),false,(5469/15625)⟩, ⟨areaIndex (4,8,9),true,(173281/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(233073/500000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),false,(92389/500000)⟩,
   ⟨areaIndex (5,7,9),true,(87229/500000)⟩, ⟨areaIndex (5,7,9),false,(46367/125000)⟩, ⟨areaIndex (5,8,9),true,(85303/500000)⟩,
   ⟨areaIndex (5,8,9),false,(86851/250000)⟩, ⟨areaIndex (7,8,9),true,(12911/125000)⟩, ⟨areaIndex (7,8,9),false,(195063/1000000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replay_sound hs hx hr hb0 steps0_checked
  have hb2 := replay_sound hs hx hr hb1 steps1_checked
  have hb3 := replay_sound hs hx hr hb2 steps2_checked
  have hb4 := replay_sound hs hx hr hb3 steps3_checked
  have hb5 := replay_sound hs hx hr hb4 steps4_checked
  have hb6 := replay_sound hs hx hr hb5 steps5_checked
  have hb7 := replay_sound hs hx hr hb6 steps6_checked
  have hb8 := replay_sound hs hx hr hb7 steps7_checked
  have hb9 := replay_sound hs hx hr hb8 steps8_checked
  have hb10 := replay_sound hs hx hr hb9 steps9_checked
  have hb11 := replay_sound hs hx hr hb10 steps10_checked
  have hb12 := replay_sound hs hx hr hb11 steps11_checked
  have hb13 := replay_sound hs hx hr hb12 steps12_checked
  have hb14 := replay_sound hs hx hr hb13 steps13_checked
  have hb15 := replay_sound hs hx hr hb14 steps14_checked
  have hb16 := replay_sound hs hx hr hb15 steps15_checked
  have hb17 := replay_sound hs hx hr hb16 steps16_checked
  have hb18 := replay_sound hs hx hr hb17 steps17_checked
  have hb19 := replay_sound hs hx hr hb18 steps18_checked
  have hb20 := replay_sound hs hx hr hb19 steps19_checked
  have hb21 := replay_sound hs hx hr hb20 steps20_checked
  have hb22 := replay_sound hs hx hr hb21 steps21_checked
  have hb23 := replay_sound hs hx hr hb22 steps22_checked
  have hb24 := replay_sound hs hx hr hb23 steps23_checked
  have hb25 := replay_sound hs hx hr hb24 steps24_checked
  have hb26 := replay_sound hs hx hr hb25 steps25_checked
  have hb27 := replay_sound hs hx hr hb26 steps26_checked
  have hb28 := replay_sound hs hx hr hb27 steps27_checked
  have hb29 := replay_sound hs hx hr hb28 steps28_checked
  have hb30 := replay_sound hs hx hr hb29 steps29_checked
  have hb31 := replay_sound hs hx hr hb30 steps30_checked
  have hb32 := replay_sound hs hx hr hb31 steps31_checked
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hsub : exported.all (state49.contains) = true := by decide +kernel
  intro e he
  exact hb50 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmpppmStage1
