module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmpmpppmpLm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpppmplmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((32311/250000),(119579/250000)), ((81561/500000),(201211/500000)), ((585909/1000000),(880363/1000000)), ((647649/1000000),(907/1000)), ((128879/500000),(123409/250000)), ((32599/50000),(1)), ((24081/62500),(673213/1000000)), ((129663/1000000),(33771/125000)), ((481621/1000000),(880363/1000000)), ((39841/100000),(381357/500000)), ((106801/1000000),(2397/6250)), ((199989/500000),(812349/1000000)), ((398503/500000),(1)), ((32413/250000),(142589/250000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) true, Bracket.fact (1,3,6) false,
   Bracket.fact (0,4,6) false, Bracket.fact (0,3,6) false, Bracket.fact (1,4,6) false,
   Bracket.fact (1,5,6) false, Bracket.fact (3,5,6) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,6,7) true, Bracket.fact (0,6,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,6,8) true, Bracket.fact (3,6,8) false,
   Bracket.fact (4,6,8) false, Bracket.fact (4,6,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,9) true, Bracket.fact (6,7,8) true,
   Bracket.fact (6,8,9) false, Bracket.fact (2,4,6) true, Bracket.fact (2,6,7) false,
   Bracket.fact (6,7,9) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,7) true,
   Bracket.fact (5,6,8) true, Bracket.fact (1,6,7) true, Bracket.fact (3,6,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (5,6,9),false,(5506225667/7812500000)⟩, ⟨areaIndex (4,6,9),false,(295602369541/500000000000)⟩, ⟨areaIndex (4,5,9),false,(18933122019/31250000000)⟩,
   ⟨areaIndex (4,5,6),false,(61515757859/125000000000)⟩, ⟨areaIndex (3,5,9),false,(398113221/500000000)⟩, ⟨areaIndex (3,4,6),false,(317069820777/500000000000)⟩,
   ⟨areaIndex (2,5,9),false,(187066928401/250000000000)⟩, ⟨areaIndex (2,4,5),false,(31411236527/50000000000)⟩, ⟨areaIndex (2,3,9),false,(80473202667/250000000000)⟩,
   ⟨areaIndex (2,3,5),false,(945510463/1000000000)⟩, ⟨areaIndex (1,4,9),false,(51538015833/62500000000)⟩, ⟨areaIndex (1,4,5),false,(123409/250000)⟩,
   ⟨areaIndex (1,3,8),false,(376785068861/500000000000)⟩, ⟨areaIndex (1,3,5),false,(492414827/500000000)⟩, ⟨areaIndex (1,3,4),false,(193896772309/250000000000)⟩,
   ⟨areaIndex (1,2,9),false,(102270676949/250000000000)⟩, ⟨areaIndex (1,2,5),false,(717241/1000000)⟩, ⟨areaIndex (1,2,4),false,(717241/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(650537587/1000000000)⟩, ⟨areaIndex (0,5,9),false,(217689/250000)⟩, ⟨areaIndex (0,4,9),false,(54415677171/62500000000)⟩,
   ⟨areaIndex (0,4,6),false,(293048129213/500000000000)⟩, ⟨areaIndex (0,4,5),false,(26864781801/62500000000)⟩, ⟨areaIndex (0,3,6),false,(159312160423/250000000000)⟩,
   ⟨areaIndex (0,3,5),false,(217689/250000)⟩, ⟨areaIndex (0,3,4),false,(73713296401/100000000000)⟩, ⟨areaIndex (0,2,4),false,(207595213903/250000000000)⟩,
   ⟨areaIndex (0,2,3),false,(213928383073/250000000000)⟩, ⟨areaIndex (0,1,9),false,(6441936511/12500000000)⟩, ⟨areaIndex (0,1,5),false,(43801421379/125000000000)⟩,
   ⟨areaIndex (0,1,4),false,(55756389453/125000000000)⟩, ⟨areaIndex (0,1,3),false,(81353484081/125000000000)⟩, ⟨areaIndex (0,1,2),false,(85766961539/250000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
   ⟨areaIndex (5,6,7),true,(279/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,6),true,(347/500)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(93/1000)⟩,
   ⟨areaIndex (2,6,8),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(370100354823/1000000000000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(42819943477/125000000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,6),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(257423451/500000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(279/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(19379384061/62500000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(107237281571/250000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(13269190097/125000000000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,6,9) true false
      [((1),[6, 13]), ((-1),[5, 6]), ((-1),[7, 12]), ((1),[5, 12])] (5506225667/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,6,9) true false
      [((1),[6, 13]), ((-1),[6]), ((-1),[4, 13]), ((-1),[7, 12]), ((1),[4, 7]), ((1),[12])] (295602369541/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (18933122019/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,6) true false
      [((-1),[4, 7]), ((-1),[5, 6]), ((1),[4, 5]), ((1),[6])] (61515757859/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (398113221/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,6) true false
      [((1),[4, 7]), ((-1),[3, 4]), ((-1),[7]), ((-1),[6]), ((1),[]), ((1),[3, 6])] (317069820777/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (187066928401/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (31411236527/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (80473202667/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (945510463/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (51538015833/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (123409/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (376785068861/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (492414827/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (193896772309/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (102270676949/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (717241/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (717241/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (650537587/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (217689/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (54415677171/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,6) false false
      [((-1),[4, 7]), ((1),[0, 4]), ((1),[6]), ((-1),[0, 6])] (293048129213/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (26864781801/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,6) false false
      [((-1),[7]), ((1),[0]), ((1),[3, 6]), ((-1),[0, 6])] (159312160423/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (217689/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (73713296401/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (207595213903/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (213928383073/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (6441936511/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (43801421379/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (55756389453/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (81353484081/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (85766961539/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,6) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (370100354823/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (42819943477/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (257423451/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (19379384061/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (107237281571/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (13269190097/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,1,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,4,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (1,2,3) 6

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (1,2,5) 6

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .fan (2,4,5) 8

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨1,2,3,4,6⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨1,2,3,5,6⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,0,5,6,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨5,0,1,3,6⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨5,3,6,8,9⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨6,1,2,3,5⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 0 3 1 2 4 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 1 3 0 2 4 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 1 4 0 5 6 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 1 4 2 5 8 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 1 4 5 6 7 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 1 6 0 2 3 4

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 1 8 0 2 4 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 1 8 0 2 4 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 2 5 0 1 4 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 2 6 1 3 4 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 2 7 0 1 4 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 2 7 1 4 8 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 4 7 2 3 5 6

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 4 8 0 1 2 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 4 8 1 3 5 6

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 6 7 0 1 4 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,1,3,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,1,4,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,2,3,7)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,3,4,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,3,5,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (1,2,3,6)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (1,2,4,6)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (1,2,5,6)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (1,3,7,8)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (2,4,5,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (2,5,7,8)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (2,5,8,9)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (4,5,6,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (5,6,7,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def terms52 : SignedPoly := [((1),[(1,2,8),(0,1,2)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(0,2,8)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 8) (c := 5) (d := 0) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms53 : SignedPoly := [((1),[(1,2,7),(1,2,9)]), ((-1023/1000),[(1,2,7)]), ((-1023/1000),[(1,7,9)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 7) (c := 3) (d := 9) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms54 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms55 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms56 : SignedPoly := [((-1),[(0,4,7),(0,1,4)]), ((20164/15625),[(0,4,7)]), ((-20164/15625),[(1,4,7)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 7) (e := 4) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 7) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 7) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms57 : SignedPoly := [((-1),[(0,4,9),(0,1,4)]), ((20164/15625),[(0,4,9)]), ((-20164/15625),[(1,4,9)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 9) (e := 4) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (38/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation58 : Relation := .fan (0,2,4) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (0,3,4) 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (0,3,5) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (1,2,7) 6

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (1,2,8) 6

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (1,3,8) 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (1,5,7) 8

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .fan (2,4,9) 7

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .fan (2,5,7) 8

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .fan (2,5,9) 8

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .fan (3,5,9) 7

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .fan (5,6,7) 8

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨0,4,7,8,9⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨4,0,1,7,8⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨5,0,1,2,7⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨5,3,6,7,8⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨7,0,1,2,3⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨8,0,1,2,4⟩

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 1 7 2 3 5 9

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 2 5 0 1 3 7

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .six 6 7 0 1 3 5

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .affine (0,4,7,8)

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .affine (1,2,5,8)

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .affine (1,4,7,9)

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .fan (0,4,7) 8

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .fan (4,8,9) 7

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .plucker ⟨8,1,2,4,9⟩

def clause85 : Clause := [(relation85.index facts true).getD []]

def terms86 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause86 : Clause := [(terms86.index facts).getD []]

theorem clause86_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause86).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms86 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms86,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation87 : Relation := .six 1 6 0 2 4 7

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .six 2 6 1 4 8 9

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .affine (0,2,4,8)

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .affine (3,5,7,9)

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .fan (0,3,9) 7

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .six 2 5 0 3 8 9

def clause92 : Clause := [(relation92.index facts true).getD []]

def terms93 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause93 : Clause := [(terms93.index facts).getD []]

theorem clause93_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause93).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms93 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms93,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation94 : Relation := .affine (1,4,5,8)

def clause94 : Clause := [(relation94.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   clause52_holds S hs,
   clause53_holds S hs,
   clause54_holds S hs,
   clause55_holds S hs,
   clause56_holds S hs,
   clause57_holds S hs,
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   clause86_holds S hs,
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   clause93_holds S hs,
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[92, 86, 67],⟨areaIndex (0,1,3),true,(292153/1000000)⟩⟩, .regular ⟨.polynomial 1,[31, 84, 67],⟨areaIndex (0,1,8),false,(65013/250000)⟩⟩,
   .regular ⟨.polynomial 2,[22, 86, 43],⟨areaIndex (0,7,9),false,(498651/1000000)⟩⟩, .regular ⟨.polynomial 3,[21, 77, 71],⟨areaIndex (2,3,6),false,(232269/500000)⟩⟩,
   .regular ⟨.polynomial 4,[20, 78, 62],⟨areaIndex (1,5,6),false,(531241/1000000)⟩⟩, .regular ⟨.polynomial 5,[12, 62, 48],⟨areaIndex (2,4,8),false,(17689/40000)⟩⟩,
   .regular ⟨.polynomial 6,[102, 88, 101, 95, 32],⟨areaIndex (0,1,9),true,(27243/250000)⟩⟩, .regular ⟨.polynomial 7,[83, 75, 81, 77, 25],⟨areaIndex (1,4,6),true,(113487/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[83, 76, 82, 77, 26],⟨areaIndex (1,5,6),true,(69549/500000)⟩⟩, .regular ⟨.polynomial 9,[97, 76, 95, 79, 40],⟨areaIndex (3,4,7),true,(29469/250000)⟩⟩,
   .regular ⟨.polynomial 10,[97, 57, 96, 60, 33],⟨areaIndex (3,5,7),true,(141999/1000000)⟩⟩, .regular ⟨.polynomial 11,[88, 0, 78, 73, 24],⟨areaIndex (2,3,7),true,(26441/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(26441/250000)⟩, ⟨areaIndex (3,5,7),true,(141999/1000000)⟩, ⟨areaIndex (3,4,7),true,(29469/250000)⟩,
   ⟨areaIndex (1,5,6),true,(69549/500000)⟩, ⟨areaIndex (1,4,6),true,(113487/1000000)⟩, ⟨areaIndex (0,1,9),true,(27243/250000)⟩,
   ⟨areaIndex (2,4,8),false,(17689/40000)⟩, ⟨areaIndex (1,5,6),false,(531241/1000000)⟩, ⟨areaIndex (2,3,6),false,(232269/500000)⟩,
   ⟨areaIndex (0,7,9),false,(498651/1000000)⟩, ⟨areaIndex (0,1,8),false,(65013/250000)⟩, ⟨areaIndex (0,1,3),true,(292153/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[102, 78, 95, 88, 42],⟨areaIndex (2,4,8),true,(36901/250000)⟩⟩, .regular ⟨.polynomial 13,[101, 79, 96, 83, 43],⟨areaIndex (3,4,8),true,(21499/125000)⟩⟩,
   .regular ⟨.polynomial 14,[108, 76, 101, 89, 27],⟨areaIndex (0,2,5),true,(2259/15625)⟩⟩, .regular ⟨.polynomial 15,[109, 65, 102, 6, 28],⟨areaIndex (0,5,6),true,(52471/500000)⟩⟩,
   .regular ⟨.polynomial 16,[91, 65, 85, 73, 25],⟨areaIndex (1,5,8),true,(95703/1000000)⟩⟩, .regular ⟨.polynomial 17,[67, 52, 65, 55, 17],⟨areaIndex (3,5,8),true,(12839/100000)⟩⟩,
   .regular ⟨.polynomial 18,[92, 68, 86, 76, 14],⟨areaIndex (1,5,6),true,(39389/250000)⟩⟩, .regular ⟨.polynomial 18,[93, 69, 87, 77, 14],⟨areaIndex (2,3,6),true,(137773/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[104, 56, 101, 61, 17],⟨areaIndex (4,5,7),true,(26017/250000)⟩⟩, .regular ⟨.polynomial 20,[14, 80, 103, 92, 31],⟨areaIndex (0,2,9),true,(115139/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[104, 58, 101, 63, 24],⟨areaIndex (0,7,9),true,(37339/250000)⟩⟩, .regular ⟨.polynomial 22,[99, 109, 83, 22, 96, 111, 50],⟨areaIndex (1,4,7),true,(16317/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(16317/100000)⟩, ⟨areaIndex (0,7,9),true,(37339/250000)⟩, ⟨areaIndex (0,2,9),true,(115139/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(26017/250000)⟩, ⟨areaIndex (2,3,6),true,(137773/1000000)⟩, ⟨areaIndex (1,5,6),true,(39389/250000)⟩,
   ⟨areaIndex (3,5,8),true,(12839/100000)⟩, ⟨areaIndex (1,5,8),true,(95703/1000000)⟩, ⟨areaIndex (0,5,6),true,(52471/500000)⟩,
   ⟨areaIndex (0,2,5),true,(2259/15625)⟩, ⟨areaIndex (3,4,8),true,(21499/125000)⟩, ⟨areaIndex (2,4,8),true,(36901/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[114, 91, 84, 23, 108, 101, 38],⟨areaIndex (0,2,7),true,(18683/100000)⟩⟩, .regular ⟨.polynomial 24,[9, 91, 63, 120, 105, 17, 36],⟨areaIndex (0,6,8),true,(46857/500000)⟩⟩,
   .regular ⟨.polynomial 25,[83, 91, 61, 102, 82, 92, 37],⟨areaIndex (2,8,9),true,(169663/1000000)⟩⟩, .regular ⟨.polynomial 26,[66, 93, 64, 19, 65, 3, 38],⟨areaIndex (6,7,8),true,(26171/250000)⟩⟩,
   .regular ⟨.polynomial 27,[91, 121, 116, 102, 118, 96, 55],⟨areaIndex (1,4,6),true,(6027/50000)⟩⟩, .regular ⟨.polynomial 28,[89, 120, 113, 101, 4, 95, 55],⟨areaIndex (1,7,8),true,(125081/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[89, 121, 112, 102, 8, 96, 56],⟨areaIndex (1,8,9),true,(277319/1000000)⟩⟩, .regular ⟨.polynomial 30,[126, 88, 97, 16, 114, 106, 38],⟨areaIndex (0,1,8),true,(52003/500000)⟩⟩,
   .regular ⟨.polynomial 31,[102, 86, 18, 106, 98, 12, 44],⟨areaIndex (2,4,6),true,(101767/1000000)⟩⟩, .regular ⟨.polynomial 32,[128, 85, 115, 106, 26, 93, 43],⟨areaIndex (0,2,7),true,(55713/200000)⟩⟩,
   .regular ⟨.polynomial 33,[100, 86, 74, 107, 3, 94, 44],⟨areaIndex (2,7,8),true,(68081/500000)⟩⟩, .regular ⟨.polynomial 34,[85, 95, 93, 25, 15, 14, 44],⟨areaIndex (4,6,7),true,(95019/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(95019/1000000)⟩, ⟨areaIndex (2,7,8),true,(68081/500000)⟩, ⟨areaIndex (0,2,7),true,(55713/200000)⟩,
   ⟨areaIndex (2,4,6),true,(101767/1000000)⟩, ⟨areaIndex (0,1,8),true,(52003/500000)⟩, ⟨areaIndex (1,8,9),true,(277319/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(125081/1000000)⟩, ⟨areaIndex (1,4,6),true,(6027/50000)⟩, ⟨areaIndex (6,7,8),true,(26171/250000)⟩,
   ⟨areaIndex (2,8,9),true,(169663/1000000)⟩, ⟨areaIndex (0,6,8),true,(46857/500000)⟩, ⟨areaIndex (0,2,7),true,(18683/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[132, 78, 109, 119, 2, 102, 30],⟨areaIndex (0,1,7),true,(136813/1000000)⟩⟩, .regular ⟨.polynomial 36,[87, 103, 18, 23, 105, 80, 50],⟨areaIndex (4,6,8),true,(50917/500000)⟩⟩,
   .regular ⟨.polynomial 37,[133, 72, 120, 102, 31, 2, 48],⟨areaIndex (0,6,7),true,(30573/250000)⟩⟩, .regular ⟨.polynomial 38,[2, 125, 106],⟨areaIndex (0,1,3),true,(322813/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 123, 106],⟨areaIndex (0,1,4),true,(145003/500000)⟩⟩, .regular ⟨.polynomial 39,[71, 9, 107],⟨areaIndex (0,4,8),false,(124523/500000)⟩⟩,
   .regular ⟨.polynomial 40,[8, 128, 30],⟨areaIndex (0,2,3),true,(477329/1000000)⟩⟩, .regular ⟨.polynomial 41,[128, 126, 29],⟨areaIndex (0,3,4),true,(44749/125000)⟩⟩,
   .regular ⟨.polynomial 42,[129, 124, 26],⟨areaIndex (0,3,5),true,(31439/100000)⟩⟩, .regular ⟨.polynomial 43,[119, 113, 25],⟨areaIndex (1,2,3),true,(323773/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[120, 17, 13],⟨areaIndex (1,2,4),true,(315307/1000000)⟩⟩, .regular ⟨.polynomial 45,[121, 28, 105],⟨areaIndex (1,2,5),true,(85889/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(85889/250000)⟩, ⟨areaIndex (1,2,4),true,(315307/1000000)⟩, ⟨areaIndex (1,2,3),true,(323773/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(31439/100000)⟩, ⟨areaIndex (0,3,4),true,(44749/125000)⟩, ⟨areaIndex (0,2,3),true,(477329/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(124523/500000)⟩, ⟨areaIndex (0,1,4),true,(145003/500000)⟩, ⟨areaIndex (0,1,3),true,(322813/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(30573/250000)⟩, ⟨areaIndex (4,6,8),true,(50917/500000)⟩, ⟨areaIndex (0,1,7),true,(136813/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 46,[115, 18, 94],⟨areaIndex (1,3,8),true,(311081/1000000)⟩⟩, .regular ⟨.polynomial 47,[36, 106, 92],⟨areaIndex (2,4,5),true,(83401/250000)⟩⟩,
   .regular ⟨.polynomial 48,[107, 15, 87],⟨areaIndex (2,5,7),true,(161081/500000)⟩⟩, .regular ⟨.polynomial 49,[108, 24, 86],⟨areaIndex (2,5,9),true,(355663/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[95, 14, 90],⟨areaIndex (4,5,6),true,(143917/500000)⟩⟩, .regular ⟨.polynomial 51,[91, 90, 25],⟨areaIndex (5,6,7),true,(72671/250000)⟩⟩,
   .support 52 ⟨areaIndex (1,2,8), areaIndex (0,1,2), areaIndex (0,2,8), (1023/1000)⟩ [126, 86] ⟨areaIndex (0,2,8),true,(46359/250000)⟩, .support 53 ⟨areaIndex (1,2,7), areaIndex (1,2,9), areaIndex (1,7,9), (1023/1000)⟩ [128, 70] ⟨areaIndex (1,7,9),true,(167431/1000000)⟩,
   .regular ⟨.polynomial 54,[107],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 55,[7],⟨areaIndex (2,3,4),false,(166599/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[89, 125, 144, 21, 154, 85],⟨areaIndex (0,2,7),false,(597871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[90, 126, 145, 22, 89, 84],⟨areaIndex (0,4,7),false,(590207/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(590207/1000000)⟩, ⟨areaIndex (0,2,7),false,(597871/1000000)⟩, ⟨areaIndex (2,3,4),false,(166599/250000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,7,9),true,(167431/1000000)⟩, ⟨areaIndex (0,2,8),true,(46359/250000)⟩,
   ⟨areaIndex (5,6,7),true,(72671/250000)⟩, ⟨areaIndex (4,5,6),true,(143917/500000)⟩, ⟨areaIndex (2,5,9),true,(355663/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(161081/500000)⟩, ⟨areaIndex (2,4,5),true,(83401/250000)⟩, ⟨areaIndex (1,3,8),true,(311081/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[91, 127, 146, 23, 89, 84],⟨areaIndex (0,5,7),false,(26879/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,2, true⟩,[92, 128, 147, 24, 93, 79],⟨areaIndex (1,2,7),false,(128411/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[93, 129, 148, 25, 156, 75],⟨areaIndex (1,5,7),false,(690087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[94, 130, 149, 26, 20, 17],⟨areaIndex (2,3,7),true,(114473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[95, 131, 150, 27, 49, 16, 7],⟨areaIndex (2,5,7),false,(289019/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[96, 132, 151, 28, 21, 135],⟨areaIndex (3,4,7),true,(31181/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[96, 132, 149, 34, 98, 83],⟨areaIndex (1,2,8),false,(244843/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[97, 133, 150, 35, 98, 81],⟨areaIndex (1,3,8),false,(587869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[98, 134, 151, 36, 162, 79],⟨areaIndex (1,5,8),false,(67101/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,9, true⟩,[99, 135, 152, 37, 97, 79],⟨areaIndex (1,8,9),false,(588203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[100, 136, 153, 38, 160, 23],⟨areaIndex (2,4,8),true,(77587/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[101, 137, 154, 39, 27, 141],⟨areaIndex (3,4,8),true,(181983/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(181983/1000000)⟩, ⟨areaIndex (2,4,8),true,(77587/500000)⟩, ⟨areaIndex (1,8,9),false,(588203/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(67101/250000)⟩, ⟨areaIndex (1,3,8),false,(587869/1000000)⟩, ⟨areaIndex (1,2,8),false,(244843/500000)⟩,
   ⟨areaIndex (3,4,7),true,(31181/250000)⟩, ⟨areaIndex (2,5,7),false,(289019/500000)⟩, ⟨areaIndex (2,3,7),true,(114473/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(690087/1000000)⟩, ⟨areaIndex (1,2,7),false,(128411/250000)⟩, ⟨areaIndex (0,5,7),false,(26879/40000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,6,3), 7,3,5, false⟩,[95, 119, 33, 158, 27, 122],⟨areaIndex (3,5,7),true,(36791/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,4), 8,3,6, false⟩,[94, 35, 47, 156, 96, 78],⟨areaIndex (3,6,8),false,(107127/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[14, 116, 152, 157, 156, 51],⟨areaIndex (0,8,9),true,(132889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,6, false⟩,[14, 112, 153, 155, 168, 56, 139],⟨areaIndex (1,6,8),true,(50967/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[94, 56, 144, 150, 142, 5, 4],⟨areaIndex (4,6,8),true,(114609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,3,5, true⟩,[94, 44, 48, 151, 90, 20, 128],⟨areaIndex (3,5,6),false,(166399/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,7), 6,5,7, false⟩,[16, 133, 142, 152, 15, 13],⟨areaIndex (5,6,7),false,(544853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 6,0,3, false⟩,[12, 133, 3, 153, 110, 106, 164],⟨areaIndex (0,3,6),false,(5093/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 6,1,5, false⟩,[13, 134, 4, 154, 96, 11],⟨areaIndex (1,5,6),false,(495783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 6,4,7, true⟩,[14, 135, 5, 155, 57, 141, 123],⟨areaIndex (4,6,7),true,(53163/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[93, 125, 65, 148, 36, 145, 144],⟨areaIndex (2,3,8),true,(50313/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[94, 126, 66, 149, 156, 143, 32],⟨areaIndex (2,7,8),true,(34243/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(34243/200000)⟩, ⟨areaIndex (2,3,8),true,(50313/125000)⟩, ⟨areaIndex (4,6,7),true,(53163/500000)⟩,
   ⟨areaIndex (1,5,6),false,(495783/1000000)⟩, ⟨areaIndex (0,3,6),false,(5093/8000)⟩, ⟨areaIndex (5,6,7),false,(544853/1000000)⟩,
   ⟨areaIndex (3,5,6),false,(166399/200000)⟩, ⟨areaIndex (4,6,8),true,(114609/1000000)⟩, ⟨areaIndex (1,6,8),true,(50967/500000)⟩,
   ⟨areaIndex (0,8,9),true,(132889/1000000)⟩, ⟨areaIndex (3,6,8),false,(107127/200000)⟩, ⟨areaIndex (3,5,7),true,(36791/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[95, 127, 67, 150, 155, 143, 32],⟨areaIndex (2,8,9),true,(35709/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,6,7, false⟩,[96, 128, 68, 151, 149, 3, 31],⟨areaIndex (6,7,8),true,(66413/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,1, true⟩,[96, 127, 30, 62, 116, 114],⟨areaIndex (0,1,7),false,(221581/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[29, 21, 147, 23, 159, 38, 153],⟨areaIndex (1,7,8),true,(79123/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[31, 15, 37, 24, 184, 48, 182],⟨areaIndex (0,1,7),true,(43657/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[32, 71, 146, 6, 41, 158],⟨areaIndex (1,5,8),true,(119791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,9, false⟩,[96, 125, 5, 147, 98, 94],⟨areaIndex (3,8,9),false,(638313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 7,2,9, false⟩,[13, 37, 138, 18, 152, 39, 144],⟨areaIndex (2,7,9),true,(3059/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,6), 7,4,5, false⟩,[18, 6, 138, 139, 143, 39, 135],⟨areaIndex (4,5,7),true,(31707/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,6, true⟩,[2, 126, 138, 139, 73, 147, 146],⟨areaIndex (2,6,7),true,(99523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,0,1, false⟩,[97, 132, 17, 137, 53, 188, 187],⟨areaIndex (0,1,8),true,(130229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,2,9, false⟩,[98, 133, 18, 138, 154, 43, 148],⟨areaIndex (2,8,9),true,(189319/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(189319/1000000)⟩, ⟨areaIndex (0,1,8),true,(130229/1000000)⟩, ⟨areaIndex (2,6,7),true,(99523/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(31707/250000)⟩, ⟨areaIndex (2,7,9),true,(3059/25000)⟩, ⟨areaIndex (3,8,9),false,(638313/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(119791/1000000)⟩, ⟨areaIndex (0,1,7),true,(43657/250000)⟩, ⟨areaIndex (1,7,8),true,(79123/500000)⟩,
   ⟨areaIndex (0,1,7),false,(221581/500000)⟩, ⟨areaIndex (6,7,8),true,(66413/500000)⟩, ⟨areaIndex (2,8,9),true,(35709/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,6), 8,4,9, false⟩,[99, 134, 19, 139, 98, 97],⟨areaIndex (4,8,9),false,(244299/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,5, false⟩,[99, 133, 138, 4, 119, 116],⟨areaIndex (0,5,7),false,(669413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,4, false⟩,[1, 131, 139, 140, 56, 118],⟨areaIndex (0,4,7),false,(117323/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[2, 132, 140, 141, 181, 24],⟨areaIndex (0,7,9),true,(15739/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,7), 8,3,5, false⟩,[21, 14, 137, 138, 150, 27],⟨areaIndex (3,5,8),true,(17947/125000)⟩⟩, .support 56 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (20164/15625)⟩ [185, 131] ⟨areaIndex (1,4,7),true,(36513/200000)⟩,
   .support 57 ⟨areaIndex (0,4,9), areaIndex (0,1,4), areaIndex (1,4,9), (20164/15625)⟩ [184, 132] ⟨areaIndex (1,4,9),true,(454123/1000000)⟩, .regular ⟨.polynomial 0,[14, 189, 170],⟨areaIndex (0,1,3),true,(90157/250000)⟩⟩,
   .regular ⟨.polynomial 1,[9, 187, 170],⟨areaIndex (0,1,4),true,(316229/1000000)⟩⟩, .regular ⟨.polynomial 1,[135, 10, 171],⟨areaIndex (0,4,8),false,(222823/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[51, 189, 35],⟨areaIndex (0,2,4),true,(43361/100000)⟩⟩, .regular ⟨.polynomial 59,[192, 190, 35],⟨areaIndex (0,3,4),true,(367983/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(367983/1000000)⟩, ⟨areaIndex (0,2,4),true,(43361/100000)⟩, ⟨areaIndex (0,4,8),false,(222823/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(316229/1000000)⟩, ⟨areaIndex (0,1,3),true,(90157/250000)⟩, ⟨areaIndex (1,4,9),true,(454123/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(36513/200000)⟩, ⟨areaIndex (3,5,8),true,(17947/125000)⟩, ⟨areaIndex (0,7,9),true,(15739/100000)⟩,
   ⟨areaIndex (0,4,7),false,(117323/200000)⟩, ⟨areaIndex (0,5,7),false,(669413/1000000)⟩, ⟨areaIndex (4,8,9),false,(244299/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 60,[193, 188, 7],⟨areaIndex (0,3,5),true,(41197/125000)⟩⟩, .regular ⟨.polynomial 61,[183, 173, 15],⟨areaIndex (1,2,7),true,(285523/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[184, 34, 164],⟨areaIndex (1,2,8),true,(143967/500000)⟩⟩, .regular ⟨.polynomial 63,[178, 23, 157],⟨areaIndex (1,3,8),true,(172123/500000)⟩⟩,
   .regular ⟨.polynomial 64,[22, 24, 149],⟨areaIndex (1,5,7),true,(371037/1000000)⟩⟩, .regular ⟨.polynomial 65,[173, 21, 154],⟨areaIndex (2,4,9),true,(7709/25000)⟩⟩,
   .regular ⟨.polynomial 66,[171, 30, 151],⟨areaIndex (2,5,7),true,(71443/200000)⟩⟩, .regular ⟨.polynomial 67,[172, 19, 150],⟨areaIndex (2,5,9),true,(375319/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[43, 161, 152],⟨areaIndex (3,5,9),true,(83291/250000)⟩⟩, .regular ⟨.polynomial 69,[155, 154, 31],⟨areaIndex (5,6,7),true,(159413/500000)⟩⟩,
   .regular ⟨.polynomial 6,[214, 200, 13, 96, 144],⟨areaIndex (0,1,9),true,(121573/1000000)⟩⟩, .regular ⟨.polynomial 70,[202, 19, 201, 197, 20],⟨areaIndex (0,8,9),true,(2109/15625)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(2109/15625)⟩, ⟨areaIndex (0,1,9),true,(121573/1000000)⟩, ⟨areaIndex (5,6,7),true,(159413/500000)⟩,
   ⟨areaIndex (3,5,9),true,(83291/250000)⟩, ⟨areaIndex (2,5,9),true,(375319/1000000)⟩, ⟨areaIndex (2,5,7),true,(71443/200000)⟩,
   ⟨areaIndex (2,4,9),true,(7709/25000)⟩, ⟨areaIndex (1,5,7),true,(371037/1000000)⟩, ⟨areaIndex (1,3,8),true,(172123/500000)⟩,
   ⟨areaIndex (1,2,8),true,(143967/500000)⟩, ⟨areaIndex (1,2,7),true,(285523/1000000)⟩, ⟨areaIndex (0,3,5),true,(41197/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 10,[11, 167, 206, 170, 40],⟨areaIndex (3,5,7),true,(74763/500000)⟩⟩, .regular ⟨.polynomial 13,[13, 187, 204, 191, 151],⟨areaIndex (3,4,8),true,(92033/500000)⟩⟩,
   .regular ⟨.polynomial 71,[206, 188, 205, 20, 152],⟨areaIndex (4,7,8),true,(48117/500000)⟩⟩, .regular ⟨.polynomial 72,[217, 8, 204, 75, 60],⟨areaIndex (0,2,5),true,(93519/500000)⟩⟩,
   .regular ⟨.polynomial 16,[76, 23, 193, 181, 67],⟨areaIndex (1,5,8),true,(125543/1000000)⟩⟩, .regular ⟨.polynomial 73,[175, 162, 4, 163, 46],⟨areaIndex (3,5,8),true,(143979/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[200, 176, 194, 184, 45],⟨areaIndex (2,3,6),true,(147627/1000000)⟩⟩, .regular ⟨.polynomial 74,[93, 194, 213, 17, 40],⟨areaIndex (2,3,7),true,(14797/125000)⟩⟩,
   .regular ⟨.polynomial 75,[73, 194, 211, 17, 126],⟨areaIndex (2,4,8),true,(84643/500000)⟩⟩, .regular ⟨.polynomial 20,[10, 15, 211, 200, 139],⟨areaIndex (0,2,9),true,(123731/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[212, 163, 10, 171, 33],⟨areaIndex (0,7,9),true,(157787/1000000)⟩⟩, .regular ⟨.polynomial 22,[84, 217, 191, 27, 21, 23, 158],⟨areaIndex (1,4,7),true,(39249/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(39249/200000)⟩, ⟨areaIndex (0,7,9),true,(157787/1000000)⟩, ⟨areaIndex (0,2,9),true,(123731/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(84643/500000)⟩, ⟨areaIndex (2,3,7),true,(14797/125000)⟩, ⟨areaIndex (2,3,6),true,(147627/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(143979/1000000)⟩, ⟨areaIndex (1,5,8),true,(125543/1000000)⟩, ⟨areaIndex (0,2,5),true,(93519/500000)⟩,
   ⟨areaIndex (4,7,8),true,(48117/500000)⟩, ⟨areaIndex (3,4,8),true,(92033/500000)⟩, ⟨areaIndex (3,5,7),true,(74763/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 25,[189, 29, 167, 85, 16, 198, 143],⟨areaIndex (2,8,9),true,(53917/250000)⟩⟩, .regular ⟨.polynomial 27,[196, 226, 25, 207, 26, 201, 160],⟨areaIndex (1,4,6),true,(127341/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[17, 24, 18, 201, 195, 21, 77],⟨areaIndex (1,7,9),true,(5669/31250)⟩⟩, .regular ⟨.polynomial 78,[31, 20, 202, 11, 221, 87, 78],⟨areaIndex (0,1,7),true,(39287/200000)⟩⟩,
   .regular ⟨.polynomial 31,[206, 190, 14, 210, 202, 9, 68],⟨areaIndex (2,4,6),true,(133921/1000000)⟩⟩, .regular ⟨.polynomial 32,[32, 45, 219, 27, 18, 197, 147],⟨areaIndex (0,2,7),true,(150467/500000)⟩⟩,
   .regular ⟨.polynomial 79,[34, 20, 29, 202, 232, 185, 151],⟨areaIndex (0,6,7),true,(156653/1000000)⟩⟩, .regular ⟨.polynomial 38,[3, 225, 206],⟨areaIndex (0,1,3),true,(76487/200000)⟩⟩,
   .regular ⟨.polynomial 40,[2, 226, 12],⟨areaIndex (0,2,3),true,(51231/100000)⟩⟩, .regular ⟨.polynomial 41,[226, 224, 19],⟨areaIndex (0,3,4),true,(185033/500000)⟩⟩,
   .regular ⟨.polynomial 42,[227, 222, 16],⟨areaIndex (0,3,5),true,(329979/1000000)⟩⟩, .regular ⟨.polynomial 80,[226, 221, 20],⟨areaIndex (0,4,7),true,(141117/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(141117/500000)⟩, ⟨areaIndex (0,3,5),true,(329979/1000000)⟩, ⟨areaIndex (0,3,4),true,(185033/500000)⟩,
   ⟨areaIndex (0,2,3),true,(51231/100000)⟩, ⟨areaIndex (0,1,3),true,(76487/200000)⟩, ⟨areaIndex (0,6,7),true,(156653/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(150467/500000)⟩, ⟨areaIndex (2,4,6),true,(133921/1000000)⟩, ⟨areaIndex (0,1,7),true,(39287/200000)⟩,
   ⟨areaIndex (1,7,9),true,(5669/31250)⟩, ⟨areaIndex (1,4,6),true,(127341/1000000)⟩, ⟨areaIndex (2,8,9),true,(53917/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 43,[218, 212, 17],⟨areaIndex (1,2,3),true,(333627/1000000)⟩⟩, .regular ⟨.polynomial 44,[219, 11, 8],⟨areaIndex (1,2,4),true,(177131/500000)⟩⟩,
   .regular ⟨.polynomial 81,[79, 77, 203],⟨areaIndex (1,2,5),false,(66509/100000)⟩⟩, .regular ⟨.polynomial 82,[15, 12, 188],⟨areaIndex (1,4,9),true,(470653/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[19, 205, 191],⟨areaIndex (2,4,5),true,(177643/500000)⟩⟩, .regular ⟨.polynomial 49,[206, 16, 184],⟨areaIndex (2,5,9),true,(100417/250000)⟩⟩,
   .support 52 ⟨areaIndex (1,2,8), areaIndex (0,1,2), areaIndex (0,2,8), (1023/1000)⟩ [39, 182] ⟨areaIndex (0,2,8),true,(191373/1000000)⟩, .regular ⟨.polynomial 55,[2],⟨areaIndex (2,3,4),false,(322357/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[183, 219, 238, 16, 11, 7],⟨areaIndex (2,3,7),true,(1511/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[184, 220, 239, 17, 29, 105, 96],⟨areaIndex (2,5,7),false,(57197/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[185, 221, 240, 18, 12, 224],⟨areaIndex (3,4,7),true,(126449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[185, 221, 238, 60, 13, 225],⟨areaIndex (3,4,8),true,(184501/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(184501/1000000)⟩, ⟨areaIndex (3,4,7),true,(126449/1000000)⟩, ⟨areaIndex (2,5,7),false,(57197/100000)⟩,
   ⟨areaIndex (2,3,7),true,(1511/12500)⟩, ⟨areaIndex (2,3,4),false,(322357/500000)⟩, ⟨areaIndex (0,2,8),true,(191373/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(100417/250000)⟩, ⟨areaIndex (2,4,5),true,(177643/500000)⟩, ⟨areaIndex (1,4,9),true,(470653/1000000)⟩,
   ⟨areaIndex (1,2,5),false,(66509/100000)⟩, ⟨areaIndex (1,2,4),true,(177131/500000)⟩, ⟨areaIndex (1,2,3),true,(333627/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,4,7, true⟩,[186, 222, 239, 61, 12, 24],⟨areaIndex (4,7,8),true,(99761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,3,5, false⟩,[77, 204, 18, 243, 14, 207],⟨areaIndex (3,5,7),true,(29917/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[59, 1, 236, 241, 240, 27],⟨areaIndex (0,8,9),true,(135039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,6, false⟩,[61, 196, 237, 239, 252, 140, 223],⟨areaIndex (1,6,8),true,(6373/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[178, 33, 228, 234, 226, 31, 4],⟨areaIndex (4,6,8),true,(58493/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,3,5, true⟩,[14, 219, 142, 235, 174, 104],⟨areaIndex (3,5,6),false,(828683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,7), 6,5,7, false⟩,[100, 68, 226, 236, 99, 8],⟨areaIndex (5,6,7),false,(108751/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 6,1,5, false⟩,[96, 217, 3, 237, 16, 94],⟨areaIndex (1,5,6),false,(463441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 6,4,7, true⟩,[97, 218, 4, 238, 32, 224, 7],⟨areaIndex (4,6,7),true,(28473/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[176, 208, 40, 231, 20, 228, 227],⟨areaIndex (2,3,8),true,(102699/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[177, 209, 41, 232, 56, 226, 51],⟨areaIndex (2,7,8),true,(22381/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,6,7, false⟩,[178, 210, 42, 233, 231, 2, 49],⟨areaIndex (6,7,8),true,(70429/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(70429/500000)⟩, ⟨areaIndex (2,7,8),true,(22381/125000)⟩, ⟨areaIndex (2,3,8),true,(102699/250000)⟩,
   ⟨areaIndex (4,6,7),true,(28473/250000)⟩, ⟨areaIndex (1,5,6),false,(463441/1000000)⟩, ⟨areaIndex (5,6,7),false,(108751/200000)⟩,
   ⟨areaIndex (3,5,6),false,(828683/1000000)⟩, ⟨areaIndex (4,6,8),true,(58493/500000)⟩, ⟨areaIndex (1,6,8),true,(6373/62500)⟩,
   ⟨areaIndex (0,8,9),true,(135039/1000000)⟩, ⟨areaIndex (3,5,7),true,(29917/200000)⟩, ⟨areaIndex (4,7,8),true,(99761/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,0,1, true⟩,[178, 209, 33, 36, 198, 196],⟨areaIndex (0,1,7),false,(441987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[17, 14, 229, 16, 58, 57, 235],⟨areaIndex (1,7,8),true,(6699/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[113, 12, 55, 17, 266, 30, 264],⟨areaIndex (0,1,7),true,(206991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[114, 45, 228, 5, 123, 240],⟨areaIndex (1,5,8),true,(1964/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 7,2,9, false⟩,[10, 54, 219, 14, 233, 22, 225],⟨areaIndex (2,7,9),true,(3191/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,6, true⟩,[82, 206, 218, 219, 46, 227, 226],⟨areaIndex (2,6,7),true,(50479/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,0,1, false⟩,[177, 212, 13, 217, 69, 268, 267],⟨areaIndex (0,1,8),true,(8449/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,4, false⟩,[78, 208, 216, 18, 69, 195],⟨areaIndex (0,4,7),false,(581623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[79, 209, 217, 19, 258, 17],⟨areaIndex (0,7,9),true,(157799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,7), 8,3,5, false⟩,[14, 9, 214, 215, 227, 19],⟨areaIndex (3,5,8),true,(3607/25000)⟩⟩,
   .regular ⟨.polynomial 0,[7, 264, 245],⟨areaIndex (0,1,3),true,(392991/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 262, 245],⟨areaIndex (0,1,4),true,(10037/31250)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(10037/31250)⟩, ⟨areaIndex (0,1,3),true,(392991/1000000)⟩, ⟨areaIndex (3,5,8),true,(3607/25000)⟩,
   ⟨areaIndex (0,7,9),true,(157799/1000000)⟩, ⟨areaIndex (0,4,7),false,(581623/1000000)⟩, ⟨areaIndex (0,1,8),true,(8449/62500)⟩,
   ⟨areaIndex (2,6,7),true,(50479/500000)⟩, ⟨areaIndex (2,7,9),true,(3191/25000)⟩, ⟨areaIndex (1,5,8),true,(1964/15625)⟩,
   ⟨areaIndex (0,1,7),true,(206991/1000000)⟩, ⟨areaIndex (1,7,8),true,(6699/40000)⟩, ⟨areaIndex (0,1,7),false,(441987/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 1,[210, 5, 246],⟨areaIndex (0,4,8),false,(54467/250000)⟩⟩, .regular ⟨.polynomial 58,[30, 264, 52],⟨areaIndex (0,2,4),true,(453659/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[267, 265, 26],⟨areaIndex (0,3,4),true,(370501/1000000)⟩⟩, .regular ⟨.polynomial 60,[268, 263, 5],⟨areaIndex (0,3,5),true,(8257/25000)⟩⟩,
   .regular ⟨.polynomial 83,[267, 262, 27],⟨areaIndex (0,4,7),true,(285761/1000000)⟩⟩, .regular ⟨.polynomial 61,[259, 249, 11],⟨areaIndex (1,2,7),true,(143479/500000)⟩⟩,
   .regular ⟨.polynomial 62,[260, 26, 240],⟨areaIndex (1,2,8),true,(8999/31250)⟩⟩, .regular ⟨.polynomial 63,[254, 17, 233],⟨areaIndex (1,3,8),true,(14139/40000)⟩⟩,
   .regular ⟨.polynomial 64,[16, 18, 225],⟨areaIndex (1,5,7),true,(386171/1000000)⟩⟩, .regular ⟨.polynomial 65,[249, 16, 230],⟨areaIndex (2,4,9),true,(7841/25000)⟩⟩,
   .regular ⟨.polynomial 66,[247, 23, 227],⟨areaIndex (2,5,7),true,(45631/125000)⟩⟩, .regular ⟨.polynomial 68,[33, 236, 227],⟨areaIndex (3,5,9),true,(67117/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(67117/200000)⟩, ⟨areaIndex (2,5,7),true,(45631/125000)⟩, ⟨areaIndex (2,4,9),true,(7841/25000)⟩,
   ⟨areaIndex (1,5,7),true,(386171/1000000)⟩, ⟨areaIndex (1,3,8),true,(14139/40000)⟩, ⟨areaIndex (1,2,8),true,(8999/31250)⟩,
   ⟨areaIndex (1,2,7),true,(143479/500000)⟩, ⟨areaIndex (0,4,7),true,(285761/1000000)⟩, ⟨areaIndex (0,3,5),true,(8257/25000)⟩,
   ⟨areaIndex (0,3,4),true,(370501/1000000)⟩, ⟨areaIndex (0,2,4),true,(453659/1000000)⟩, ⟨areaIndex (0,4,8),false,(54467/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 84,[35, 233, 225],⟨areaIndex (4,8,9),true,(285761/1000000)⟩⟩, .regular ⟨.polynomial 69,[231, 230, 25],⟨areaIndex (5,6,7),true,(163429/500000)⟩⟩,
   .regular ⟨.polynomial 6,[290, 276, 14, 64, 220],⟨areaIndex (0,1,9),true,(125583/1000000)⟩⟩, .regular ⟨.polynomial 70,[278, 18, 277, 273, 19],⟨areaIndex (0,8,9),true,(681/5000)⟩⟩,
   .regular ⟨.polynomial 10,[12, 243, 282, 246, 116],⟨areaIndex (3,5,7),true,(149629/1000000)⟩⟩, .regular ⟨.polynomial 13,[14, 263, 280, 267, 227],⟨areaIndex (3,4,8),true,(184591/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[13, 264, 281, 66, 228],⟨areaIndex (4,7,8),true,(6281/62500)⟩⟩, .regular ⟨.polynomial 72,[293, 8, 280, 151, 136],⟨areaIndex (0,2,5),true,(94047/500000)⟩⟩,
   .regular ⟨.polynomial 16,[152, 22, 269, 257, 143],⟨areaIndex (1,5,8),true,(12581/100000)⟩⟩, .regular ⟨.polynomial 73,[251, 238, 4, 239, 38],⟨areaIndex (3,5,8),true,(4509/31250)⟩⟩,
   .regular ⟨.polynomial 18,[276, 252, 270, 260, 38],⟨areaIndex (2,3,6),true,(157929/1000000)⟩⟩, .regular ⟨.polynomial 74,[65, 270, 289, 17, 34],⟨areaIndex (2,3,7),true,(1237/10000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(1237/10000)⟩, ⟨areaIndex (2,3,6),true,(157929/1000000)⟩, ⟨areaIndex (3,5,8),true,(4509/31250)⟩,
   ⟨areaIndex (1,5,8),true,(12581/100000)⟩, ⟨areaIndex (0,2,5),true,(94047/500000)⟩, ⟨areaIndex (4,7,8),true,(6281/62500)⟩,
   ⟨areaIndex (3,4,8),true,(184591/1000000)⟩, ⟨areaIndex (3,5,7),true,(149629/1000000)⟩, ⟨areaIndex (0,8,9),true,(681/5000)⟩,
   ⟨areaIndex (0,1,9),true,(125583/1000000)⟩, ⟨areaIndex (5,6,7),true,(163429/500000)⟩, ⟨areaIndex (4,8,9),true,(285761/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 85,[17, 11, 270, 71, 134],⟨areaIndex (2,4,8),true,(173999/1000000)⟩⟩, .regular ⟨.polynomial 20,[10, 15, 287, 276, 215],⟨areaIndex (0,2,9),true,(25207/200000)⟩⟩,
   .regular ⟨.polynomial 76,[288, 239, 10, 247, 109],⟨areaIndex (0,7,9),true,(7901/50000)⟩⟩, .regular ⟨.polynomial 22,[61, 293, 267, 28, 21, 24, 234],⟨areaIndex (1,4,7),true,(205457/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[265, 60, 243, 62, 58, 274, 219],⟨areaIndex (2,8,9),true,(46217/200000)⟩⟩, .regular ⟨.polynomial 27,[272, 302, 26, 283, 27, 277, 236],⟨areaIndex (1,4,6),true,(129793/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[18, 24, 60, 277, 271, 21, 153],⟨areaIndex (1,7,9),true,(93477/500000)⟩⟩, .regular ⟨.polynomial 78,[32, 20, 278, 11, 297, 163, 154],⟨areaIndex (0,1,7),true,(212683/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[282, 266, 14, 286, 278, 9, 144],⟨areaIndex (2,4,6),true,(67817/500000)⟩⟩, .regular ⟨.polynomial 32,[33, 40, 295, 27, 18, 273, 223],⟨areaIndex (0,2,7),true,(152693/500000)⟩⟩,
   .regular ⟨.polynomial 79,[35, 20, 30, 278, 308, 261, 227],⟨areaIndex (0,6,7),true,(85201/500000)⟩⟩, .regular ⟨.polynomial 38,[3, 301, 282],⟨areaIndex (0,1,3),true,(398683/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(398683/1000000)⟩, ⟨areaIndex (0,6,7),true,(85201/500000)⟩, ⟨areaIndex (0,2,7),true,(152693/500000)⟩,
   ⟨areaIndex (2,4,6),true,(67817/500000)⟩, ⟨areaIndex (0,1,7),true,(212683/1000000)⟩, ⟨areaIndex (1,7,9),true,(93477/500000)⟩,
   ⟨areaIndex (1,4,6),true,(129793/1000000)⟩, ⟨areaIndex (2,8,9),true,(46217/200000)⟩, ⟨areaIndex (1,4,7),true,(205457/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(7901/50000)⟩, ⟨areaIndex (0,2,9),true,(25207/200000)⟩, ⟨areaIndex (2,4,8),true,(173999/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 40,[2, 302, 12],⟨areaIndex (0,2,3),true,(261043/500000)⟩⟩, .regular ⟨.polynomial 41,[302, 300, 19],⟨areaIndex (0,3,4),true,(370591/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[303, 298, 16],⟨areaIndex (0,3,5),true,(20643/62500)⟩⟩, .regular ⟨.polynomial 80,[302, 297, 20],⟨areaIndex (0,4,7),true,(8953/31250)⟩⟩,
   .regular ⟨.polynomial 43,[294, 288, 17],⟨areaIndex (1,2,3),true,(343929/1000000)⟩⟩, .regular ⟨.polynomial 44,[295, 11, 8],⟨areaIndex (1,2,4),true,(358427/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[14, 11, 263],⟨areaIndex (1,4,9),true,(485411/1000000)⟩⟩, .regular ⟨.polynomial 47,[18, 280, 266],⟨areaIndex (2,4,5),true,(359999/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[281, 15, 259],⟨areaIndex (2,5,9),true,(83417/200000)⟩⟩, .support 52 ⟨areaIndex (1,2,8), areaIndex (0,1,2), areaIndex (0,2,8), (1023/1000)⟩ [38, 257] ⟨areaIndex (0,2,8),true,(47849/250000)⟩,
   .regular ⟨.polynomial 86,[5],⟨areaIndex (1,2,5),true,(343929/1000000)⟩⟩, .regular ⟨.polynomial 55,[3],⟨areaIndex (2,3,4),false,(640001/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(640001/1000000)⟩, ⟨areaIndex (1,2,5),true,(343929/1000000)⟩, ⟨areaIndex (0,2,8),true,(47849/250000)⟩,
   ⟨areaIndex (2,5,9),true,(83417/200000)⟩, ⟨areaIndex (2,4,5),true,(359999/1000000)⟩, ⟨areaIndex (1,4,9),true,(485411/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(358427/1000000)⟩, ⟨areaIndex (1,2,3),true,(343929/1000000)⟩, ⟨areaIndex (0,4,7),true,(8953/31250)⟩,
   ⟨areaIndex (0,3,5),true,(20643/62500)⟩, ⟨areaIndex (0,3,4),true,(370591/1000000)⟩, ⟨areaIndex (0,2,3),true,(261043/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[259, 295, 314, 16, 11, 7],⟨areaIndex (2,3,7),true,(123749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[260, 296, 315, 17, 29, 2, 172],⟨areaIndex (2,5,7),false,(285883/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[261, 297, 316, 18, 12, 300],⟨areaIndex (3,4,7),true,(31631/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[261, 297, 314, 56, 13, 301],⟨areaIndex (3,4,8),true,(18461/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,7, true⟩,[262, 298, 315, 57, 12, 24],⟨areaIndex (4,7,8),true,(10257/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,3,5, false⟩,[153, 280, 18, 319, 14, 283],⟨areaIndex (3,5,7),true,(14963/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[58, 1, 312, 317, 316, 27],⟨areaIndex (0,8,9),true,(27247/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[253, 32, 303, 309, 301, 30, 3],⟨areaIndex (4,6,8),true,(4707/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,7), 6,5,7, false⟩,[174, 62, 300, 310, 173, 6],⟨areaIndex (5,6,7),false,(271859/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 6,4,7, true⟩,[170, 291, 77, 311, 29, 297, 4],⟨areaIndex (4,6,7),true,(4647/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[249, 281, 37, 304, 17, 301, 300],⟨areaIndex (2,3,8),true,(416551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[250, 282, 38, 305, 53, 299, 48],⟨areaIndex (2,7,8),true,(90397/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(90397/500000)⟩, ⟨areaIndex (2,3,8),true,(416551/1000000)⟩, ⟨areaIndex (4,6,7),true,(4647/40000)⟩,
   ⟨areaIndex (5,6,7),false,(271859/500000)⟩, ⟨areaIndex (4,6,8),true,(4707/40000)⟩, ⟨areaIndex (0,8,9),true,(27247/200000)⟩,
   ⟨areaIndex (3,5,7),true,(14963/100000)⟩, ⟨areaIndex (4,7,8),true,(10257/100000)⟩, ⟨areaIndex (3,4,8),true,(18461/100000)⟩,
   ⟨areaIndex (3,4,7),true,(31631/250000)⟩, ⟨areaIndex (2,5,7),false,(285883/500000)⟩, ⟨areaIndex (2,3,7),true,(123749/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,6,7, false⟩,[251, 283, 39, 306, 304, 2, 46],⟨areaIndex (6,7,8),true,(35741/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,1, true⟩,[251, 282, 30, 33, 271, 269],⟨areaIndex (0,1,7),false,(441521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[14, 11, 302, 13, 55, 54, 308],⟨areaIndex (1,7,8),true,(84697/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[186, 9, 52, 14, 339, 27, 337],⟨areaIndex (0,1,7),true,(21603/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[187, 42, 301, 5, 17, 313],⟨areaIndex (1,5,8),true,(125873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 7,2,9, false⟩,[83, 51, 292, 11, 306, 20, 298],⟨areaIndex (2,7,9),true,(12937/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,6, true⟩,[155, 279, 291, 292, 43, 300, 299],⟨areaIndex (2,6,7),true,(102459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,0,1, false⟩,[250, 285, 11, 290, 67, 341, 340],⟨areaIndex (0,1,8),true,(136121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,4, false⟩,[151, 281, 289, 15, 67, 268],⟨areaIndex (0,4,7),false,(14517/25000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[152, 282, 290, 16, 331, 14],⟨areaIndex (0,7,9),true,(158027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,7), 8,3,5, false⟩,[13, 9, 287, 288, 300, 16],⟨areaIndex (3,5,8),true,(72149/500000)⟩⟩, .regular ⟨.polynomial 0,[7, 337, 318],⟨areaIndex (0,1,3),true,(40203/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(40203/100000)⟩, ⟨areaIndex (3,5,8),true,(72149/500000)⟩, ⟨areaIndex (0,7,9),true,(158027/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(14517/25000)⟩, ⟨areaIndex (0,1,8),true,(136121/1000000)⟩, ⟨areaIndex (2,6,7),true,(102459/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(12937/100000)⟩, ⟨areaIndex (1,5,8),true,(125873/1000000)⟩, ⟨areaIndex (0,1,7),true,(21603/100000)⟩,
   ⟨areaIndex (1,7,8),true,(84697/500000)⟩, ⟨areaIndex (0,1,7),false,(441521/1000000)⟩, ⟨areaIndex (6,7,8),true,(35741/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 1,[4, 335, 318],⟨areaIndex (0,1,4),true,(322121/1000000)⟩⟩, .regular ⟨.polynomial 58,[27, 336, 48],⟨areaIndex (0,2,4),true,(91679/200000)⟩⟩,
   .regular ⟨.polynomial 59,[339, 337, 22],⟨areaIndex (0,3,4),true,(37061/100000)⟩⟩, .regular ⟨.polynomial 60,[340, 335, 4],⟨areaIndex (0,3,5),true,(165149/500000)⟩⟩,
   .regular ⟨.polynomial 83,[339, 334, 23],⟨areaIndex (0,4,7),true,(28857/100000)⟩⟩, .regular ⟨.polynomial 61,[331, 321, 10],⟨areaIndex (1,2,7),true,(288459/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[325, 15, 304],⟨areaIndex (1,3,8),true,(177697/500000)⟩⟩, .regular ⟨.polynomial 64,[14, 16, 296],⟨areaIndex (1,5,7),true,(388267/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[320, 14, 301],⟨areaIndex (2,4,9),true,(31537/100000)⟩⟩, .regular ⟨.polynomial 66,[318, 21, 298],⟨areaIndex (2,5,7),true,(183397/500000)⟩⟩,
   .regular ⟨.polynomial 68,[28, 307, 298],⟨areaIndex (3,5,9),true,(33563/100000)⟩⟩, .regular ⟨.polynomial 84,[30, 304, 296],⟨areaIndex (4,8,9),true,(28857/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(28857/100000)⟩, ⟨areaIndex (3,5,9),true,(33563/100000)⟩, ⟨areaIndex (2,5,7),true,(183397/500000)⟩,
   ⟨areaIndex (2,4,9),true,(31537/100000)⟩, ⟨areaIndex (1,5,7),true,(388267/1000000)⟩, ⟨areaIndex (1,3,8),true,(177697/500000)⟩,
   ⟨areaIndex (1,2,7),true,(288459/1000000)⟩, ⟨areaIndex (0,4,7),true,(28857/100000)⟩, ⟨areaIndex (0,3,5),true,(165149/500000)⟩,
   ⟨areaIndex (0,3,4),true,(37061/100000)⟩, ⟨areaIndex (0,2,4),true,(91679/200000)⟩, ⟨areaIndex (0,1,4),true,(322121/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 69,[302, 301, 23],⟨areaIndex (5,6,7),true,(82241/250000)⟩⟩, .regular ⟨.polynomial 6,[361, 347, 12, 59, 291],⟨areaIndex (0,1,9),true,(126617/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[349, 16, 348, 344, 17],⟨areaIndex (0,8,9),true,(68229/500000)⟩⟩, .regular ⟨.polynomial 9,[12, 334, 353, 337, 298],⟨areaIndex (3,4,7),true,(126527/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[12, 315, 354, 318, 188],⟨areaIndex (3,5,7),true,(2338/15625)⟩⟩, .regular ⟨.polynomial 13,[14, 335, 352, 339, 299],⟨areaIndex (3,4,8),true,(92307/500000)⟩⟩,
   .regular ⟨.polynomial 71,[13, 336, 353, 62, 300],⟨areaIndex (4,7,8),true,(51501/500000)⟩⟩, .regular ⟨.polynomial 72,[365, 9, 352, 44, 208],⟨areaIndex (0,2,5),true,(589/3125)⟩⟩,
   .regular ⟨.polynomial 16,[45, 21, 341, 329, 215],⟨areaIndex (1,5,8),true,(31469/250000)⟩⟩, .regular ⟨.polynomial 74,[59, 340, 359, 15, 31],⟨areaIndex (2,3,7),true,(31271/250000)⟩⟩,
   .regular ⟨.polynomial 85,[87, 10, 340, 65, 204],⟨areaIndex (2,4,8),true,(44453/250000)⟩⟩, .regular ⟨.polynomial 20,[9, 14, 357, 346, 285],⟨areaIndex (0,2,9),true,(63347/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(63347/500000)⟩, ⟨areaIndex (2,4,8),true,(44453/250000)⟩, ⟨areaIndex (2,3,7),true,(31271/250000)⟩,
   ⟨areaIndex (1,5,8),true,(31469/250000)⟩, ⟨areaIndex (0,2,5),true,(589/3125)⟩, ⟨areaIndex (4,7,8),true,(51501/500000)⟩,
   ⟨areaIndex (3,4,8),true,(92307/500000)⟩, ⟨areaIndex (3,5,7),true,(2338/15625)⟩, ⟨areaIndex (3,4,7),true,(126527/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(68229/500000)⟩, ⟨areaIndex (0,1,9),true,(126617/1000000)⟩, ⟨areaIndex (5,6,7),true,(82241/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 76,[358, 309, 9, 317, 179],⟨areaIndex (0,7,9),true,(158069/1000000)⟩⟩, .regular ⟨.polynomial 22,[55, 363, 337, 25, 19, 22, 304],⟨areaIndex (1,4,7),true,(207579/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[335, 55, 313, 56, 53, 344, 289],⟨areaIndex (2,8,9),true,(47511/200000)⟩⟩, .regular ⟨.polynomial 87,[25, 343, 339, 372, 22, 353, 220],⟨areaIndex (1,4,6),true,(65329/500000)⟩⟩,
   .regular ⟨.polynomial 77,[17, 22, 55, 347, 341, 20, 223],⟨areaIndex (1,7,9),true,(189319/1000000)⟩⟩, .regular ⟨.polynomial 78,[29, 19, 348, 9, 367, 54, 224],⟨areaIndex (0,1,7),true,(217173/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[348, 335, 18, 356, 59, 336, 212],⟨areaIndex (2,4,6),true,(137077/1000000)⟩⟩, .regular ⟨.polynomial 32,[30, 37, 365, 25, 17, 343, 293],⟨areaIndex (0,2,7),true,(153793/500000)⟩⟩,
   .regular ⟨.polynomial 38,[2, 370, 351],⟨areaIndex (0,1,3),true,(403173/1000000)⟩⟩, .regular ⟨.polynomial 89,[59, 368, 10],⟨areaIndex (0,2,4),true,(7222/15625)⟩⟩,
   .regular ⟨.polynomial 41,[371, 369, 16],⟨areaIndex (0,3,4),true,(185307/500000)⟩⟩, .regular ⟨.polynomial 80,[370, 365, 16],⟨areaIndex (0,4,7),true,(144501/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(144501/500000)⟩, ⟨areaIndex (0,3,4),true,(185307/500000)⟩, ⟨areaIndex (0,2,4),true,(7222/15625)⟩,
   ⟨areaIndex (0,1,3),true,(403173/1000000)⟩, ⟨areaIndex (0,2,7),true,(153793/500000)⟩, ⟨areaIndex (2,4,6),true,(137077/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(217173/1000000)⟩, ⟨areaIndex (1,7,9),true,(189319/1000000)⟩, ⟨areaIndex (1,4,6),true,(65329/500000)⟩,
   ⟨areaIndex (2,8,9),true,(47511/200000)⟩, ⟨areaIndex (1,4,7),true,(207579/1000000)⟩, ⟨areaIndex (0,7,9),true,(158069/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 44,[362, 8, 5],⟨areaIndex (1,2,4),true,(72147/200000)⟩⟩, .regular ⟨.polynomial 82,[11, 8, 330],⟨areaIndex (1,4,9),true,(244949/500000)⟩⟩,
   .regular ⟨.polynomial 47,[15, 347, 333],⟨areaIndex (2,4,5),true,(90953/250000)⟩⟩, .regular ⟨.polynomial 49,[348, 12, 326],⟨areaIndex (2,5,9),true,(84711/200000)⟩⟩,
   .regular ⟨.polynomial 90,[23, 337, 328],⟨areaIndex (3,5,9),true,(20977/62500)⟩⟩, .regular ⟨.polynomial 55,[2],⟨areaIndex (2,3,4),false,(159047/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[325, 361, 380, 12, 22, 67, 237],⟨areaIndex (2,5,7),false,(571711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[325, 361, 378, 47, 29, 315],⟨areaIndex (0,8,9),false,(481197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[326, 362, 379, 48, 9, 366],⟨areaIndex (3,4,8),true,(36923/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,7, true⟩,[327, 363, 380, 49, 9, 19],⟨areaIndex (4,7,8),true,(20707/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[49, 0, 376, 381, 380, 21],⟨areaIndex (0,8,9),true,(8529/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[317, 96, 367, 373, 365, 24, 2],⟨areaIndex (4,6,8),true,(118221/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(118221/1000000)⟩, ⟨areaIndex (0,8,9),true,(8529/62500)⟩, ⟨areaIndex (4,7,8),true,(20707/200000)⟩,
   ⟨areaIndex (3,4,8),true,(36923/200000)⟩, ⟨areaIndex (0,8,9),false,(481197/1000000)⟩, ⟨areaIndex (2,5,7),false,(571711/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(159047/250000)⟩, ⟨areaIndex (3,5,9),true,(20977/62500)⟩, ⟨areaIndex (2,5,9),true,(84711/200000)⟩,
   ⟨areaIndex (2,4,5),true,(90953/250000)⟩, ⟨areaIndex (1,4,9),true,(244949/500000)⟩, ⟨areaIndex (1,2,4),true,(72147/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,7), 6,5,7, false⟩,[238, 53, 364, 374, 237, 5],⟨areaIndex (5,6,7),false,(135927/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 6,4,7, true⟩,[234, 355, 141, 375, 23, 361, 3],⟨areaIndex (4,6,7),true,(116761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[313, 345, 29, 368, 44, 362, 40],⟨areaIndex (2,7,8),true,(90703/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,6,7, false⟩,[314, 346, 30, 369, 367, 1, 38],⟨areaIndex (6,7,8),true,(71757/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,1, true⟩,[314, 345, 23, 26, 334, 332],⟨areaIndex (0,1,7),false,(220661/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[11, 37, 365, 31, 118, 46, 371],⟨areaIndex (1,7,8),true,(170133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[249, 37, 44, 32, 402, 21, 400],⟨areaIndex (0,1,7),true,(43687/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 7,2,9, false⟩,[145, 42, 354, 38, 368, 15, 360],⟨areaIndex (2,7,9),true,(8131/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,0,1, false⟩,[311, 346, 8, 351, 55, 402, 401],⟨areaIndex (0,1,8),true,(68149/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[212, 342, 350, 11, 391, 10],⟨areaIndex (0,7,9),true,(15807/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,7), 8,3,5, false⟩,[9, 6, 347, 348, 360, 41],⟨areaIndex (3,5,8),true,(144301/1000000)⟩⟩, .regular ⟨.polynomial 0,[4, 397, 378],⟨areaIndex (0,1,3),true,(80887/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(80887/200000)⟩, ⟨areaIndex (3,5,8),true,(144301/1000000)⟩, ⟨areaIndex (0,7,9),true,(15807/100000)⟩,
   ⟨areaIndex (0,1,8),true,(68149/500000)⟩, ⟨areaIndex (2,7,9),true,(8131/62500)⟩, ⟨areaIndex (0,1,7),true,(43687/200000)⟩,
   ⟨areaIndex (1,7,8),true,(170133/1000000)⟩, ⟨areaIndex (0,1,7),false,(220661/500000)⟩, ⟨areaIndex (6,7,8),true,(71757/500000)⟩,
   ⟨areaIndex (2,7,8),true,(90703/500000)⟩, ⟨areaIndex (4,6,7),true,(116761/1000000)⟩, ⟨areaIndex (5,6,7),false,(135927/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 1,[3, 395, 378],⟨areaIndex (0,1,4),true,(161149/500000)⟩⟩, .regular ⟨.polynomial 59,[398, 396, 16],⟨areaIndex (0,3,4),true,(74123/200000)⟩⟩,
   .regular ⟨.polynomial 91,[400, 4, 359],⟨areaIndex (0,3,9),true,(34407/100000)⟩⟩, .regular ⟨.polynomial 83,[398, 393, 17],⟨areaIndex (0,4,7),true,(57907/200000)⟩⟩,
   .regular ⟨.polynomial 63,[383, 10, 362],⟨areaIndex (1,3,8),true,(356133/1000000)⟩⟩, .regular ⟨.polynomial 64,[44, 11, 354],⟨areaIndex (1,5,7),true,(389009/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[375, 15, 355],⟨areaIndex (2,5,7),true,(183703/500000)⟩⟩, .regular ⟨.polynomial 84,[21, 360, 352],⟨areaIndex (4,8,9),true,(57907/200000)⟩⟩,
   .regular ⟨.polynomial 69,[358, 357, 16],⟨areaIndex (5,6,7),true,(164757/500000)⟩⟩, .regular ⟨.polynomial 6,[417, 403, 8, 45, 347],⟨areaIndex (0,1,9),true,(126899/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[8, 389, 408, 392, 353],⟨areaIndex (3,4,7),true,(1977/15625)⟩⟩, .regular ⟨.polynomial 71,[7, 389, 406, 45, 353],⟨areaIndex (4,7,8),true,(51823/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(51823/500000)⟩, ⟨areaIndex (3,4,7),true,(1977/15625)⟩, ⟨areaIndex (0,1,9),true,(126899/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(164757/500000)⟩, ⟨areaIndex (4,8,9),true,(57907/200000)⟩, ⟨areaIndex (2,5,7),true,(183703/500000)⟩,
   ⟨areaIndex (1,5,7),true,(389009/1000000)⟩, ⟨areaIndex (1,3,8),true,(356133/1000000)⟩, ⟨areaIndex (0,4,7),true,(57907/200000)⟩,
   ⟨areaIndex (0,3,9),true,(34407/100000)⟩, ⟨areaIndex (0,3,4),true,(74123/200000)⟩, ⟨areaIndex (0,1,4),true,(161149/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 72,[418, 5, 405, 97, 261],⟨areaIndex (0,2,5),true,(188563/1000000)⟩⟩, .regular ⟨.polynomial 16,[98, 14, 394, 382, 268],⟨areaIndex (1,5,8),true,(125877/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[42, 393, 412, 68, 21],⟨areaIndex (2,3,7),true,(31401/250000)⟩⟩, .regular ⟨.polynomial 85,[140, 7, 393, 48, 257],⟨areaIndex (2,4,8),true,(179307/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[39, 414, 388, 16, 70, 14, 355],⟨areaIndex (1,4,7),true,(208093/1000000)⟩⟩, .regular ⟨.polynomial 25,[386, 39, 364, 40, 37, 395, 340],⟨areaIndex (2,8,9),true,(120027/500000)⟩⟩,
   .regular ⟨.polynomial 87,[44, 394, 390, 423, 14, 404, 271],⟨areaIndex (1,4,6),true,(131401/1000000)⟩⟩, .regular ⟨.polynomial 77,[38, 73, 39, 398, 392, 13, 274],⟨areaIndex (1,7,9),true,(9503/50000)⟩⟩,
   .regular ⟨.polynomial 92,[417, 40, 376, 7, 17, 389, 275],⟨areaIndex (0,8,9),true,(17089/125000)⟩⟩, .regular ⟨.polynomial 88,[399, 386, 13, 407, 43, 387, 263],⟨areaIndex (2,4,6),true,(137939/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[21, 26, 416, 76, 12, 394, 344],⟨areaIndex (0,2,7),true,(30793/100000)⟩⟩, .regular ⟨.polynomial 89,[109, 418, 7],⟨areaIndex (0,2,4),true,(463703/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(463703/1000000)⟩, ⟨areaIndex (0,2,7),true,(30793/100000)⟩, ⟨areaIndex (2,4,6),true,(137939/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(17089/125000)⟩, ⟨areaIndex (1,7,9),true,(9503/50000)⟩, ⟨areaIndex (1,4,6),true,(131401/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(120027/500000)⟩, ⟨areaIndex (1,4,7),true,(208093/1000000)⟩, ⟨areaIndex (2,4,8),true,(179307/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(31401/250000)⟩, ⟨areaIndex (1,5,8),true,(125877/1000000)⟩, ⟨areaIndex (0,2,5),true,(188563/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 80,[419, 414, 12],⟨areaIndex (0,4,7),true,(144823/500000)⟩⟩, .regular ⟨.polynomial 44,[411, 6, 3],⟨areaIndex (1,2,4),true,(18117/50000)⟩⟩,
   .regular ⟨.polynomial 82,[9, 6, 379],⟨areaIndex (1,4,9),true,(491153/1000000)⟩⟩, .regular ⟨.polynomial 47,[11, 396, 382],⟨areaIndex (2,4,5),true,(365307/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[397, 10, 375],⟨areaIndex (2,5,9),true,(213027/500000)⟩⟩, .support 93 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [11, 45] ⟨areaIndex (0,2,9),true,(127137/1000000)⟩,
   .regular ⟨.polynomial 55,[2],⟨areaIndex (2,3,4),false,(634693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[373, 409, 426, 34, 21, 363],⟨areaIndex (0,8,9),false,(240569/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,7, true⟩,[374, 410, 427, 35, 7, 15],⟨areaIndex (4,7,8),true,(3243/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[363, 142, 413, 419, 411, 17, 48],⟨areaIndex (4,6,8),true,(23687/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 6,4,7, true⟩,[279, 400, 186, 420, 17, 406, 1],⟨areaIndex (4,6,7),true,(14613/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[358, 390, 21, 413, 89, 407, 28],⟨areaIndex (2,7,8),true,(181521/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(181521/1000000)⟩, ⟨areaIndex (4,6,7),true,(14613/125000)⟩, ⟨areaIndex (4,6,8),true,(23687/200000)⟩,
   ⟨areaIndex (4,7,8),true,(3243/31250)⟩, ⟨areaIndex (0,8,9),false,(240569/500000)⟩, ⟨areaIndex (2,3,4),false,(634693/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(127137/1000000)⟩, ⟨areaIndex (2,5,9),true,(213027/500000)⟩, ⟨areaIndex (2,4,5),true,(365307/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(491153/1000000)⟩, ⟨areaIndex (1,2,4),true,(18117/50000)⟩, ⟨areaIndex (0,4,7),true,(144823/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,6,7, false⟩,[359, 391, 22, 414, 412, 1, 27],⟨areaIndex (6,7,8),true,(71827/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,1, true⟩,[359, 390, 17, 20, 379, 377],⟨areaIndex (0,1,7),false,(22063/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[7, 27, 410, 23, 163, 33, 416],⟨areaIndex (1,7,8),true,(170423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[294, 82, 32, 24, 447, 39, 445],⟨areaIndex (0,1,7),true,(43831/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 7,2,9, false⟩,[190, 31, 399, 83, 413, 11, 405],⟨areaIndex (2,7,9),true,(130377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,0,1, false⟩,[356, 391, 7, 396, 40, 447, 446],⟨areaIndex (0,1,8),true,(136331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[257, 387, 395, 9, 436, 21],⟨areaIndex (0,7,9),true,(79059/500000)⟩⟩, .regular ⟨.polynomial 0,[3, 441, 422],⟨areaIndex (0,1,3),true,(81031/200000)⟩⟩,
   .regular ⟨.polynomial 1,[2, 439, 422],⟨areaIndex (0,1,4),true,(322331/1000000)⟩⟩, .regular ⟨.polynomial 91,[443, 2, 402],⟨areaIndex (0,3,9),true,(172059/500000)⟩⟩,
   .regular ⟨.polynomial 83,[441, 436, 13],⟨areaIndex (0,4,7),true,(18111/62500)⟩⟩, .regular ⟨.polynomial 63,[426, 8, 405],⟨areaIndex (1,3,8),true,(356423/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(356423/1000000)⟩, ⟨areaIndex (0,4,7),true,(18111/62500)⟩, ⟨areaIndex (0,3,9),true,(172059/500000)⟩,
   ⟨areaIndex (0,1,4),true,(322331/1000000)⟩, ⟨areaIndex (0,1,3),true,(81031/200000)⟩, ⟨areaIndex (0,7,9),true,(79059/500000)⟩,
   ⟨areaIndex (0,1,8),true,(136331/1000000)⟩, ⟨areaIndex (2,7,9),true,(130377/1000000)⟩, ⟨areaIndex (0,1,7),true,(43831/200000)⟩,
   ⟨areaIndex (1,7,8),true,(170423/1000000)⟩, ⟨areaIndex (0,1,7),false,(22063/50000)⟩, ⟨areaIndex (6,7,8),true,(71827/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 64,[34, 9, 397],⟨areaIndex (1,5,7),true,(3893/10000)⟩⟩, .regular ⟨.polynomial 66,[418, 13, 398],⟨areaIndex (2,5,7),true,(367521/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[17, 403, 395],⟨areaIndex (4,8,9),true,(18111/62500)⟩⟩, .regular ⟨.polynomial 69,[401, 400, 14],⟨areaIndex (5,6,7),true,(164827/500000)⟩⟩,
   .regular ⟨.polynomial 6,[460, 446, 7, 22, 390],⟨areaIndex (0,1,9),true,(31769/250000)⟩⟩, .regular ⟨.polynomial 71,[6, 431, 448, 36, 395],⟨areaIndex (4,7,8),true,(103803/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[460, 4, 447, 139, 303],⟨areaIndex (0,2,5),true,(94289/500000)⟩⟩, .regular ⟨.polynomial 74,[32, 434, 453, 109, 17],⟨areaIndex (2,3,7),true,(25139/200000)⟩⟩,
   .regular ⟨.polynomial 85,[181, 5, 434, 38, 298],⟨areaIndex (2,4,8),true,(8991/50000)⟩⟩, .regular ⟨.polynomial 22,[31, 455, 429, 13, 111, 55, 396],⟨areaIndex (1,4,7),true,(41669/200000)⟩⟩,
   .regular ⟨.polynomial 25,[427, 31, 405, 32, 29, 436, 381],⟨areaIndex (2,8,9),true,(30133/125000)⟩⟩, .regular ⟨.polynomial 87,[35, 435, 431, 464, 12, 445, 312],⟨areaIndex (1,4,6),true,(131671/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,4,6),true,(131671/1000000)⟩, ⟨areaIndex (2,8,9),true,(30133/125000)⟩, ⟨areaIndex (1,4,7),true,(41669/200000)⟩,
   ⟨areaIndex (2,4,8),true,(8991/50000)⟩, ⟨areaIndex (2,3,7),true,(25139/200000)⟩, ⟨areaIndex (0,2,5),true,(94289/500000)⟩,
   ⟨areaIndex (4,7,8),true,(103803/1000000)⟩, ⟨areaIndex (0,1,9),true,(31769/250000)⟩, ⟨areaIndex (5,6,7),true,(164827/500000)⟩,
   ⟨areaIndex (4,8,9),true,(18111/62500)⟩, ⟨areaIndex (2,5,7),true,(367521/1000000)⟩, ⟨areaIndex (1,5,7),true,(3893/10000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 77,[79, 114, 31, 439, 433, 11, 315],⟨areaIndex (1,7,9),true,(95173/500000)⟩⟩, .regular ⟨.polynomial 92,[458, 32, 417, 6, 15, 430, 316],⟨areaIndex (0,8,9),true,(68489/500000)⟩⟩,
   .regular ⟨.polynomial 88,[440, 427, 11, 448, 35, 428, 304],⟨areaIndex (2,4,6),true,(5527/40000)⟩⟩, .regular ⟨.polynomial 32,[18, 22, 457, 117, 10, 435, 385],⟨areaIndex (0,2,7),true,(61613/200000)⟩⟩,
   .regular ⟨.polynomial 89,[150, 459, 7],⟨areaIndex (0,2,4),true,(58027/125000)⟩⟩, .regular ⟨.polynomial 80,[460, 455, 11],⟨areaIndex (0,4,7),true,(289803/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[452, 6, 3],⟨areaIndex (1,2,4),true,(181423/500000)⟩⟩, .regular ⟨.polynomial 82,[9, 6, 420],⟨areaIndex (1,4,9),true,(491691/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[11, 437, 423],⟨areaIndex (2,4,5),true,(18291/50000)⟩⟩, .regular ⟨.polynomial 49,[438, 10, 416],⟨areaIndex (2,5,9),true,(53383/125000)⟩⟩,
   .support 93 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [11, 38] ⟨areaIndex (0,2,9),true,(63843/500000)⟩, .regular ⟨.polynomial 55,[2],⟨areaIndex (2,3,4),false,(31709/50000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(31709/50000)⟩, ⟨areaIndex (0,2,9),true,(63843/500000)⟩, ⟨areaIndex (2,5,9),true,(53383/125000)⟩,
   ⟨areaIndex (2,4,5),true,(18291/50000)⟩, ⟨areaIndex (1,4,9),true,(491691/1000000)⟩, ⟨areaIndex (1,2,4),true,(181423/500000)⟩,
   ⟨areaIndex (0,4,7),true,(289803/1000000)⟩, ⟨areaIndex (0,2,4),true,(58027/125000)⟩, ⟨areaIndex (0,2,7),true,(61613/200000)⟩,
   ⟨areaIndex (2,4,6),true,(5527/40000)⟩, ⟨areaIndex (0,8,9),true,(68489/500000)⟩, ⟨areaIndex (1,7,9),true,(95173/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[415, 451, 470, 32, 17, 157, 327],⟨areaIndex (2,5,7),false,(571697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,7, true⟩,[415, 451, 468, 31, 7, 15],⟨areaIndex (4,7,8),true,(51931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[404, 183, 454, 460, 452, 17, 89],⟨areaIndex (4,6,8),true,(29627/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,7), 6,5,7, false⟩,[325, 140, 451, 461, 324, 2],⟨areaIndex (5,6,7),false,(108741/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 6,4,7, true⟩,[321, 442, 228, 462, 18, 448, 2],⟨areaIndex (4,6,7),true,(14621/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[400, 432, 63, 455, 131, 449, 27],⟨areaIndex (2,7,8),true,(181543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,6,7, false⟩,[401, 433, 64, 456, 454, 1, 26],⟨areaIndex (6,7,8),true,(8981/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,1, true⟩,[401, 432, 18, 21, 421, 419],⟨areaIndex (0,1,7),false,(110309/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[8, 69, 452, 24, 205, 32, 458],⟨areaIndex (1,7,8),true,(5329/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[336, 124, 31, 25, 489, 37, 487],⟨areaIndex (0,1,7),true,(109743/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 7,2,9, false⟩,[232, 30, 441, 125, 455, 12, 447],⟨areaIndex (2,7,9),true,(13049/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,0,1, false⟩,[398, 433, 8, 438, 38, 489, 488],⟨areaIndex (0,1,8),true,(68169/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(68169/500000)⟩, ⟨areaIndex (2,7,9),true,(13049/100000)⟩, ⟨areaIndex (0,1,7),true,(109743/500000)⟩,
   ⟨areaIndex (1,7,8),true,(5329/31250)⟩, ⟨areaIndex (0,1,7),false,(110309/250000)⟩, ⟨areaIndex (6,7,8),true,(8981/62500)⟩,
   ⟨areaIndex (2,7,8),true,(181543/1000000)⟩, ⟨areaIndex (4,6,7),true,(14621/125000)⟩, ⟨areaIndex (5,6,7),false,(108741/200000)⟩,
   ⟨areaIndex (4,6,8),true,(29627/250000)⟩, ⟨areaIndex (4,7,8),true,(51931/500000)⟩, ⟨areaIndex (2,5,7),false,(571697/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[299, 429, 437, 10, 478, 22],⟨areaIndex (0,7,9),true,(19771/125000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,7), 8,3,5, false⟩,[9, 6, 434, 435, 447, 128],⟨areaIndex (3,5,8),true,(72151/500000)⟩⟩,
   .regular ⟨.polynomial 0,[4, 484, 465],⟨areaIndex (0,1,3),true,(202743/500000)⟩⟩, .regular ⟨.polynomial 1,[3, 482, 465],⟨areaIndex (0,1,4),true,(161169/500000)⟩⟩,
   .regular ⟨.polynomial 91,[486, 3, 445],⟨areaIndex (0,3,9),true,(43021/125000)⟩⟩, .regular ⟨.polynomial 83,[484, 479, 15],⟨areaIndex (0,4,7),true,(144931/500000)⟩⟩,
   .regular ⟨.polynomial 63,[469, 9, 448],⟨areaIndex (1,3,8),true,(22283/62500)⟩⟩, .regular ⟨.polynomial 64,[77, 10, 440],⟨areaIndex (1,5,7),true,(77881/200000)⟩⟩,
   .regular ⟨.polynomial 66,[461, 14, 441],⟨areaIndex (2,5,7),true,(367543/1000000)⟩⟩, .regular ⟨.polynomial 84,[19, 446, 438],⟨areaIndex (4,8,9),true,(144931/500000)⟩⟩,
   .regular ⟨.polynomial 69,[444, 443, 15],⟨areaIndex (5,6,7),true,(10303/31250)⟩⟩, .regular ⟨.polynomial 6,[503, 489, 7, 24, 433],⟨areaIndex (0,1,9),true,(127291/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(127291/1000000)⟩, ⟨areaIndex (5,6,7),true,(10303/31250)⟩, ⟨areaIndex (4,8,9),true,(144931/500000)⟩,
   ⟨areaIndex (2,5,7),true,(367543/1000000)⟩, ⟨areaIndex (1,5,7),true,(77881/200000)⟩, ⟨areaIndex (1,3,8),true,(22283/62500)⟩,
   ⟨areaIndex (0,4,7),true,(144931/500000)⟩, ⟨areaIndex (0,3,9),true,(43021/125000)⟩, ⟨areaIndex (0,1,4),true,(161169/500000)⟩,
   ⟨areaIndex (0,1,3),true,(202743/500000)⟩, ⟨areaIndex (3,5,8),true,(72151/500000)⟩, ⟨areaIndex (0,7,9),true,(19771/125000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 71,[6, 474, 491, 38, 438],⟨areaIndex (4,7,8),true,(51937/500000)⟩⟩, .regular ⟨.polynomial 72,[503, 4, 490, 182, 346],⟨areaIndex (0,2,5),true,(188581/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[183, 12, 479, 467, 353],⟨areaIndex (1,5,8),true,(62939/500000)⟩⟩, .regular ⟨.polynomial 74,[35, 478, 497, 153, 19],⟨areaIndex (2,3,7),true,(12573/100000)⟩⟩,
   .regular ⟨.polynomial 85,[225, 6, 478, 41, 342],⟨areaIndex (2,4,8),true,(90011/500000)⟩⟩, .regular ⟨.polynomial 22,[34, 499, 473, 14, 155, 99, 440],⟨areaIndex (1,4,7),true,(52109/250000)⟩⟩,
   .regular ⟨.polynomial 25,[471, 34, 449, 35, 32, 480, 425],⟨areaIndex (2,8,9),true,(4829/20000)⟩⟩, .regular ⟨.polynomial 87,[38, 479, 475, 508, 13, 489, 356],⟨areaIndex (1,4,6),true,(32941/250000)⟩⟩,
   .regular ⟨.polynomial 77,[123, 158, 34, 483, 477, 12, 359],⟨areaIndex (1,7,9),true,(9523/50000)⟩⟩, .regular ⟨.polynomial 92,[502, 35, 461, 7, 16, 474, 360],⟨areaIndex (0,8,9),true,(137087/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[484, 471, 12, 492, 38, 472, 348],⟨areaIndex (2,4,6),true,(69137/500000)⟩⟩, .regular ⟨.polynomial 32,[19, 24, 501, 161, 11, 479, 429],⟨areaIndex (0,2,7),true,(154067/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(154067/500000)⟩, ⟨areaIndex (2,4,6),true,(69137/500000)⟩, ⟨areaIndex (0,8,9),true,(137087/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(9523/50000)⟩, ⟨areaIndex (1,4,6),true,(32941/250000)⟩, ⟨areaIndex (2,8,9),true,(4829/20000)⟩,
   ⟨areaIndex (1,4,7),true,(52109/250000)⟩, ⟨areaIndex (2,4,8),true,(90011/500000)⟩, ⟨areaIndex (2,3,7),true,(12573/100000)⟩,
   ⟨areaIndex (1,5,8),true,(62939/500000)⟩, ⟨areaIndex (0,2,5),true,(188581/1000000)⟩, ⟨areaIndex (4,7,8),true,(51937/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 89,[194, 503, 7],⟨areaIndex (0,2,4),true,(232209/500000)⟩⟩, .regular ⟨.polynomial 80,[504, 499, 12],⟨areaIndex (0,4,7),true,(144937/500000)⟩⟩,
   .regular ⟨.polynomial 44,[496, 6, 3],⟨areaIndex (1,2,4),true,(181519/500000)⟩⟩, .regular ⟨.polynomial 94,[489, 12, 466],⟨areaIndex (1,4,5),true,(155939/500000)⟩⟩,
   .regular ⟨.polynomial 82,[10, 7, 465],⟨areaIndex (1,4,9),true,(61487/125000)⟩⟩, .regular ⟨.polynomial 47,[12, 482, 468],⟨areaIndex (2,4,5),true,(183011/500000)⟩⟩,
   .regular ⟨.polynomial 49,[483, 11, 461],⟨areaIndex (2,5,9),true,(8549/20000)⟩⟩, .regular ⟨.polynomial 55,[1],⟨areaIndex (2,3,4),false,(316989/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[458, 494, 511, 32, 20, 448],⟨areaIndex (0,8,9),false,(481057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,7, true⟩,[459, 495, 512, 33, 7, 15],⟨areaIndex (4,7,8),true,(20779/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[448, 227, 498, 504, 496, 17, 133],⟨areaIndex (4,6,8),true,(118537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 6,4,7, true⟩,[364, 485, 271, 505, 17, 491, 1],⟨areaIndex (4,6,7),true,(1828/15625)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(1828/15625)⟩, ⟨areaIndex (4,6,8),true,(118537/1000000)⟩, ⟨areaIndex (4,7,8),true,(20779/200000)⟩,
   ⟨areaIndex (0,8,9),false,(481057/1000000)⟩, ⟨areaIndex (2,3,4),false,(316989/500000)⟩, ⟨areaIndex (2,5,9),true,(8549/20000)⟩,
   ⟨areaIndex (2,4,5),true,(183011/500000)⟩, ⟨areaIndex (1,4,9),true,(61487/125000)⟩, ⟨areaIndex (1,4,5),true,(155939/500000)⟩,
   ⟨areaIndex (1,2,4),true,(181519/500000)⟩, ⟨areaIndex (0,4,7),true,(144937/500000)⟩, ⟨areaIndex (0,2,4),true,(232209/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[443, 475, 21, 498, 174, 492, 27],⟨areaIndex (2,7,8),true,(181547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,6,7, false⟩,[444, 476, 22, 499, 497, 1, 26],⟨areaIndex (6,7,8),true,(143711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,1, true⟩,[444, 475, 17, 20, 464, 462],⟨areaIndex (0,1,7),false,(220613/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[7, 112, 495, 23, 248, 32, 501],⟨areaIndex (1,7,8),true,(21321/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[379, 167, 31, 24, 532, 37, 530],⟨areaIndex (0,1,7),true,(54907/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,0,1, false⟩,[440, 475, 6, 480, 37, 531, 530],⟨areaIndex (0,1,8),true,(136339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[341, 471, 479, 8, 520, 20],⟨areaIndex (0,7,9),true,(158189/1000000)⟩⟩, .regular ⟨.polynomial 0,[2, 525, 506],⟨areaIndex (0,1,3),true,(101407/250000)⟩⟩,
   .regular ⟨.polynomial 1,[2, 523, 506],⟨areaIndex (0,1,4),true,(322339/1000000)⟩⟩, .regular ⟨.polynomial 91,[527, 2, 486],⟨areaIndex (0,3,9),true,(344189/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[525, 520, 12],⟨areaIndex (0,4,7),true,(57979/200000)⟩⟩, .regular ⟨.polynomial 63,[510, 7, 489],⟨areaIndex (1,3,8),true,(44571/125000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(44571/125000)⟩, ⟨areaIndex (0,4,7),true,(57979/200000)⟩, ⟨areaIndex (0,3,9),true,(344189/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(322339/1000000)⟩, ⟨areaIndex (0,1,3),true,(101407/250000)⟩, ⟨areaIndex (0,7,9),true,(158189/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(136339/1000000)⟩, ⟨areaIndex (0,1,7),true,(54907/250000)⟩, ⟨areaIndex (1,7,8),true,(21321/125000)⟩,
   ⟨areaIndex (0,1,7),false,(220613/500000)⟩, ⟨areaIndex (6,7,8),true,(143711/1000000)⟩, ⟨areaIndex (2,7,8),true,(181547/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 66,[501, 11, 481],⟨areaIndex (2,5,7),true,(367547/1000000)⟩⟩, .regular ⟨.polynomial 84,[15, 486, 478],⟨areaIndex (4,8,9),true,(57979/200000)⟩⟩,
   .regular ⟨.polynomial 69,[484, 483, 12],⟨areaIndex (5,6,7),true,(329711/1000000)⟩⟩, .regular ⟨.polynomial 71,[4, 513, 530, 33, 477],⟨areaIndex (4,7,8),true,(1039/10000)⟩⟩,
   .regular ⟨.polynomial 72,[542, 3, 529, 221, 385],⟨areaIndex (0,2,5),true,(94291/500000)⟩⟩, .regular ⟨.polynomial 74,[29, 516, 535, 191, 14],⟨areaIndex (2,3,7),true,(125747/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[263, 4, 516, 35, 380],⟨areaIndex (2,4,8),true,(180099/1000000)⟩⟩, .regular ⟨.polynomial 22,[28, 537, 511, 11, 193, 137, 478],⟨areaIndex (1,4,7),true,(208473/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[509, 27, 487, 29, 25, 518, 463],⟨areaIndex (2,8,9),true,(120799/500000)⟩⟩, .regular ⟨.polynomial 87,[32, 517, 513, 546, 10, 527, 394],⟨areaIndex (1,4,6),true,(131801/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[539, 27, 498, 5, 12, 511, 397],⟨areaIndex (0,8,9),true,(137129/1000000)⟩⟩, .regular ⟨.polynomial 88,[521, 508, 9, 529, 30, 509, 385],⟨areaIndex (2,4,6),true,(17289/125000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(17289/125000)⟩, ⟨areaIndex (0,8,9),true,(137129/1000000)⟩, ⟨areaIndex (1,4,6),true,(131801/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(120799/500000)⟩, ⟨areaIndex (1,4,7),true,(208473/1000000)⟩, ⟨areaIndex (2,4,8),true,(180099/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(125747/1000000)⟩, ⟨areaIndex (0,2,5),true,(94291/500000)⟩, ⟨areaIndex (4,7,8),true,(1039/10000)⟩,
   ⟨areaIndex (5,6,7),true,(329711/1000000)⟩, ⟨areaIndex (4,8,9),true,(57979/200000)⟩, ⟨areaIndex (2,5,7),true,(367547/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 80,[539, 534, 8],⟨areaIndex (0,4,7),true,(2899/10000)⟩⟩, .regular ⟨.polynomial 44,[531, 3, 1],⟨areaIndex (1,2,4),true,(363113/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[7, 515, 501],⟨areaIndex (2,4,5),true,(366099/1000000)⟩⟩, .regular ⟨.polynomial 49,[516, 6, 494],⟨areaIndex (2,5,9),true,(213799/500000)⟩⟩,
   .support 93 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [7, 31] ⟨areaIndex (0,2,9),true,(31997/250000)⟩, .regular ⟨.polynomial 55,[2],⟨areaIndex (2,3,4),false,(633901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,7, true⟩,[492, 528, 545, 24, 5, 10],⟨areaIndex (4,7,8),true,(25977/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 6,4,7, true⟩,[396, 517, 303, 537, 11, 523, 0],⟨areaIndex (4,6,7),true,(117001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,6,7, false⟩,[475, 507, 53, 530, 528, 0, 17],⟨areaIndex (6,7,8),true,(35929/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[3, 142, 525, 15, 278, 21, 531],⟨areaIndex (1,7,8),true,(21323/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[409, 197, 21, 16, 562, 26, 560],⟨areaIndex (0,1,7),true,(219687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 7,2,9, false⟩,[305, 20, 514, 198, 528, 7, 520],⟨areaIndex (2,7,9),true,(2611/20000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(2611/20000)⟩, ⟨areaIndex (0,1,7),true,(219687/1000000)⟩, ⟨areaIndex (1,7,8),true,(21323/125000)⟩,
   ⟨areaIndex (6,7,8),true,(35929/250000)⟩, ⟨areaIndex (4,6,7),true,(117001/1000000)⟩, ⟨areaIndex (4,7,8),true,(25977/250000)⟩,
   ⟨areaIndex (2,3,4),false,(633901/1000000)⟩, ⟨areaIndex (0,2,9),true,(31997/250000)⟩, ⟨areaIndex (2,5,9),true,(213799/500000)⟩,
   ⟨areaIndex (2,4,5),true,(366099/1000000)⟩, ⟨areaIndex (1,2,4),true,(363113/1000000)⟩, ⟨areaIndex (0,4,7),true,(2899/10000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[371, 501, 509, 5, 550, 13],⟨areaIndex (0,7,9),true,(158197/1000000)⟩⟩, .regular ⟨.polynomial 0,[2, 555, 536],⟨areaIndex (0,1,3),true,(405687/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[556, 1, 515],⟨areaIndex (0,3,9),true,(344197/1000000)⟩⟩, .regular ⟨.polynomial 83,[554, 549, 8],⟨areaIndex (0,4,7),true,(72477/250000)⟩⟩,
   .regular ⟨.polynomial 64,[61, 6, 509],⟨areaIndex (1,5,7),true,(194731/500000)⟩⟩, .regular ⟨.polynomial 69,[511, 510, 8],⟨areaIndex (5,6,7),true,(82429/250000)⟩⟩,
   .regular ⟨.polynomial 6,[570, 556, 33, 13, 500],⟨areaIndex (0,1,9),true,(7963/62500)⟩⟩, .regular ⟨.polynomial 71,[3, 541, 558, 23, 505],⟨areaIndex (4,7,8),true,(10391/100000)⟩⟩,
   .regular ⟨.polynomial 22,[18, 562, 536, 6, 218, 162, 503],⟨areaIndex (1,4,7),true,(208487/1000000)⟩⟩, .regular ⟨.polynomial 77,[184, 219, 17, 544, 538, 4, 420],⟨areaIndex (1,7,9),true,(190521/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[563, 18, 522, 29, 7, 535, 421],⟨areaIndex (0,8,9),true,(27429/200000)⟩⟩, .regular ⟨.polynomial 32,[38, 11, 561, 221, 4, 539, 489],⟨areaIndex (0,2,7),true,(308171/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(308171/1000000)⟩, ⟨areaIndex (0,8,9),true,(27429/200000)⟩, ⟨areaIndex (1,7,9),true,(190521/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(208487/1000000)⟩, ⟨areaIndex (4,7,8),true,(10391/100000)⟩, ⟨areaIndex (0,1,9),true,(7963/62500)⟩,
   ⟨areaIndex (5,6,7),true,(82429/250000)⟩, ⟨areaIndex (1,5,7),true,(194731/500000)⟩, ⟨areaIndex (0,4,7),true,(72477/250000)⟩,
   ⟨areaIndex (0,3,9),true,(344197/1000000)⟩, ⟨areaIndex (0,1,3),true,(405687/1000000)⟩, ⟨areaIndex (0,7,9),true,(158197/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 80,[563, 558, 4],⟨areaIndex (0,4,7),true,(28991/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,7, true⟩,[511, 547, 564, 43, 0, 4],⟨areaIndex (4,7,8),true,(103913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 6,4,7, true⟩,[415, 536, 322, 556, 5, 542, 0],⟨areaIndex (4,6,7),true,(23401/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,6,7, false⟩,[494, 526, 72, 549, 547, 0, 9],⟨areaIndex (6,7,8),true,(71859/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,1, true⟩,[494, 525, 6, 7, 514, 512],⟨areaIndex (0,1,7),false,(441221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[388, 518, 526, 3, 567, 6],⟨areaIndex (0,7,9),true,(791/5000)⟩⟩,
   .regular ⟨.polynomial 91,[572, 0, 531],⟨areaIndex (0,3,9),true,(1721/5000)⟩⟩, .regular ⟨.polynomial 69,[525, 524, 3],⟨areaIndex (5,6,7),true,(164859/500000)⟩⟩,
   .regular ⟨.polynomial 74,[8, 555, 574, 230, 3],⟨areaIndex (2,3,7),true,(31439/250000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(31439/250000)⟩, ⟨areaIndex (5,6,7),true,(164859/500000)⟩, ⟨areaIndex (0,3,9),true,(1721/5000)⟩,
   ⟨areaIndex (0,7,9),true,(791/5000)⟩, ⟨areaIndex (0,1,7),false,(441221/1000000)⟩, ⟨areaIndex (6,7,8),true,(71859/500000)⟩,
   ⟨areaIndex (4,6,7),true,(23401/200000)⟩, ⟨areaIndex (4,7,8),true,(103913/1000000)⟩, ⟨areaIndex (0,4,7),true,(28991/100000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(322339/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(1721/5000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(288459/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(8999/31250)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(155939/500000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(31439/250000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (3,5,6),true,(347/500)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(164859/500000)⟩]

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
  have hsub : exported.all (state40.contains) = true := by decide +kernel
  intro e he
  exact hb41 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpppmplmStage1
