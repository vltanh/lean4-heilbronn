module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLHLLHH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhllhhStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((41937/250000),(1031407/4000000)), ((59783/500000),(217427/1000000)), ((574987/1000000),(673943/1000000)), ((161821/200000),(907/1000)), ((59783/500000),(139213/500000)), ((1754033/2000000),(29529/31250)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((71357/125000),(629953/1000000)), ((35929/100000),(210079/500000)), ((692509/1000000),(808707/1000000)), ((378941/500000),(825663/1000000)), ((91687/100000),(1)), ((680741/2000000),(111749/250000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (1,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (0,2,6) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,5,6) false,
   Bracket.fact (1,7,9) false, Bracket.fact (2,4,8) false, Bracket.fact (4,7,9) true,
   Bracket.fact (5,8,9) false, Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true,
   Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true, Bracket.fact (2,6,7) false,
   Bracket.fact (2,6,8) false, Bracket.fact (4,6,7) true, Bracket.fact (4,6,8) true,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false,
   Bracket.fact (0,6,7) false, Bracket.fact (0,6,8) false, Bracket.fact (0,4,6) false,
   Bracket.fact (1,6,7) false, Bracket.fact (1,6,8) false, Bracket.fact (1,4,6) false,
   Bracket.fact (0,3,6) true, Bracket.fact (0,6,9) false, Bracket.fact (3,6,7) true,
   Bracket.fact (6,7,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(7122280683/12500000000)⟩, ⟨areaIndex (3,5,7),false,(8812290213/15625000000)⟩, ⟨areaIndex (3,4,5),false,(141891827299/1000000000000)⟩,
   ⟨areaIndex (2,5,8),false,(695594063541/1000000000000)⟩, ⟨areaIndex (2,3,4),false,(838079847/1000000000)⟩, ⟨areaIndex (1,5,7),false,(133128894641/250000000000)⟩,
   ⟨areaIndex (1,4,9),false,(440217/500000)⟩, ⟨areaIndex (1,3,5),false,(58774568797/62500000000)⟩, ⟨areaIndex (1,3,4),false,(440217/500000)⟩,
   ⟨areaIndex (1,2,8),false,(457728576951/1000000000000)⟩, ⟨areaIndex (1,2,5),false,(16370198433/31250000000)⟩, ⟨areaIndex (1,2,4),false,(554377/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(502819939/1000000000)⟩, ⟨areaIndex (0,8,9),false,(215348946059/400000000000)⟩, ⟨areaIndex (0,5,9),false,(38859/50000)⟩,
   ⟨areaIndex (0,4,9),false,(162322443633/200000000000)⟩, ⟨areaIndex (0,3,9),false,(1133259/2000000)⟩, ⟨areaIndex (0,3,5),false,(38859/50000)⟩,
   ⟨areaIndex (0,3,4),false,(377783754469/500000000000)⟩, ⟨areaIndex (0,2,8),false,(295599466223/500000000000)⟩, ⟨areaIndex (0,2,5),false,(26188751037/50000000000)⟩,
   ⟨areaIndex (0,2,4),false,(151898953571/250000000000)⟩, ⟨areaIndex (0,2,3),false,(2781362676199/4000000000000)⟩, ⟨areaIndex (0,1,8),false,(331984011841/1000000000000)⟩,
   ⟨areaIndex (0,1,5),false,(8448995793/50000000000)⟩, ⟨areaIndex (5,8,9),true,(39444097847/250000000000)⟩, ⟨areaIndex (5,7,8),true,(120664743649/500000000000)⟩,
   ⟨areaIndex (4,7,8),true,(1549917007/10000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,6,8),true,(279/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(442441303177/1000000000000)⟩,
   ⟨areaIndex (2,5,8),true,(105410391413/200000000000)⟩, ⟨areaIndex (2,5,7),true,(72365593867/500000000000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(55062831233/500000000000)⟩,
   ⟨areaIndex (2,3,5),true,(1662496039911/2000000000000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,6,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,8),true,(581438762467/1000000000000)⟩, ⟨areaIndex (1,5,7),true,(776164822817/2000000000000)⟩,
   ⟨areaIndex (1,4,8),true,(424717382663/1000000000000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(59783/500000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(1724501412579/2000000000000)⟩,
   ⟨areaIndex (1,3,4),true,(727246907/1000000000)⟩, ⟨areaIndex (1,2,9),true,(6085143799/50000000000)⟩, ⟨areaIndex (1,2,5),true,(15679300987/50000000000)⟩,
   ⟨areaIndex (1,2,4),true,(8939/25000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(30879299259/100000000000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(101223520867/400000000000)⟩, ⟨areaIndex (0,2,8),true,(45548637799/100000000000)⟩,
   ⟨areaIndex (0,2,7),true,(822087574603/4000000000000)⟩, ⟨areaIndex (0,2,3),true,(536519937359/1000000000000)⟩, ⟨areaIndex (0,1,9),true,(34888578119/200000000000)⟩,
   ⟨areaIndex (0,1,8),true,(23340870197/125000000000)⟩, ⟨areaIndex (0,1,7),true,(5933093153/50000000000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(59783/500000)⟩, ⟨areaIndex (0,1,3),true,(122216245531/500000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (7122280683/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,7) true false
      [((-1),[9]), ((-1),[5, 8]), ((1),[5]), ((1),[3, 8])] (8812290213/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (141891827299/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (695594063541/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (838079847/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (133128894641/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (440217/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (58774568797/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (440217/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (457728576951/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (16370198433/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (554377/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (502819939/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (215348946059/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (38859/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (162322443633/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (1133259/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (38859/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (377783754469/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (295599466223/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (26188751037/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (151898953571/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (2781362676199/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (331984011841/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (8448995793/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (5,8,9) false true
      [((1),[10, 13]), ((-1),[5, 10]), ((-1),[11, 12]), ((1),[5, 12])] (39444097847/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (5,7,8) true true
      [((-1),[8, 11]), ((1),[5, 8]), ((1),[9, 10]), ((-1),[5, 10])] (120664743649/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,7,8) true true
      [((-1),[8, 11]), ((1),[8]), ((1),[4, 11]), ((1),[9, 10]), ((-1),[4, 9]), ((-1),[10])] (1549917007/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,9) false true
      [((-1),[2, 13]), ((-1),[5, 12]), ((1),[2, 5])] (442441303177/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false true
      [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5])] (105410391413/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false true
      [((-1),[2, 9]), ((-1),[5, 8]), ((1),[2, 5])] (72365593867/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (55062831233/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (1662496039911/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (581438762467/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (776164822817/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,8) false true
      [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1])] (424717382663/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (59783/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (1724501412579/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (727246907/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true true
      [((-1),[2, 13]), ((1),[1, 13])] (6085143799/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (15679300987/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (8939/25000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,9) false true
      [((1),[13]), ((-1),[0]), ((-1),[3, 12]), ((1),[0, 12])] (30879299259/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (101223520867/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (45548637799/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (822087574603/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (536519937359/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (34888578119/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (23340870197/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (5933093153/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (59783/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (122216245531/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,5) 6

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,3,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,8) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (3,5,7) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,3,4,6,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,0,3,6,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨1,3,4,5,6⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,0,4,5,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,0,1,3,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,0,4,8,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,1,2,3,6⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨5,1,2,6,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨5,2,3,4,6⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 3 1 4 5 6

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 0 3 1 5 6 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 3 2 4 5 6

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 0 3 4 5 6 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 0 5 1 4 6 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 0 6 1 2 3 5

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 0 8 1 2 4 6

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 0 8 1 3 5 6

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 0 9 1 2 3 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 0 9 1 3 5 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 1 3 0 2 7 8

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 1 3 2 4 7 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 1 3 2 5 7 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 1 3 2 6 7 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 1 4 0 3 5 6

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 1 4 2 5 6 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 1 7 0 3 5 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 2 5 0 1 3 6

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 2 5 0 1 6 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 2 5 1 3 4 6

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 2 5 1 4 6 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 2 7 0 3 5 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 2 8 0 1 3 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 4 6 0 1 3 5

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 7 8 0 2 3 9

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (0,1,5,9)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (0,2,3,7)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (0,2,4,6)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (0,2,7,8)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (0,4,6,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (0,5,6,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (1,2,3,7)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (1,2,4,6)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (1,2,7,8)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (1,3,5,7)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (1,4,6,8)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (2,4,7,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (2,5,7,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (2,6,7,8)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (3,4,7,8)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (3,5,7,8)

def clause59 : Clause := [(relation59.index facts true).getD []]

def terms60 : SignedPoly := [((1),[(0,3,5),(0,3,4)]), ((-897/1000),[(0,3,5)]), ((897/1000),[(0,4,5)])]

def clause60 : Clause := [(terms60.index facts).getD []]

theorem clause60_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause60).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms60 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 0) (b := 3) (c := 4) (d := 5) (sg := true) (ps := [6, 8]) (i := 2) (by decide +kernel)
  norm_num [terms60,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms61 : SignedPoly := [((1),[(0,3,4),(0,3,5)]), ((-897/1000),[(0,3,4)]), ((897/1000),[(3,4,5)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 3) (b := 0) (c := 5) (d := 4) (sg := false) (ps := [6, 8]) (i := 2) (by decide +kernel)
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms62 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation63 : Relation := .fan (0,2,5) 6

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (0,2,8) 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (0,4,8) 6

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .fan (0,5,7) 6

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .fan (0,5,8) 6

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .fan (0,8,9) 7

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .fan (1,2,3) 7

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .fan (1,2,4) 6

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .fan (1,2,5) 6

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .fan (1,2,8) 7

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .fan (1,3,4) 6

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .fan (1,4,8) 6

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .fan (1,5,7) 6

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .fan (2,6,8) 7

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .plucker ⟨0,1,2,6,8⟩

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨0,3,5,6,8⟩

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .plucker ⟨0,5,6,8,9⟩

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .plucker ⟨5,0,2,3,6⟩

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .plucker ⟨5,0,2,6,9⟩

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨5,0,4,7,8⟩

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .six 0 3 4 5 6 7

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .six 0 8 1 3 5 7

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .six 0 8 1 5 6 9

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .six 0 9 2 4 6 7

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .six 2 8 0 1 7 9

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .six 5 6 0 2 4 8

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .affine (1,2,5,6)

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .affine (1,4,6,7)

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .affine (1,5,6,7)

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .affine (1,5,6,9)

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .affine (1,7,8,9)

def clause95 : Clause := [(relation95.index facts false).getD []]

def terms96 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause96 : Clause := [(terms96.index facts).getD []]

theorem clause96_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause96).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms96 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms96,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation97 : Relation := .fan (1,4,7) 6

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .fan (1,8,9) 7

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .plucker ⟨0,1,2,3,6⟩

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .plucker ⟨8,1,2,7,9⟩

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .six 0 8 2 4 5 6

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .six 1 6 0 3 4 5

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .six 2 5 0 1 4 6

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .six 3 7 0 1 2 5

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .six 5 6 1 2 4 8

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .affine (0,2,5,6)

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .fan (1,3,4) 8

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .fan (1,5,9) 6

def clause108 : Clause := [(relation108.index facts false).getD []]

def relation109 : Relation := .plucker ⟨4,0,1,5,8⟩

def clause109 : Clause := [(relation109.index facts false).getD []]

def relation110 : Relation := .plucker ⟨8,1,3,4,5⟩

def clause110 : Clause := [(relation110.index facts false).getD []]

def relation111 : Relation := .six 0 9 1 2 7 8

def clause111 : Clause := [(relation111.index facts true).getD []]

def relation112 : Relation := .six 1 6 0 4 5 8

def clause112 : Clause := [(relation112.index facts true).getD []]

def relation113 : Relation := .six 3 7 0 1 2 6

def clause113 : Clause := [(relation113.index facts true).getD []]

def relation114 : Relation := .six 5 9 1 2 7 8

def clause114 : Clause := [(relation114.index facts true).getD []]

def relation115 : Relation := .six 7 9 0 1 2 5

def clause115 : Clause := [(relation115.index facts false).getD []]

def relation116 : Relation := .affine (0,3,5,8)

def clause116 : Clause := [(relation116.index facts true).getD []]

def relation117 : Relation := .affine (1,3,4,6)

def clause117 : Clause := [(relation117.index facts true).getD []]

def relation118 : Relation := .affine (1,5,6,8)

def clause118 : Clause := [(relation118.index facts true).getD []]

def relation119 : Relation := .fan (1,3,5) 8

def clause119 : Clause := [(relation119.index facts true).getD []]

def relation120 : Relation := .fan (2,3,6) 7

def clause120 : Clause := [(relation120.index facts true).getD []]

def relation121 : Relation := .plucker ⟨0,1,4,5,8⟩

def clause121 : Clause := [(relation121.index facts false).getD []]

def relation122 : Relation := .plucker ⟨6,0,1,2,4⟩

def clause122 : Clause := [(relation122.index facts false).getD []]

def relation123 : Relation := .plucker ⟨7,1,2,5,8⟩

def clause123 : Clause := [(relation123.index facts false).getD []]

def relation124 : Relation := .plucker ⟨8,0,1,3,5⟩

def clause124 : Clause := [(relation124.index facts false).getD []]

def relation125 : Relation := .six 1 4 2 3 5 6

def clause125 : Clause := [(relation125.index facts true).getD []]

def relation126 : Relation := .six 2 5 0 4 6 9

def clause126 : Clause := [(relation126.index facts false).getD []]

def relation127 : Relation := .affine (0,3,4,8)

def clause127 : Clause := [(relation127.index facts true).getD []]

def relation128 : Relation := .affine (0,7,8,9)

def clause128 : Clause := [(relation128.index facts false).getD []]

def relation129 : Relation := .affine (1,6,7,8)

def clause129 : Clause := [(relation129.index facts false).getD []]

def relation130 : Relation := .fan (0,4,9) 6

def clause130 : Clause := [(relation130.index facts false).getD []]

def relation131 : Relation := .fan (2,3,4) 8

def clause131 : Clause := [(relation131.index facts true).getD []]

def relation132 : Relation := .six 2 5 0 1 6 9

def clause132 : Clause := [(relation132.index facts true).getD []]

def relation133 : Relation := .six 5 6 1 2 3 4

def clause133 : Clause := [(relation133.index facts false).getD []]

def relation134 : Relation := .six 7 9 0 4 5 8

def clause134 : Clause := [(relation134.index facts false).getD []]

def relation135 : Relation := .affine (0,4,6,7)

def clause135 : Clause := [(relation135.index facts true).getD []]

def relation136 : Relation := .affine (1,3,5,8)

def clause136 : Clause := [(relation136.index facts true).getD []]

def relation137 : Relation := .fan (2,3,4) 7

def clause137 : Clause := [(relation137.index facts true).getD []]

def relation138 : Relation := .six 0 8 1 3 4 7

def clause138 : Clause := [(relation138.index facts false).getD []]

def terms139 : SignedPoly := [((-1),[(1,2,8),(2,6,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,6)])]

def clause139 : Clause := [(terms139.index facts).getD []]

theorem clause139_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause139).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms139 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 6) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms139,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation140 : Relation := .fan (0,2,3) 7

def clause140 : Clause := [(relation140.index facts true).getD []]

def relation141 : Relation := .fan (0,4,7) 6

def clause141 : Clause := [(relation141.index facts false).getD []]

def relation142 : Relation := .plucker ⟨0,2,4,7,9⟩

def clause142 : Clause := [(relation142.index facts true).getD []]

def relation143 : Relation := .plucker ⟨0,5,6,7,9⟩

def clause143 : Clause := [(relation143.index facts false).getD []]

def relation144 : Relation := .six 2 7 0 4 5 8

def clause144 : Clause := [(relation144.index facts true).getD []]

def relation145 : Relation := .six 5 6 1 2 4 7

def clause145 : Clause := [(relation145.index facts true).getD []]

def relation146 : Relation := .affine (1,3,6,7)

def clause146 : Clause := [(relation146.index facts false).getD []]

def relation147 : Relation := .fan (2,5,8) 7

def clause147 : Clause := [(relation147.index facts false).getD []]

def relation148 : Relation := .fan (3,4,7) 8

def clause148 : Clause := [(relation148.index facts true).getD []]

def relation149 : Relation := .affine (0,2,6,8)

def clause149 : Clause := [(relation149.index facts true).getD []]

def relation150 : Relation := .plucker ⟨0,1,2,6,7⟩

def clause150 : Clause := [(relation150.index facts true).getD []]

def relation151 : Relation := .plucker ⟨0,1,2,6,9⟩

def clause151 : Clause := [(relation151.index facts true).getD []]

def relation152 : Relation := .plucker ⟨8,1,2,4,7⟩

def clause152 : Clause := [(relation152.index facts true).getD []]

def relation153 : Relation := .six 0 6 1 2 4 8

def clause153 : Clause := [(relation153.index facts true).getD []]

def relation154 : Relation := .six 0 9 1 3 4 7

def clause154 : Clause := [(relation154.index facts false).getD []]

def relation155 : Relation := .six 1 4 0 2 6 8

def clause155 : Clause := [(relation155.index facts false).getD []]

def relation156 : Relation := .six 2 8 0 3 7 9

def clause156 : Clause := [(relation156.index facts false).getD []]

def relation157 : Relation := .affine (0,1,3,6)

def clause157 : Clause := [(relation157.index facts false).getD []]

def relation158 : Relation := .affine (0,3,5,9)

def clause158 : Clause := [(relation158.index facts false).getD []]

def relation159 : Relation := .affine (0,3,7,9)

def clause159 : Clause := [(relation159.index facts true).getD []]

def relation160 : Relation := .affine (0,5,6,7)

def clause160 : Clause := [(relation160.index facts true).getD []]

def relation161 : Relation := .affine (1,3,4,8)

def clause161 : Clause := [(relation161.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130, clause131, clause132, clause133, clause134, clause135, clause136, clause137, clause138, clause139, clause140, clause141, clause142, clause143, clause144, clause145, clause146, clause147, clause148, clause149, clause150, clause151, clause152, clause153, clause154, clause155, clause156, clause157, clause158, clause159, clause160, clause161]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   clause60_holds S hs,
   clause61_holds S hs,
   clause62_holds S hs,
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   clause96_holds S hs,
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation124 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation125 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation126 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation127 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation128 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation129 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation130 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation131 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation132 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation133 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation134 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation135 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation136 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation137 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation138 false (by decide) (by decide +kernel),
   clause139_holds S hs,
   UpperPairSidePair.equation_clause hs relation140 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation141 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation142 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation143 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation144 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation145 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation146 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation147 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation148 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation149 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation150 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation151 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation152 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation153 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation154 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation155 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation156 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation157 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation158 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation159 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation160 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation161 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[18, 69, 33],⟨areaIndex (0,4,8),false,(17799/31250)⟩⟩, .regular ⟨.polynomial 1,[18, 71, 65],⟨areaIndex (3,5,6),false,(29559/50000)⟩⟩,
   .regular ⟨.polynomial 2,[19, 71, 34],⟨areaIndex (0,5,8),false,(29559/50000)⟩⟩, .regular ⟨.polynomial 3,[45, 38, 30],⟨areaIndex (2,4,8),true,(340991/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[36, 35, 30],⟨areaIndex (3,5,7),true,(427329/1000000)⟩⟩, .regular ⟨.polynomial 4,[6, 37, 36],⟨areaIndex (5,7,8),false,(377987/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[78, 68, 75, 72, 5],⟨areaIndex (0,3,6),true,(64251/500000)⟩⟩, .regular ⟨.polynomial 6,[90, 54, 87, 61, 30],⟨areaIndex (1,3,6),true,(47263/500000)⟩⟩,
   .regular ⟨.polynomial 7,[64, 60, 0, 61, 16],⟨areaIndex (1,5,6),true,(25979/250000)⟩⟩, .regular ⟨.polynomial 8,[54, 44, 53, 49, 12],⟨areaIndex (2,3,7),true,(2681/20000)⟩⟩,
   .regular ⟨.polynomial 9,[93, 42, 79, 66, 27],⟨areaIndex (1,3,8),true,(132429/1000000)⟩⟩, .regular ⟨.polynomial 10,[87, 43, 80, 56, 28],⟨areaIndex (2,3,8),true,(163671/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(163671/1000000)⟩, ⟨areaIndex (1,3,8),true,(132429/1000000)⟩, ⟨areaIndex (2,3,7),true,(2681/20000)⟩,
   ⟨areaIndex (1,5,6),true,(25979/250000)⟩, ⟨areaIndex (1,3,6),true,(47263/500000)⟩, ⟨areaIndex (0,3,6),true,(64251/500000)⟩,
   ⟨areaIndex (5,7,8),false,(377987/1000000)⟩, ⟨areaIndex (3,5,7),true,(427329/1000000)⟩, ⟨areaIndex (2,4,8),true,(340991/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(29559/50000)⟩, ⟨areaIndex (3,5,6),false,(29559/50000)⟩, ⟨areaIndex (0,4,8),false,(17799/31250)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[84, 44, 81, 46, 29],⟨areaIndex (3,4,8),true,(3767/40000)⟩⟩, .regular ⟨.polynomial 12,[69, 3, 68, 58, 14],⟨areaIndex (1,2,3),true,(342013/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[95, 46, 85, 63, 21],⟨areaIndex (0,5,8),true,(109573/250000)⟩⟩, .regular ⟨.polynomial 14,[82, 40, 78, 43, 12],⟨areaIndex (4,5,9),true,(26799/200000)⟩⟩,
   .regular ⟨.polynomial 15,[72, 57, 7, 61, 26],⟨areaIndex (3,5,6),true,(317973/1000000)⟩⟩, .regular ⟨.polynomial 16,[8, 55, 65, 58, 27],⟨areaIndex (5,6,9),true,(8439/40000)⟩⟩,
   .regular ⟨.polynomial 17,[63, 47, 59, 52, 16],⟨areaIndex (2,4,5),true,(29079/200000)⟩⟩, .regular ⟨.polynomial 18,[59, 50, 54, 14, 13],⟨areaIndex (2,3,7),true,(140749/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[73, 13, 49, 103, 72, 91, 38],⟨areaIndex (1,5,6),true,(135843/1000000)⟩⟩, .regular ⟨.polynomial 20,[0, 89, 3, 104, 69, 14, 38],⟨areaIndex (1,6,9),true,(58769/250000)⟩⟩,
   .regular ⟨.polynomial 21,[3, 15, 51, 98, 63, 94, 39],⟨areaIndex (2,4,6),true,(21411/125000)⟩⟩, .regular ⟨.polynomial 22,[52, 91, 5, 95, 7, 16, 40],⟨areaIndex (4,6,9),true,(247501/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,6,9),true,(247501/1000000)⟩, ⟨areaIndex (2,4,6),true,(21411/125000)⟩, ⟨areaIndex (1,6,9),true,(58769/250000)⟩,
   ⟨areaIndex (1,5,6),true,(135843/1000000)⟩, ⟨areaIndex (2,3,7),true,(140749/1000000)⟩, ⟨areaIndex (2,4,5),true,(29079/200000)⟩,
   ⟨areaIndex (5,6,9),true,(8439/40000)⟩, ⟨areaIndex (3,5,6),true,(317973/1000000)⟩, ⟨areaIndex (4,5,9),true,(26799/200000)⟩,
   ⟨areaIndex (0,5,8),true,(109573/250000)⟩, ⟨areaIndex (1,2,3),true,(342013/1000000)⟩, ⟨areaIndex (3,4,8),true,(3767/40000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[76, 87, 0, 105, 2, 91, 30],⟨areaIndex (0,5,6),true,(124281/1000000)⟩⟩, .regular ⟨.polynomial 24,[11, 0, 70, 105, 84, 18, 32],⟨areaIndex (0,2,6),true,(10641/62500)⟩⟩,
   .regular ⟨.polynomial 25,[86, 88, 3, 104, 78, 100, 25],⟨areaIndex (1,2,6),true,(18891/100000)⟩⟩, .regular ⟨.polynomial 26,[83, 89, 10, 105, 6, 96, 24],⟨areaIndex (1,3,6),true,(51489/200000)⟩⟩,
   .regular ⟨.polynomial 27,[14, 89, 8, 105, 83, 101, 44],⟨areaIndex (1,2,7),true,(140999/1000000)⟩⟩, .regular ⟨.polynomial 28,[85, 90, 24, 106, 84, 92, 34],⟨areaIndex (0,3,9),true,(411773/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[105, 19, 65, 113, 104, 85, 42],⟨areaIndex (0,7,8),true,(183583/1000000)⟩⟩, .regular ⟨.polynomial 30,[73, 20, 66, 88, 27, 86, 43],⟨areaIndex (4,7,8),true,(222071/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[72, 21, 67, 88, 71, 87, 44],⟨areaIndex (5,7,8),true,(295079/1000000)⟩⟩, .regular ⟨.polynomial 32,[70, 22, 68, 5, 69, 88, 45],⟨areaIndex (6,7,8),true,(1933/15625)⟩⟩,
   .regular ⟨.polynomial 33,[105, 86, 17, 116, 27, 87, 42],⟨areaIndex (0,5,6),true,(133939/1000000)⟩⟩, .regular ⟨.polynomial 34,[76, 86, 71, 88, 74, 87, 46],⟨areaIndex (5,6,8),true,(109919/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(109919/500000)⟩, ⟨areaIndex (0,5,6),true,(133939/1000000)⟩, ⟨areaIndex (6,7,8),true,(1933/15625)⟩,
   ⟨areaIndex (5,7,8),true,(295079/1000000)⟩, ⟨areaIndex (4,7,8),true,(222071/1000000)⟩, ⟨areaIndex (0,7,8),true,(183583/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(411773/1000000)⟩, ⟨areaIndex (1,2,7),true,(140999/1000000)⟩, ⟨areaIndex (1,3,6),true,(51489/200000)⟩,
   ⟨areaIndex (1,2,6),true,(18891/100000)⟩, ⟨areaIndex (0,2,6),true,(10641/62500)⟩, ⟨areaIndex (0,5,6),true,(124281/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[68, 115, 21, 91, 105, 86, 53],⟨areaIndex (1,7,8),true,(56543/500000)⟩⟩, .regular ⟨.polynomial 36,[120, 78, 30, 96, 117, 82, 57],⟨areaIndex (1,3,6),true,(267929/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[118, 77, 100, 97, 116, 79, 58],⟨areaIndex (1,6,8),true,(36483/200000)⟩⟩, .regular ⟨.polynomial 38,[96, 80, 91, 84, 1, 20, 49],⟨areaIndex (3,4,6),true,(43881/125000)⟩⟩,
   .regular ⟨.polynomial 39,[92, 79, 1, 21, 91, 81, 50],⟨areaIndex (4,6,8),true,(549/2500)⟩⟩, .regular ⟨.polynomial 40,[112, 76, 73, 116, 110, 81, 38],⟨areaIndex (2,3,7),true,(82137/500000)⟩⟩,
   .regular ⟨.polynomial 41,[125, 77, 97, 116, 121, 30, 51],⟨areaIndex (0,3,7),true,(184637/1000000)⟩⟩, .regular ⟨.polynomial 42,[126, 72, 114, 95, 124, 3, 50],⟨areaIndex (0,4,6),true,(63761/500000)⟩⟩,
   .regular ⟨.polynomial 43,[87, 13, 14, 79, 117, 75, 66],⟨areaIndex (7,8,9),true,(113473/1000000)⟩⟩, .regular ⟨.polynomial 44,[69, 122, 108],⟨areaIndex (1,5,9),true,(349731/500000)⟩⟩,
   .regular ⟨.polynomial 45,[121, 3, 4],⟨areaIndex (0,2,3),true,(8663/15625)⟩⟩, .regular ⟨.polynomial 46,[21, 3, 24],⟨areaIndex (0,2,4),true,(234533/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(234533/500000)⟩, ⟨areaIndex (0,2,3),true,(8663/15625)⟩, ⟨areaIndex (1,5,9),true,(349731/500000)⟩,
   ⟨areaIndex (7,8,9),true,(113473/1000000)⟩, ⟨areaIndex (0,4,6),true,(63761/500000)⟩, ⟨areaIndex (0,3,7),true,(184637/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(82137/500000)⟩, ⟨areaIndex (4,6,8),true,(549/2500)⟩, ⟨areaIndex (3,4,6),true,(43881/125000)⟩,
   ⟨areaIndex (1,6,8),true,(36483/200000)⟩, ⟨areaIndex (1,3,6),true,(267929/1000000)⟩, ⟨areaIndex (1,7,8),true,(56543/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 47,[123, 17, 83],⟨areaIndex (0,2,8),true,(60263/125000)⟩⟩, .regular ⟨.polynomial 48,[5, 111, 8],⟨areaIndex (0,4,8),true,(220061/500000)⟩⟩,
   .regular ⟨.polynomial 49,[15, 112, 14],⟨areaIndex (0,5,8),true,(446777/1000000)⟩⟩, .regular ⟨.polynomial 50,[22, 106, 9],⟨areaIndex (1,2,3),true,(398273/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[25, 104, 29],⟨areaIndex (1,2,4),true,(226599/500000)⟩⟩, .regular ⟨.polynomial 52,[24, 16, 88],⟨areaIndex (1,2,8),true,(69417/200000)⟩⟩,
   .regular ⟨.polynomial 53,[110, 109, 55],⟨areaIndex (1,5,7),true,(12227/31250)⟩⟩, .regular ⟨.polynomial 54,[107, 16, 14],⟨areaIndex (1,4,8),true,(99003/200000)⟩⟩,
   .regular ⟨.polynomial 55,[98, 91, 24],⟨areaIndex (2,4,8),true,(408071/1000000)⟩⟩, .regular ⟨.polynomial 56,[97, 92, 24],⟨areaIndex (2,5,8),true,(53281/100000)⟩⟩,
   .regular ⟨.polynomial 57,[95, 93, 24],⟨areaIndex (2,6,8),true,(19357/62500)⟩⟩, .regular ⟨.polynomial 58,[46, 90, 27],⟨areaIndex (3,4,7),true,(204623/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(204623/500000)⟩, ⟨areaIndex (2,6,8),true,(19357/62500)⟩, ⟨areaIndex (2,5,8),true,(53281/100000)⟩,
   ⟨areaIndex (2,4,8),true,(408071/1000000)⟩, ⟨areaIndex (1,4,8),true,(99003/200000)⟩, ⟨areaIndex (1,5,7),true,(12227/31250)⟩,
   ⟨areaIndex (1,2,8),true,(69417/200000)⟩, ⟨areaIndex (1,2,4),true,(226599/500000)⟩, ⟨areaIndex (1,2,3),true,(398273/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(446777/1000000)⟩, ⟨areaIndex (0,4,8),true,(220061/500000)⟩, ⟨areaIndex (0,2,8),true,(60263/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 59,[92, 91, 27],⟨areaIndex (3,5,7),true,(481079/1000000)⟩⟩, .support 60 ⟨areaIndex (0,3,5), areaIndex (0,3,4), areaIndex (0,4,5), (897/1000)⟩ [132, 79] ⟨areaIndex (0,4,5),true,(6839/62500)⟩,
   .support 61 ⟨areaIndex (0,3,4), areaIndex (0,3,5), areaIndex (3,4,5), (897/1000)⟩ [134, 64] ⟨areaIndex (0,3,5),true,(713603/1000000)⟩, .regular ⟨.polynomial 62,[97],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,3,4, false⟩,[84, 105, 29, 38, 136, 110, 98],⟨areaIndex (3,4,6),true,(176699/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[85, 106, 30, 39, 15, 8, 93],⟨areaIndex (4,6,8),true,(235203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[85, 101, 35, 141, 36, 109, 96],⟨areaIndex (3,7,9),true,(28629/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,0,5, true⟩,[85, 2, 23, 60, 4, 5],⟨areaIndex (0,5,6),true,(139049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[85, 100, 17, 137, 86, 6],⟨areaIndex (0,4,8),false,(280823/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[86, 101, 18, 138, 150, 76],⟨areaIndex (1,5,8),false,(176051/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[87, 102, 19, 139, 149, 125, 15],⟨areaIndex (1,7,8),true,(65881/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[88, 103, 20, 140, 144, 114, 109],⟨areaIndex (2,8,9),true,(9623/62500)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(9623/62500)⟩, ⟨areaIndex (1,7,8),true,(65881/500000)⟩, ⟨areaIndex (1,5,8),false,(176051/250000)⟩,
   ⟨areaIndex (0,4,8),false,(280823/500000)⟩, ⟨areaIndex (0,5,6),true,(139049/1000000)⟩, ⟨areaIndex (3,7,9),true,(28629/200000)⟩,
   ⟨areaIndex (4,6,8),true,(235203/1000000)⟩, ⟨areaIndex (3,4,6),true,(176699/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,3,5),true,(713603/1000000)⟩, ⟨areaIndex (0,4,5),true,(6839/62500)⟩, ⟨areaIndex (3,5,7),true,(481079/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,5,9, true⟩,[89, 104, 21, 141, 135, 72],⟨areaIndex (5,8,9),false,(87593/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[89, 6, 134, 30, 157, 21, 131],⟨areaIndex (1,2,7),true,(19057/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,0,2, false⟩,[5, 8, 136, 30, 26, 25],⟨areaIndex (0,2,6),true,(46783/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,0,3, false⟩,[6, 9, 137, 31, 147, 144],⟨areaIndex (0,3,6),true,(136031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,1,2, false⟩,[7, 10, 138, 32, 160, 23, 22],⟨areaIndex (1,2,6),true,(210333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,3, false⟩,[74, 41, 139, 9, 160, 133, 66],⟨areaIndex (1,3,6),true,(288889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[75, 42, 140, 10, 157, 23, 7],⟨areaIndex (1,6,7),true,(82313/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[91, 37, 134, 5, 159, 4, 3],⟨areaIndex (0,6,7),true,(123457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[92, 38, 135, 6, 158, 31, 149],⟨areaIndex (0,7,8),true,(48897/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,3,4, false⟩,[91, 122, 60, 4, 138, 127, 115],⟨areaIndex (3,4,6),true,(7229/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,3,5, false⟩,[92, 123, 61, 5, 138, 127],⟨areaIndex (3,5,6),true,(73727/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,8, true⟩,[93, 124, 62, 6, 27, 26, 111],⟨areaIndex (4,6,8),true,(123037/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(123037/500000)⟩, ⟨areaIndex (3,5,6),true,(73727/200000)⟩, ⟨areaIndex (3,4,6),true,(7229/20000)⟩,
   ⟨areaIndex (0,7,8),true,(48897/250000)⟩, ⟨areaIndex (0,6,7),true,(123457/1000000)⟩, ⟨areaIndex (1,6,7),true,(82313/500000)⟩,
   ⟨areaIndex (1,3,6),true,(288889/1000000)⟩, ⟨areaIndex (1,2,6),true,(210333/1000000)⟩, ⟨areaIndex (0,3,6),true,(136031/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(46783/250000)⟩, ⟨areaIndex (1,2,7),true,(19057/125000)⟩, ⟨areaIndex (5,8,9),false,(87593/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,5), 6,5,8, true⟩,[94, 125, 63, 7, 133, 26],⟨areaIndex (5,6,8),true,(241391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,1,5, false⟩,[94, 120, 14, 11, 95, 15],⟨areaIndex (1,5,7),false,(63651/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,6,8, true⟩,[95, 121, 15, 12, 47, 27],⟨areaIndex (6,7,8),true,(15777/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,0,5, true⟩,[95, 5, 139, 9, 168, 24, 25],⟨areaIndex (0,5,6),true,(163943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[92, 28, 130, 46, 129, 5, 117],⟨areaIndex (5,6,7),true,(61793/500000)⟩⟩, .regular ⟨.polynomial 63,[109, 1, 130],⟨areaIndex (0,2,6),false,(266833/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[165, 9, 125],⟨areaIndex (0,2,8),true,(494109/1000000)⟩⟩, .regular ⟨.polynomial 1,[108, 15, 3],⟨areaIndex (3,5,6),false,(238603/500000)⟩⟩,
   .regular ⟨.polynomial 65,[48, 154, 8],⟨areaIndex (0,4,8),true,(116649/250000)⟩⟩, .regular ⟨.polynomial 66,[5, 13, 4],⟨areaIndex (0,5,7),true,(205493/500000)⟩⟩,
   .regular ⟨.polynomial 67,[6, 156, 9],⟨areaIndex (0,5,8),true,(249167/500000)⟩⟩, .regular ⟨.polynomial 68,[14, 156, 50],⟨areaIndex (0,8,9),true,(402061/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(402061/1000000)⟩, ⟨areaIndex (0,5,8),true,(249167/500000)⟩, ⟨areaIndex (0,5,7),true,(205493/500000)⟩,
   ⟨areaIndex (0,4,8),true,(116649/250000)⟩, ⟨areaIndex (3,5,6),false,(238603/500000)⟩, ⟨areaIndex (0,2,8),true,(494109/1000000)⟩,
   ⟨areaIndex (0,2,6),false,(266833/1000000)⟩, ⟨areaIndex (5,6,7),true,(61793/500000)⟩, ⟨areaIndex (0,5,6),true,(163943/1000000)⟩,
   ⟨areaIndex (6,7,8),true,(15777/125000)⟩, ⟨areaIndex (1,5,7),false,(63651/125000)⟩, ⟨areaIndex (5,6,8),true,(241391/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 69,[22, 151, 54],⟨areaIndex (1,2,3),true,(40973/100000)⟩⟩, .regular ⟨.polynomial 70,[20, 149, 74],⟨areaIndex (1,2,4),true,(474621/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[21, 77, 139],⟨areaIndex (1,2,5),true,(54897/125000)⟩⟩, .regular ⟨.polynomial 72,[25, 28, 134],⟨areaIndex (1,2,8),true,(188609/500000)⟩⟩,
   .regular ⟨.polynomial 73,[22, 152, 18],⟨areaIndex (1,3,4),true,(743339/1000000)⟩⟩, .regular ⟨.polynomial 74,[153, 62, 17],⟨areaIndex (1,4,8),true,(521489/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[81, 23, 13],⟨areaIndex (1,5,7),true,(84811/200000)⟩⟩, .regular ⟨.polynomial 76,[140, 138, 16],⟨areaIndex (2,6,8),true,(39027/125000)⟩⟩,
   .regular ⟨.polynomial 77,[188, 166, 184, 13, 14],⟨areaIndex (0,1,8),true,(102313/500000)⟩⟩, .regular ⟨.polynomial 78,[42, 167, 174, 17, 102],⟨areaIndex (0,3,6),true,(2157/15625)⟩⟩,
   .regular ⟨.polynomial 79,[18, 10, 169, 168, 103],⟨areaIndex (0,6,9),true,(3448/15625)⟩⟩, .regular ⟨.polynomial 80,[190, 46, 44, 162, 114],⟨areaIndex (0,3,7),true,(6113/31250)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(6113/31250)⟩, ⟨areaIndex (0,6,9),true,(3448/15625)⟩, ⟨areaIndex (0,3,6),true,(2157/15625)⟩,
   ⟨areaIndex (0,1,8),true,(102313/500000)⟩, ⟨areaIndex (2,6,8),true,(39027/125000)⟩, ⟨areaIndex (1,5,7),true,(84811/200000)⟩,
   ⟨areaIndex (1,4,8),true,(521489/1000000)⟩, ⟨areaIndex (1,3,4),true,(743339/1000000)⟩, ⟨areaIndex (1,2,8),true,(188609/500000)⟩,
   ⟨areaIndex (1,2,5),true,(54897/125000)⟩, ⟨areaIndex (1,2,4),true,(474621/1000000)⟩, ⟨areaIndex (1,2,3),true,(40973/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 81,[189, 142, 46, 164, 125],⟨areaIndex (1,4,5),true,(13253/100000)⟩⟩, .regular ⟨.polynomial 82,[46, 150, 21, 154, 129],⟨areaIndex (3,5,6),true,(48361/125000)⟩⟩,
   .regular ⟨.polynomial 83,[22, 148, 173, 151, 130],⟨areaIndex (5,6,9),true,(261709/1000000)⟩⟩, .regular ⟨.polynomial 84,[49, 78, 17, 139, 108],⟨areaIndex (4,5,7),true,(11927/100000)⟩⟩,
   .regular ⟨.polynomial 17,[157, 141, 153, 146, 20],⟨areaIndex (2,4,5),true,(180121/1000000)⟩⟩, .regular ⟨.polynomial 19,[4, 7, 142, 196, 165, 50, 131],⟨areaIndex (1,5,6),true,(28427/200000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 8, 143, 67, 155, 186, 131],⟨areaIndex (2,4,6),true,(36277/200000)⟩⟩, .regular ⟨.polynomial 85,[144, 7, 26, 187, 3, 9, 132],⟨areaIndex (4,6,7),true,(19369/125000)⟩⟩,
   .regular ⟨.polynomial 24,[19, 28, 161, 196, 17, 10, 123],⟨areaIndex (0,2,6),true,(109053/500000)⟩⟩, .regular ⟨.polynomial 25,[19, 179, 2, 12, 169, 26, 48],⟨areaIndex (1,2,6),true,(226491/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[174, 180, 8, 13, 4, 187, 115],⟨areaIndex (1,3,6),true,(72979/250000)⟩⟩, .regular ⟨.polynomial 86,[58, 14, 16, 188, 174, 24, 126],⟨areaIndex (0,7,8),true,(1959/10000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(1959/10000)⟩, ⟨areaIndex (1,3,6),true,(72979/250000)⟩, ⟨areaIndex (1,2,6),true,(226491/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(109053/500000)⟩, ⟨areaIndex (4,6,7),true,(19369/125000)⟩, ⟨areaIndex (2,4,6),true,(36277/200000)⟩,
   ⟨areaIndex (1,5,6),true,(28427/200000)⟩, ⟨areaIndex (2,4,5),true,(180121/1000000)⟩, ⟨areaIndex (4,5,7),true,(11927/100000)⟩,
   ⟨areaIndex (5,6,9),true,(261709/1000000)⟩, ⟨areaIndex (3,5,6),true,(48361/125000)⟩, ⟨areaIndex (1,4,5),true,(13253/100000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 87,[6, 24, 9, 15, 74, 182, 117],⟨areaIndex (1,6,9),true,(59457/200000)⟩⟩, .regular ⟨.polynomial 27,[24, 182, 79, 198, 176, 194, 137],⟨areaIndex (1,2,7),true,(31871/200000)⟩⟩,
   .regular ⟨.polynomial 28,[178, 183, 61, 199, 177, 185, 36],⟨areaIndex (0,3,9),true,(224517/500000)⟩⟩, .regular ⟨.polynomial 88,[8, 184, 7, 196, 165, 16, 138],⟨areaIndex (2,6,7),true,(5899/62500)⟩⟩,
   .regular ⟨.polynomial 30,[166, 113, 159, 23, 67, 179, 136],⟨areaIndex (4,7,8),true,(118727/500000)⟩⟩, .regular ⟨.polynomial 31,[165, 114, 160, 181, 67, 180, 137],⟨areaIndex (5,7,8),true,(18509/62500)⟩⟩,
   .regular ⟨.polynomial 32,[2, 115, 161, 7, 22, 181, 138],⟨areaIndex (6,7,8),true,(34149/250000)⟩⟩, .regular ⟨.polynomial 36,[210, 168, 21, 28, 207, 172, 147],⟨areaIndex (1,3,6),true,(61349/200000)⟩⟩,
   .regular ⟨.polynomial 37,[208, 70, 190, 29, 23, 169, 148],⟨areaIndex (1,6,8),true,(41783/200000)⟩⟩, .regular ⟨.polynomial 38,[28, 170, 181, 174, 1, 16, 139],⟨areaIndex (3,4,6),true,(385013/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[182, 72, 1, 17, 28, 171, 140],⟨areaIndex (4,6,8),true,(129503/500000)⟩⟩, .regular ⟨.polynomial 40,[68, 166, 163, 206, 200, 171, 128],⟨areaIndex (2,3,7),true,(167357/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(167357/1000000)⟩, ⟨areaIndex (4,6,8),true,(129503/500000)⟩, ⟨areaIndex (3,4,6),true,(385013/1000000)⟩,
   ⟨areaIndex (1,6,8),true,(41783/200000)⟩, ⟨areaIndex (1,3,6),true,(61349/200000)⟩, ⟨areaIndex (6,7,8),true,(34149/250000)⟩,
   ⟨areaIndex (5,7,8),true,(18509/62500)⟩, ⟨areaIndex (4,7,8),true,(118727/500000)⟩, ⟨areaIndex (2,6,7),true,(5899/62500)⟩,
   ⟨areaIndex (0,3,9),true,(224517/500000)⟩, ⟨areaIndex (1,2,7),true,(31871/200000)⟩, ⟨areaIndex (1,6,9),true,(59457/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 89,[211, 60, 193, 32, 209, 167, 151],⟨areaIndex (1,7,9),true,(117683/1000000)⟩⟩, .regular ⟨.polynomial 42,[216, 162, 70, 185, 214, 3, 140],⟨areaIndex (0,4,6),true,(6641/50000)⟩⟩,
   .regular ⟨.polynomial 90,[77, 46, 41, 175, 43, 163, 155],⟨areaIndex (5,6,8),true,(128577/500000)⟩⟩, .regular ⟨.polynomial 43,[178, 15, 12, 170, 208, 166, 157],⟨areaIndex (7,8,9),true,(15013/125000)⟩⟩,
   .regular ⟨.polynomial 45,[211, 28, 4],⟨areaIndex (0,2,3),true,(284247/500000)⟩⟩, .regular ⟨.polynomial 47,[212, 17, 172],⟨areaIndex (0,2,8),true,(494421/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[4, 200, 7],⟨areaIndex (0,4,8),true,(242413/500000)⟩⟩, .regular ⟨.polynomial 49,[51, 201, 4],⟨areaIndex (0,5,8),true,(514097/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[18, 195, 8],⟨areaIndex (1,2,3),true,(6558/15625)⟩⟩, .regular ⟨.polynomial 91,[23, 27, 182],⟨areaIndex (1,2,5),true,(230813/500000)⟩⟩,
   .regular ⟨.polynomial 52,[20, 71, 177],⟨areaIndex (1,2,8),true,(384117/1000000)⟩⟩, .regular ⟨.polynomial 92,[195, 64, 27],⟨areaIndex (1,4,7),true,(206289/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(206289/500000)⟩, ⟨areaIndex (1,2,8),true,(384117/1000000)⟩, ⟨areaIndex (1,2,5),true,(230813/500000)⟩,
   ⟨areaIndex (1,2,3),true,(6558/15625)⟩, ⟨areaIndex (0,5,8),true,(514097/1000000)⟩, ⟨areaIndex (0,4,8),true,(242413/500000)⟩,
   ⟨areaIndex (0,2,8),true,(494421/1000000)⟩, ⟨areaIndex (0,2,3),true,(284247/500000)⟩, ⟨areaIndex (7,8,9),true,(15013/125000)⟩,
   ⟨areaIndex (5,6,8),true,(128577/500000)⟩, ⟨areaIndex (0,4,6),true,(6641/50000)⟩, ⟨areaIndex (1,7,9),true,(117683/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 54,[196, 15, 13],⟨areaIndex (1,4,8),true,(560921/1000000)⟩⟩, .regular ⟨.polynomial 93,[31, 66, 56],⟨areaIndex (1,5,7),true,(430347/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[32, 25, 35],⟨areaIndex (1,5,9),true,(701129/1000000)⟩⟩, .regular ⟨.polynomial 95,[76, 14, 11],⟨areaIndex (1,8,9),true,(369549/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[190, 183, 23],⟨areaIndex (2,4,8),true,(211727/500000)⟩⟩, .regular ⟨.polynomial 56,[189, 184, 23],⟨areaIndex (2,5,8),true,(4271/8000)⟩⟩,
   .regular ⟨.polynomial 57,[26, 185, 23],⟨areaIndex (2,6,8),true,(16199/50000)⟩⟩, .regular ⟨.polynomial 58,[138, 182, 26],⟨areaIndex (3,4,7),true,(424629/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[184, 183, 26],⟨areaIndex (3,5,7),true,(15067/31250)⟩⟩, .support 60 ⟨areaIndex (0,3,5), areaIndex (0,3,4), areaIndex (0,4,5), (897/1000)⟩ [90, 171] ⟨areaIndex (0,4,5),true,(22503/200000)⟩,
   .regular ⟨.polynomial 96,[41],⟨areaIndex (2,3,4),false,(819879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,2,7, false⟩,[175, 196, 67, 38, 230, 195],⟨areaIndex (2,6,7),true,(96759/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(96759/1000000)⟩, ⟨areaIndex (2,3,4),false,(819879/1000000)⟩, ⟨areaIndex (0,4,5),true,(22503/200000)⟩,
   ⟨areaIndex (3,5,7),true,(15067/31250)⟩, ⟨areaIndex (3,4,7),true,(424629/1000000)⟩, ⟨areaIndex (2,6,8),true,(16199/50000)⟩,
   ⟨areaIndex (2,5,8),true,(4271/8000)⟩, ⟨areaIndex (2,4,8),true,(211727/500000)⟩, ⟨areaIndex (1,8,9),true,(369549/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(701129/1000000)⟩, ⟨areaIndex (1,5,7),true,(430347/1000000)⟩, ⟨areaIndex (1,4,8),true,(560921/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,5), 6,3,4, false⟩,[176, 197, 68, 39, 228, 202, 190],⟨areaIndex (3,4,6),true,(193913/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[177, 198, 69, 40, 18, 8, 185],⟨areaIndex (4,6,8),true,(66501/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,5,8, true⟩,[178, 199, 70, 41, 18, 8],⟨areaIndex (5,6,8),true,(51677/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[178, 194, 39, 234, 5, 46, 187],⟨areaIndex (4,5,7),true,(62469/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[177, 192, 20, 229, 178, 6],⟨areaIndex (0,4,8),false,(561277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[178, 193, 21, 230, 240, 216, 15],⟨areaIndex (1,7,8),true,(68219/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[159, 3, 224, 74, 246, 20, 19],⟨areaIndex (1,2,6),true,(5793/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[160, 4, 225, 75, 242, 17, 1],⟨areaIndex (1,6,7),true,(172623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,9, false⟩,[161, 5, 226, 76, 241, 17, 16],⟨areaIndex (1,6,9),true,(311403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[177, 33, 220, 43, 60, 27, 234],⟨areaIndex (0,7,8),true,(102199/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[176, 207, 52, 3, 22, 208, 6],⟨areaIndex (4,6,7),true,(163863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[176, 202, 5, 45, 58, 54, 195],⟨areaIndex (4,5,7),true,(127/1000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(127/1000)⟩, ⟨areaIndex (4,6,7),true,(163863/1000000)⟩, ⟨areaIndex (0,7,8),true,(102199/500000)⟩,
   ⟨areaIndex (1,6,9),true,(311403/1000000)⟩, ⟨areaIndex (1,6,7),true,(172623/1000000)⟩, ⟨areaIndex (1,2,6),true,(5793/25000)⟩,
   ⟨areaIndex (1,7,8),true,(68219/500000)⟩, ⟨areaIndex (0,4,8),false,(561277/1000000)⟩, ⟨areaIndex (4,5,7),true,(62469/500000)⟩,
   ⟨areaIndex (5,6,8),true,(51677/200000)⟩, ⟨areaIndex (4,6,8),true,(66501/250000)⟩, ⟨areaIndex (3,4,6),true,(193913/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,4,8, true⟩,[177, 203, 6, 46, 23, 19],⟨areaIndex (4,7,8),true,(240187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,6,8, true⟩,[178, 204, 7, 47, 40, 18],⟨areaIndex (6,7,8),true,(139017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,8,9, true⟩,[179, 205, 8, 48, 22, 98],⟨areaIndex (7,8,9),true,(60489/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,0,5, true⟩,[179, 14, 223, 43, 252, 108, 17],⟨areaIndex (0,5,6),true,(165353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[17, 20, 214, 40, 213, 62, 201],⟨areaIndex (5,6,7),true,(1974/15625)⟩⟩, .regular ⟨.polynomial 63,[56, 1, 214],⟨areaIndex (0,2,5),true,(476459/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[194, 2, 215],⟨areaIndex (0,2,6),false,(265423/1000000)⟩⟩, .regular ⟨.polynomial 64,[250, 9, 210],⟨areaIndex (0,2,8),true,(502919/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[193, 70, 4],⟨areaIndex (3,5,6),false,(473779/1000000)⟩⟩, .regular ⟨.polynomial 65,[43, 239, 19],⟨areaIndex (0,4,8),true,(30739/62500)⟩⟩,
   .regular ⟨.polynomial 68,[12, 239, 7],⟨areaIndex (0,8,9),true,(52297/125000)⟩⟩, .regular ⟨.polynomial 70,[16, 231, 64],⟨areaIndex (1,2,4),true,(101221/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(101221/200000)⟩, ⟨areaIndex (0,8,9),true,(52297/125000)⟩, ⟨areaIndex (0,4,8),true,(30739/62500)⟩,
   ⟨areaIndex (3,5,6),false,(473779/1000000)⟩, ⟨areaIndex (0,2,8),true,(502919/1000000)⟩, ⟨areaIndex (0,2,6),false,(265423/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(476459/1000000)⟩, ⟨areaIndex (5,6,7),true,(1974/15625)⟩, ⟨areaIndex (0,5,6),true,(165353/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(60489/500000)⟩, ⟨areaIndex (6,7,8),true,(139017/1000000)⟩, ⟨areaIndex (4,7,8),true,(240187/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 71,[17, 66, 221],⟨areaIndex (1,2,5),true,(93371/200000)⟩⟩, .regular ⟨.polynomial 72,[59, 19, 216],⟨areaIndex (1,2,8),true,(388793/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[54, 234, 25],⟨areaIndex (1,3,4),true,(787571/1000000)⟩⟩, .regular ⟨.polynomial 97,[235, 19, 16],⟨areaIndex (1,4,7),true,(214743/500000)⟩⟩,
   .regular ⟨.polynomial 74,[236, 55, 26],⟨areaIndex (1,4,8),true,(567919/1000000)⟩⟩, .regular ⟨.polynomial 98,[23, 52, 14],⟨areaIndex (1,8,9),true,(375099/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[228, 221, 17],⟨areaIndex (2,4,8),true,(426187/1000000)⟩⟩, .regular ⟨.polynomial 76,[31, 222, 17],⟨areaIndex (2,6,8),true,(41097/125000)⟩⟩,
   .regular ⟨.polynomial 99,[272, 82, 268, 51, 13],⟨areaIndex (0,1,3),true,(247561/1000000)⟩⟩, .regular ⟨.polynomial 77,[273, 251, 269, 13, 14],⟨areaIndex (0,1,8),true,(261/1250)⟩⟩,
   .regular ⟨.polynomial 78,[127, 252, 259, 18, 187],⟨areaIndex (0,3,6),true,(13827/100000)⟩⟩, .regular ⟨.polynomial 79,[19, 12, 254, 253, 188],⟨areaIndex (0,6,9),true,(113097/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(113097/500000)⟩, ⟨areaIndex (0,3,6),true,(13827/100000)⟩, ⟨areaIndex (0,1,8),true,(261/1250)⟩,
   ⟨areaIndex (0,1,3),true,(247561/1000000)⟩, ⟨areaIndex (2,6,8),true,(41097/125000)⟩, ⟨areaIndex (2,4,8),true,(426187/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(375099/1000000)⟩, ⟨areaIndex (1,4,8),true,(567919/1000000)⟩, ⟨areaIndex (1,4,7),true,(214743/500000)⟩,
   ⟨areaIndex (1,3,4),true,(787571/1000000)⟩, ⟨areaIndex (1,2,8),true,(388793/1000000)⟩, ⟨areaIndex (1,2,5),true,(93371/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 9,[3, 224, 261, 248, 209],⟨areaIndex (1,3,8),true,(132803/1000000)⟩⟩, .regular ⟨.polynomial 81,[274, 227, 39, 249, 210],⟨areaIndex (1,4,5),true,(135959/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[131, 235, 22, 239, 214],⟨areaIndex (3,5,6),true,(3113/8000)⟩⟩, .regular ⟨.polynomial 83,[23, 233, 258, 236, 215],⟨areaIndex (5,6,9),true,(262901/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[241, 225, 237, 230, 19],⟨areaIndex (2,4,5),true,(11339/62500)⟩⟩, .regular ⟨.polynomial 100,[35, 125, 11, 232, 206],⟨areaIndex (7,8,9),true,(24421/200000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 7, 227, 61, 239, 270, 215],⟨areaIndex (2,4,6),true,(183351/1000000)⟩⟩, .regular ⟨.polynomial 24,[58, 27, 244, 279, 18, 8, 206],⟨areaIndex (0,2,6),true,(224649/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[20, 262, 1, 10, 252, 24, 39],⟨areaIndex (1,2,6),true,(58849/250000)⟩⟩, .regular ⟨.polynomial 101,[4, 263, 230, 25, 242, 23, 198],⟨areaIndex (2,4,6),true,(7401/40000)⟩⟩,
   .regular ⟨.polynomial 27,[61, 263, 70, 279, 257, 275, 218],⟨areaIndex (1,2,7),true,(161943/1000000)⟩⟩, .regular ⟨.polynomial 88,[1, 264, 36, 276, 245, 11, 218],⟨areaIndex (2,6,7),true,(24553/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(24553/250000)⟩, ⟨areaIndex (1,2,7),true,(161943/1000000)⟩, ⟨areaIndex (2,4,6),true,(7401/40000)⟩,
   ⟨areaIndex (1,2,6),true,(58849/250000)⟩, ⟨areaIndex (0,2,6),true,(224649/1000000)⟩, ⟨areaIndex (2,4,6),true,(183351/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(24421/200000)⟩, ⟨areaIndex (2,4,5),true,(11339/62500)⟩, ⟨areaIndex (5,6,9),true,(262901/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(3113/8000)⟩, ⟨areaIndex (1,4,5),true,(135959/1000000)⟩, ⟨areaIndex (1,3,8),true,(132803/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 30,[246, 11, 239, 21, 17, 259, 216],⟨areaIndex (4,7,8),true,(49811/200000)⟩⟩, .regular ⟨.polynomial 31,[245, 12, 240, 261, 55, 260, 217],⟨areaIndex (5,7,8),true,(4632/15625)⟩⟩,
   .regular ⟨.polynomial 32,[2, 13, 241, 78, 18, 261, 218],⟨areaIndex (6,7,8),true,(143483/1000000)⟩⟩, .regular ⟨.polynomial 102,[241, 287, 53, 79, 144, 259, 225],⟨areaIndex (1,5,6),true,(453/3125)⟩⟩,
   .regular ⟨.polynomial 36,[19, 249, 17, 27, 288, 253, 228],⟨areaIndex (1,3,6),true,(157397/500000)⟩⟩, .regular ⟨.polynomial 103,[291, 250, 261, 35, 289, 12, 219],⟨areaIndex (0,4,6),true,(69011/500000)⟩⟩,
   .regular ⟨.polynomial 37,[290, 60, 272, 29, 20, 251, 230],⟨areaIndex (1,6,8),true,(5369/25000)⟩⟩, .regular ⟨.polynomial 38,[28, 252, 263, 256, 2, 14, 221],⟨areaIndex (3,4,6),true,(6194/15625)⟩⟩,
   .regular ⟨.polynomial 39,[264, 62, 1, 15, 27, 253, 222],⟨areaIndex (4,6,8),true,(134991/500000)⟩⟩, .regular ⟨.polynomial 89,[292, 141, 274, 31, 290, 248, 232],⟨areaIndex (1,7,9),true,(7469/62500)⟩⟩,
   .regular ⟨.polynomial 104,[298, 61, 40, 269, 295, 82, 224],⟨areaIndex (0,3,7),true,(39979/200000)⟩⟩, .regular ⟨.polynomial 105,[28, 7, 30, 256, 33, 244, 226],⟨areaIndex (5,6,8),true,(135967/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(135967/500000)⟩, ⟨areaIndex (0,3,7),true,(39979/200000)⟩, ⟨areaIndex (1,7,9),true,(7469/62500)⟩,
   ⟨areaIndex (4,6,8),true,(134991/500000)⟩, ⟨areaIndex (3,4,6),true,(6194/15625)⟩, ⟨areaIndex (1,6,8),true,(5369/25000)⟩,
   ⟨areaIndex (0,4,6),true,(69011/500000)⟩, ⟨areaIndex (1,3,6),true,(157397/500000)⟩, ⟨areaIndex (1,5,6),true,(453/3125)⟩,
   ⟨areaIndex (6,7,8),true,(143483/1000000)⟩, ⟨areaIndex (5,7,8),true,(4632/15625)⟩, ⟨areaIndex (4,7,8),true,(49811/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 45,[291, 1, 84],⟨areaIndex (0,2,3),true,(572773/1000000)⟩⟩, .regular ⟨.polynomial 46,[17, 7, 15],⟨areaIndex (0,2,4),true,(34231/62500)⟩⟩,
   .regular ⟨.polynomial 106,[18, 46, 259],⟨areaIndex (0,2,5),true,(241501/500000)⟩⟩, .regular ⟨.polynomial 49,[47, 281, 3],⟨areaIndex (0,5,8),true,(530287/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[17, 275, 88],⟨areaIndex (1,2,3),true,(4223/10000)⟩⟩, .regular ⟨.polynomial 51,[232, 273, 19],⟨areaIndex (1,2,6),false,(4318/15625)⟩⟩,
   .regular ⟨.polynomial 91,[21, 14, 263],⟨areaIndex (1,2,5),true,(118339/250000)⟩⟩, .regular ⟨.polynomial 52,[20, 61, 258],⟨areaIndex (1,2,8),true,(391381/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[276, 13, 11],⟨areaIndex (1,4,8),true,(288871/500000)⟩⟩, .regular ⟨.polynomial 93,[17, 61, 52],⟨areaIndex (1,5,7),true,(443919/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[18, 61, 30],⟨areaIndex (1,5,9),true,(22477/31250)⟩⟩, .regular ⟨.polynomial 95,[65, 13, 29],⟨areaIndex (1,8,9),true,(378047/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(378047/1000000)⟩, ⟨areaIndex (1,5,9),true,(22477/31250)⟩, ⟨areaIndex (1,5,7),true,(443919/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(288871/500000)⟩, ⟨areaIndex (1,2,8),true,(391381/1000000)⟩, ⟨areaIndex (1,2,5),true,(118339/250000)⟩,
   ⟨areaIndex (1,2,6),false,(4318/15625)⟩, ⟨areaIndex (1,2,3),true,(4223/10000)⟩, ⟨areaIndex (0,5,8),true,(530287/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(241501/500000)⟩, ⟨areaIndex (0,2,4),true,(34231/62500)⟩, ⟨areaIndex (0,2,3),true,(572773/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 55,[270, 263, 23],⟨areaIndex (2,4,8),true,(87011/200000)⟩⟩, .regular ⟨.polynomial 56,[269, 264, 23],⟨areaIndex (2,5,8),true,(534179/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[26, 265, 23],⟨areaIndex (2,6,8),true,(66939/200000)⟩⟩, .regular ⟨.polynomial 58,[218, 262, 26],⟨areaIndex (3,4,7),true,(43623/100000)⟩⟩,
   .regular ⟨.polynomial 59,[264, 263, 26],⟨areaIndex (3,5,7),true,(30153/62500)⟩⟩, .regular ⟨.polynomial 96,[36],⟨areaIndex (2,3,4),false,(51161/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,2,7, false⟩,[254, 275, 62, 34, 309, 274],⟨areaIndex (2,6,7),true,(98567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[252, 267, 15, 304, 314, 290, 9],⟨areaIndex (1,7,8),true,(69031/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[253, 268, 16, 305, 18, 2, 39],⟨areaIndex (2,4,8),false,(26771/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[254, 269, 17, 306, 18, 173],⟨areaIndex (2,5,8),false,(632133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[235, 22, 300, 66, 322, 15, 14],⟨areaIndex (1,2,6),true,(236291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[236, 23, 301, 67, 318, 13, 3],⟨areaIndex (1,6,7),true,(35051/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,6,7),true,(35051/200000)⟩, ⟨areaIndex (1,2,6),true,(236291/1000000)⟩, ⟨areaIndex (2,5,8),false,(632133/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(26771/50000)⟩, ⟨areaIndex (1,7,8),true,(69031/500000)⟩, ⟨areaIndex (2,6,7),true,(98567/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(51161/62500)⟩, ⟨areaIndex (3,5,7),true,(30153/62500)⟩, ⟨areaIndex (3,4,7),true,(43623/100000)⟩,
   ⟨areaIndex (2,6,8),true,(66939/200000)⟩, ⟨areaIndex (2,5,8),true,(534179/1000000)⟩, ⟨areaIndex (2,4,8),true,(87011/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,8,5), 6,1,9, false⟩,[237, 24, 302, 68, 317, 13, 12],⟨areaIndex (1,6,9),true,(158549/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[253, 109, 296, 38, 51, 65, 310],⟨areaIndex (0,7,8),true,(207359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,0,5, true⟩,[253, 40, 294, 3, 323, 23, 88],⟨areaIndex (0,5,6),true,(83371/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,2,8, true⟩,[254, 41, 295, 4, 252, 6],⟨areaIndex (2,6,8),false,(419671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[254, 285, 36, 5, 60, 286, 76],⟨areaIndex (4,6,7),true,(168073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,8, true⟩,[255, 286, 37, 6, 20, 16, 273],⟨areaIndex (4,6,8),true,(273711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,1,2, true⟩,[255, 281, 10, 43, 255],⟨areaIndex (1,2,7),false,(226667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[256, 282, 11, 44, 53, 50, 275],⟨areaIndex (4,5,7),true,(128399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,6,8, true⟩,[257, 283, 12, 45, 37, 17],⟨areaIndex (6,7,8),true,(72293/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,8,9, true⟩,[258, 284, 13, 46, 21, 177],⟨areaIndex (7,8,9),true,(493/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,3,5, true⟩,[258, 38, 302, 41, 257, 284],⟨areaIndex (3,5,6),false,(471577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 6,3,7, true⟩,[181, 35, 40, 43, 306, 18, 282],⟨areaIndex (3,6,7),true,(211769/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,6,7),true,(211769/1000000)⟩, ⟨areaIndex (3,5,6),false,(471577/1000000)⟩, ⟨areaIndex (7,8,9),true,(493/4000)⟩,
   ⟨areaIndex (6,7,8),true,(72293/500000)⟩, ⟨areaIndex (4,5,7),true,(128399/1000000)⟩, ⟨areaIndex (1,2,7),false,(226667/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(273711/1000000)⟩, ⟨areaIndex (4,6,7),true,(168073/1000000)⟩, ⟨areaIndex (2,6,8),false,(419671/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(83371/500000)⟩, ⟨areaIndex (0,7,8),true,(207359/1000000)⟩, ⟨areaIndex (1,6,9),true,(158549/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[18, 20, 294, 120, 293, 57, 281],⟨areaIndex (5,6,7),true,(126643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[15, 47, 288, 293, 291, 181],⟨areaIndex (2,7,9),true,(12543/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,6), 7,0,1, false⟩,[10, 5, 289, 19, 338, 334, 64],⟨areaIndex (0,1,7),true,(120197/1000000)⟩⟩, .regular ⟨.polynomial 63,[55, 12, 296],⟨areaIndex (0,2,5),true,(484391/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[276, 13, 297],⟨areaIndex (0,2,6),false,(132017/500000)⟩⟩, .regular ⟨.polynomial 64,[332, 15, 292],⟨areaIndex (0,2,8),true,(12647/25000)⟩⟩,
   .regular ⟨.polynomial 2,[327, 38, 290],⟨areaIndex (0,3,5),true,(716287/1000000)⟩⟩, .regular ⟨.polynomial 65,[49, 321, 13],⟨areaIndex (0,4,8),true,(504733/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[17, 322, 44],⟨areaIndex (0,5,8),true,(132919/250000)⟩⟩, .regular ⟨.polynomial 68,[19, 322, 11],⟨areaIndex (0,8,9),true,(423609/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[23, 314, 60],⟨areaIndex (1,2,4),true,(128579/250000)⟩⟩, .regular ⟨.polynomial 71,[24, 55, 304],⟨areaIndex (1,2,5),true,(474251/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(474251/1000000)⟩, ⟨areaIndex (1,2,4),true,(128579/250000)⟩, ⟨areaIndex (0,8,9),true,(423609/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(132919/250000)⟩, ⟨areaIndex (0,4,8),true,(504733/1000000)⟩, ⟨areaIndex (0,3,5),true,(716287/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(12647/25000)⟩, ⟨areaIndex (0,2,6),false,(132017/500000)⟩, ⟨areaIndex (0,2,5),true,(484391/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(120197/1000000)⟩, ⟨areaIndex (2,7,9),true,(12543/125000)⟩, ⟨areaIndex (5,6,7),true,(126643/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 72,[61, 28, 299],⟨areaIndex (1,2,8),true,(78601/200000)⟩⟩, .regular ⟨.polynomial 107,[72, 40, 252],⟨areaIndex (1,3,4),true,(10059/12500)⟩⟩,
   .regular ⟨.polynomial 97,[318, 26, 21],⟨areaIndex (1,4,7),true,(54541/125000)⟩⟩, .regular ⟨.polynomial 74,[319, 56, 21],⟨areaIndex (1,4,8),true,(581471/1000000)⟩⟩,
   .regular ⟨.polynomial 108,[60, 27, 72],⟨areaIndex (1,5,9),true,(724959/1000000)⟩⟩, .regular ⟨.polynomial 98,[33, 55, 19],⟨areaIndex (1,8,9),true,(23801/62500)⟩⟩,
   .regular ⟨.polynomial 76,[35, 305, 21],⟨areaIndex (2,6,8),true,(336153/1000000)⟩⟩, .regular ⟨.polynomial 99,[355, 80, 351, 54, 14],⟨areaIndex (0,1,3),true,(15653/62500)⟩⟩,
   .regular ⟨.polynomial 77,[356, 334, 352, 14, 15],⟨areaIndex (0,1,8),true,(210941/1000000)⟩⟩, .regular ⟨.polynomial 78,[14, 335, 342, 30, 270],⟨areaIndex (0,3,6),true,(138911/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[31, 12, 337, 336, 271],⟨areaIndex (0,6,9),true,(228653/1000000)⟩⟩, .regular ⟨.polynomial 9,[3, 307, 344, 331, 292],⟨areaIndex (1,3,8),true,(133149/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(133149/1000000)⟩, ⟨areaIndex (0,6,9),true,(228653/1000000)⟩, ⟨areaIndex (0,3,6),true,(138911/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(210941/1000000)⟩, ⟨areaIndex (0,1,3),true,(15653/62500)⟩, ⟨areaIndex (2,6,8),true,(336153/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(23801/62500)⟩, ⟨areaIndex (1,5,9),true,(724959/1000000)⟩, ⟨areaIndex (1,4,8),true,(581471/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(54541/125000)⟩, ⟨areaIndex (1,3,4),true,(10059/12500)⟩, ⟨areaIndex (1,2,8),true,(78601/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 109,[358, 304, 122, 8, 115],⟨areaIndex (1,4,5),true,(68187/500000)⟩⟩, .regular ⟨.polynomial 83,[34, 315, 340, 318, 297],⟨areaIndex (5,6,9),true,(132037/500000)⟩⟩,
   .regular ⟨.polynomial 17,[323, 307, 319, 312, 27],⟨areaIndex (2,4,5),true,(182271/1000000)⟩⟩, .regular ⟨.polynomial 100,[43, 207, 9, 314, 288],⟨areaIndex (7,8,9),true,(123813/1000000)⟩⟩,
   .regular ⟨.polynomial 110,[4, 308, 12, 312, 210],⟨areaIndex (3,4,8),true,(151/1600)⟩⟩, .regular ⟨.polynomial 24,[60, 38, 326, 361, 17, 7, 288],⟨areaIndex (0,2,6),true,(113569/500000)⟩⟩,
   .regular ⟨.polynomial 25,[19, 344, 80, 9, 334, 24, 121],⟨areaIndex (1,2,6),true,(14911/62500)⟩⟩, .regular ⟨.polynomial 101,[4, 345, 312, 25, 324, 23, 280],⟨areaIndex (2,4,6),true,(37531/200000)⟩⟩,
   .regular ⟨.polynomial 111,[319, 361, 48, 357, 19, 345, 297],⟨areaIndex (1,2,7),true,(162917/1000000)⟩⟩, .regular ⟨.polynomial 88,[1, 346, 40, 358, 327, 10, 300],⟨areaIndex (2,6,7),true,(25027/250000)⟩⟩,
   .regular ⟨.polynomial 30,[328, 10, 321, 20, 57, 341, 298],⟨areaIndex (4,7,8),true,(253931/1000000)⟩⟩, .regular ⟨.polynomial 31,[327, 11, 322, 343, 57, 342, 299],⟨areaIndex (5,7,8),true,(74151/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(74151/250000)⟩, ⟨areaIndex (4,7,8),true,(253931/1000000)⟩, ⟨areaIndex (2,6,7),true,(25027/250000)⟩,
   ⟨areaIndex (1,2,7),true,(162917/1000000)⟩, ⟨areaIndex (2,4,6),true,(37531/200000)⟩, ⟨areaIndex (1,2,6),true,(14911/62500)⟩,
   ⟨areaIndex (0,2,6),true,(113569/500000)⟩, ⟨areaIndex (3,4,8),true,(151/1600)⟩, ⟨areaIndex (7,8,9),true,(123813/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(182271/1000000)⟩, ⟨areaIndex (5,6,9),true,(132037/500000)⟩, ⟨areaIndex (1,4,5),true,(68187/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 32,[2, 12, 323, 79, 17, 343, 300],⟨areaIndex (6,7,8),true,(73453/500000)⟩⟩, .regular ⟨.polynomial 112,[135, 78, 317, 369, 28, 341, 128],⟨areaIndex (1,5,6),true,(36639/250000)⟩⟩,
   .regular ⟨.polynomial 36,[18, 331, 16, 26, 370, 335, 310],⟨areaIndex (1,3,6),true,(317839/1000000)⟩⟩, .regular ⟨.polynomial 103,[373, 332, 343, 35, 371, 12, 301],⟨areaIndex (0,4,6),true,(139581/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[372, 62, 354, 28, 19, 333, 312],⟨areaIndex (1,6,8),true,(54127/250000)⟩⟩, .regular ⟨.polynomial 38,[27, 334, 345, 338, 2, 14, 303],⟨areaIndex (3,4,6),true,(401029/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[35, 329, 326, 369, 363, 334, 291],⟨areaIndex (2,3,7),true,(8389/50000)⟩⟩, .regular ⟨.polynomial 113,[379, 43, 13, 350, 375, 0, 73],⟨areaIndex (0,3,7),true,(102083/500000)⟩⟩,
   .regular ⟨.polynomial 105,[67, 6, 28, 337, 31, 325, 307],⟨areaIndex (5,6,8),true,(55697/200000)⟩⟩, .regular ⟨.polynomial 114,[332, 28, 61, 335, 50, 224, 306],⟨areaIndex (5,7,9),true,(53621/500000)⟩⟩,
   .regular ⟨.polynomial 115,[382, 0, 34, 359, 379, 44, 318],⟨areaIndex (1,7,9),true,(24213/200000)⟩⟩, .regular ⟨.polynomial 45,[374, 3, 4],⟨areaIndex (0,2,3),true,(577467/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(577467/1000000)⟩, ⟨areaIndex (1,7,9),true,(24213/200000)⟩, ⟨areaIndex (5,7,9),true,(53621/500000)⟩,
   ⟨areaIndex (5,6,8),true,(55697/200000)⟩, ⟨areaIndex (0,3,7),true,(102083/500000)⟩, ⟨areaIndex (2,3,7),true,(8389/50000)⟩,
   ⟨areaIndex (3,4,6),true,(401029/1000000)⟩, ⟨areaIndex (1,6,8),true,(54127/250000)⟩, ⟨areaIndex (0,4,6),true,(139581/1000000)⟩,
   ⟨areaIndex (1,3,6),true,(317839/1000000)⟩, ⟨areaIndex (1,5,6),true,(36639/250000)⟩, ⟨areaIndex (6,7,8),true,(73453/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 46,[18, 8, 16],⟨areaIndex (0,2,4),true,(277187/500000)⟩⟩, .regular ⟨.polynomial 106,[19, 58, 342],⟨areaIndex (0,2,5),true,(3043/6250)⟩⟩,
   .regular ⟨.polynomial 116,[371, 41, 334],⟨areaIndex (0,3,5),true,(179419/250000)⟩⟩, .regular ⟨.polynomial 48,[11, 365, 57],⟨areaIndex (0,4,8),true,(126573/250000)⟩⟩,
   .regular ⟨.polynomial 49,[61, 366, 7],⟨areaIndex (0,5,8),true,(538227/1000000)⟩⟩, .regular ⟨.polynomial 50,[20, 360, 10],⟨areaIndex (1,2,3),true,(423697/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[23, 358, 22],⟨areaIndex (1,2,4),true,(519231/1000000)⟩⟩, .regular ⟨.polynomial 51,[318, 359, 23],⟨areaIndex (1,2,6),false,(136861/500000)⟩⟩,
   .regular ⟨.polynomial 91,[25, 18, 349],⟨areaIndex (1,2,5),true,(119533/250000)⟩⟩, .regular ⟨.polynomial 52,[24, 73, 344],⟨areaIndex (1,2,8),true,(393979/1000000)⟩⟩,
   .regular ⟨.polynomial 117,[19, 362, 16],⟨areaIndex (1,3,4),true,(202967/250000)⟩⟩, .regular ⟨.polynomial 54,[363, 18, 65],⟨areaIndex (1,4,8),true,(583219/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(583219/1000000)⟩, ⟨areaIndex (1,3,4),true,(202967/250000)⟩, ⟨areaIndex (1,2,8),true,(393979/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(119533/250000)⟩, ⟨areaIndex (1,2,6),false,(136861/500000)⟩, ⟨areaIndex (1,2,4),true,(519231/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(423697/1000000)⟩, ⟨areaIndex (0,5,8),true,(538227/1000000)⟩, ⟨areaIndex (0,4,8),true,(126573/250000)⟩,
   ⟨areaIndex (0,3,5),true,(179419/250000)⟩, ⟨areaIndex (0,2,5),true,(3043/6250)⟩, ⟨areaIndex (0,2,4),true,(277187/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 93,[22, 72, 59],⟨areaIndex (1,5,7),true,(224227/500000)⟩⟩, .regular ⟨.polynomial 118,[23, 20, 16],⟨areaIndex (1,5,8),true,(641549/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[24, 73, 36],⟨areaIndex (1,5,9),true,(45483/62500)⟩⟩, .regular ⟨.polynomial 95,[79, 16, 35],⟨areaIndex (1,8,9),true,(19147/50000)⟩⟩,
   .regular ⟨.polynomial 55,[358, 351, 29],⟨areaIndex (2,4,8),true,(439931/1000000)⟩⟩, .regular ⟨.polynomial 56,[357, 352, 29],⟨areaIndex (2,5,8),true,(106867/200000)⟩⟩,
   .regular ⟨.polynomial 57,[32, 353, 29],⟨areaIndex (2,6,8),true,(170007/500000)⟩⟩, .regular ⟨.polynomial 58,[38, 350, 32],⟨areaIndex (3,4,7),true,(220653/500000)⟩⟩,
   .regular ⟨.polynomial 59,[352, 351, 32],⟨areaIndex (3,5,7),true,(120651/250000)⟩⟩, .support 60 ⟨areaIndex (0,3,5), areaIndex (0,3,4), areaIndex (0,4,5), (897/1000)⟩ [18, 339] ⟨areaIndex (0,4,5),true,(113157/1000000)⟩,
   .regular ⟨.polynomial 96,[43],⟨areaIndex (2,3,4),false,(817729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,3,5, false⟩,[343, 364, 80, 41, 20, 368],⟨areaIndex (3,5,6),true,(392053/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(392053/1000000)⟩, ⟨areaIndex (2,3,4),false,(817729/1000000)⟩, ⟨areaIndex (0,4,5),true,(113157/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(120651/250000)⟩, ⟨areaIndex (3,4,7),true,(220653/500000)⟩, ⟨areaIndex (2,6,8),true,(170007/500000)⟩,
   ⟨areaIndex (2,5,8),true,(106867/200000)⟩, ⟨areaIndex (2,4,8),true,(439931/1000000)⟩, ⟨areaIndex (1,8,9),true,(19147/50000)⟩,
   ⟨areaIndex (1,5,9),true,(45483/62500)⟩, ⟨areaIndex (1,5,8),true,(641549/1000000)⟩, ⟨areaIndex (1,5,7),true,(224227/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[344, 365, 81, 42, 20, 7, 352],⟨areaIndex (4,6,8),true,(276827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[342, 357, 20, 394, 343, 3],⟨areaIndex (0,4,8),false,(1403/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[343, 358, 21, 395, 408, 334, 49],⟨areaIndex (1,4,8),false,(79887/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[344, 359, 22, 396, 72, 382, 14],⟨areaIndex (1,7,8),true,(138789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[345, 360, 23, 397, 27, 5, 49],⟨areaIndex (2,4,8),false,(133469/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[346, 361, 24, 398, 27, 265],⟨areaIndex (2,5,8),false,(631669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,1,7, false⟩,[4, 5, 392, 38, 75, 63, 2],⟨areaIndex (1,6,7),true,(177209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,0,3, false⟩,[328, 34, 393, 88, 28, 400],⟨areaIndex (0,3,6),true,(13913/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,9, false⟩,[329, 35, 394, 89, 409, 17, 16],⟨areaIndex (1,6,9),true,(10009/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[345, 38, 388, 48, 60, 75, 402],⟨areaIndex (0,7,8),true,(208719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,0,5, true⟩,[345, 50, 386, 51, 415, 32, 12],⟨areaIndex (0,5,6),true,(671/4000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,1,8, true⟩,[346, 51, 387, 52, 25, 8],⟨areaIndex (1,6,8),false,(12473/50000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,6,8),false,(12473/50000)⟩, ⟨areaIndex (0,5,6),true,(671/4000)⟩, ⟨areaIndex (0,7,8),true,(208719/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(10009/31250)⟩, ⟨areaIndex (0,3,6),true,(13913/100000)⟩, ⟨areaIndex (1,6,7),true,(177209/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(631669/1000000)⟩, ⟨areaIndex (2,4,8),false,(133469/250000)⟩, ⟨areaIndex (1,7,8),true,(138789/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(79887/125000)⟩, ⟨areaIndex (0,4,8),false,(1403/2500)⟩, ⟨areaIndex (4,6,8),true,(276827/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 6,2,8, true⟩,[347, 52, 388, 53, 345, 7],⟨areaIndex (2,6,8),false,(20927/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[347, 378, 47, 54, 70, 379, 89],⟨areaIndex (4,6,7),true,(170073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,8, true⟩,[348, 379, 48, 55, 26, 21, 366],⟨areaIndex (4,6,8),true,(27709/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,0,6, true⟩,[348, 374, 11, 54, 419, 57, 401],⟨areaIndex (0,6,7),true,(16709/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[349, 375, 12, 55, 63, 61, 368],⟨areaIndex (4,5,7),true,(1611/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,6,8, true⟩,[350, 376, 13, 56, 48, 22],⟨areaIndex (6,7,8),true,(29417/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,8,9, true⟩,[351, 377, 14, 57, 26, 270],⟨areaIndex (7,8,9),true,(124489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,3,5, true⟩,[351, 49, 395, 52, 350, 377],⟨areaIndex (3,5,6),false,(234001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,2, true⟩,[351, 376, 30, 68, 356, 354],⟨areaIndex (1,2,8),false,(457697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 6,3,7, true⟩,[275, 48, 52, 55, 400, 24, 376],⟨areaIndex (3,6,7),true,(13299/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[23, 26, 388, 51, 387, 22, 375],⟨areaIndex (5,6,7),true,(127011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,6, false⟩,[18, 60, 382, 389, 39, 399, 11],⟨areaIndex (1,6,7),false,(102807/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,6,7),false,(102807/500000)⟩, ⟨areaIndex (5,6,7),true,(127011/1000000)⟩, ⟨areaIndex (3,6,7),true,(13299/62500)⟩,
   ⟨areaIndex (1,2,8),false,(457697/1000000)⟩, ⟨areaIndex (3,5,6),false,(234001/500000)⟩, ⟨areaIndex (7,8,9),true,(124489/1000000)⟩,
   ⟨areaIndex (6,7,8),true,(29417/200000)⟩, ⟨areaIndex (4,5,7),true,(1611/12500)⟩, ⟨areaIndex (0,6,7),true,(16709/125000)⟩,
   ⟨areaIndex (4,6,8),true,(27709/100000)⟩, ⟨areaIndex (4,6,7),true,(170073/1000000)⟩, ⟨areaIndex (2,6,8),false,(20927/50000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[18, 60, 383, 388, 386, 276],⟨areaIndex (2,7,9),true,(50209/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,6), 7,0,1, false⟩,[12, 7, 384, 63, 433, 429, 76],⟨areaIndex (0,1,7),true,(121209/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[370, 15, 391],⟨areaIndex (0,2,6),false,(131513/500000)⟩⟩, .regular ⟨.polynomial 64,[426, 17, 386],⟨areaIndex (0,2,8),true,(12681/25000)⟩⟩,
   .regular ⟨.polynomial 2,[421, 47, 384],⟨areaIndex (0,3,5),true,(724227/1000000)⟩⟩, .regular ⟨.polynomial 65,[61, 415, 14],⟨areaIndex (0,4,8),true,(509671/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[19, 14, 7],⟨areaIndex (0,5,7),true,(428433/1000000)⟩⟩, .regular ⟨.polynomial 67,[20, 417, 58],⟨areaIndex (0,5,8),true,(107847/200000)⟩⟩,
   .regular ⟨.polynomial 68,[22, 417, 13],⟨areaIndex (0,8,9),true,(13319/31250)⟩⟩, .regular ⟨.polynomial 72,[72, 29, 392],⟨areaIndex (1,2,8),true,(197353/500000)⟩⟩,
   .regular ⟨.polynomial 72,[13, 30, 393],⟨areaIndex (1,2,7),false,(56477/250000)⟩⟩, .regular ⟨.polynomial 119,[83, 45, 391],⟨areaIndex (1,3,5),true,(433849/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(433849/500000)⟩, ⟨areaIndex (1,2,7),false,(56477/250000)⟩, ⟨areaIndex (1,2,8),true,(197353/500000)⟩,
   ⟨areaIndex (0,8,9),true,(13319/31250)⟩, ⟨areaIndex (0,5,8),true,(107847/200000)⟩, ⟨areaIndex (0,5,7),true,(428433/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(509671/1000000)⟩, ⟨areaIndex (0,3,5),true,(724227/1000000)⟩, ⟨areaIndex (0,2,8),true,(12681/25000)⟩,
   ⟨areaIndex (0,2,6),false,(131513/500000)⟩, ⟨areaIndex (0,1,7),true,(121209/1000000)⟩, ⟨areaIndex (2,7,9),true,(50209/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 97,[412, 29, 22],⟨areaIndex (1,4,7),true,(220141/500000)⟩⟩, .regular ⟨.polynomial 74,[413, 68, 22],⟨areaIndex (1,4,8),true,(293299/500000)⟩⟩,
   .regular ⟨.polynomial 75,[72, 31, 15],⟨areaIndex (1,5,7),true,(56347/125000)⟩⟩, .regular ⟨.polynomial 108,[73, 30, 85],⟨areaIndex (1,5,9),true,(365459/500000)⟩⟩,
   .regular ⟨.polynomial 98,[36, 65, 21],⟨areaIndex (1,8,9),true,(384343/1000000)⟩⟩, .regular ⟨.polynomial 120,[70, 79, 19],⟨areaIndex (2,3,6),true,(15021/31250)⟩⟩,
   .regular ⟨.polynomial 99,[450, 34, 446, 66, 15],⟨areaIndex (0,1,3),true,(63343/250000)⟩⟩, .regular ⟨.polynomial 77,[451, 429, 447, 15, 16],⟨areaIndex (0,1,8),true,(212231/1000000)⟩⟩,
   .regular ⟨.polynomial 121,[449, 14, 0, 46, 365],⟨areaIndex (0,1,4),true,(151/1250)⟩⟩, .regular ⟨.polynomial 78,[16, 431, 438, 34, 366],⟨areaIndex (0,3,6),true,(140319/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[35, 13, 433, 432, 367],⟨areaIndex (0,6,9),true,(230113/1000000)⟩⟩, .regular ⟨.polynomial 109,[2, 399, 49, 9, 45],⟨areaIndex (1,4,5),true,(17287/125000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(17287/125000)⟩, ⟨areaIndex (0,6,9),true,(230113/1000000)⟩, ⟨areaIndex (0,3,6),true,(140319/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(151/1250)⟩, ⟨areaIndex (0,1,8),true,(212231/1000000)⟩, ⟨areaIndex (0,1,3),true,(63343/250000)⟩,
   ⟨areaIndex (2,3,6),true,(15021/31250)⟩, ⟨areaIndex (1,8,9),true,(384343/1000000)⟩, ⟨areaIndex (1,5,9),true,(365459/500000)⟩,
   ⟨areaIndex (1,5,7),true,(56347/125000)⟩, ⟨areaIndex (1,4,8),true,(293299/500000)⟩, ⟨areaIndex (1,4,7),true,(220141/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 83,[37, 410, 435, 413, 392],⟨areaIndex (5,6,9),true,(10597/40000)⟩⟩, .regular ⟨.polynomial 17,[418, 402, 414, 407, 29],⟨areaIndex (2,4,5),true,(183663/1000000)⟩⟩,
   .regular ⟨.polynomial 122,[454, 90, 92, 426, 66],⟨areaIndex (0,4,6),true,(14093/100000)⟩⟩, .regular ⟨.polynomial 123,[12, 410, 47, 415, 369],⟨areaIndex (1,2,7),true,(164051/1000000)⟩⟩,
   .regular ⟨.polynomial 124,[8, 408, 445, 62, 373],⟨areaIndex (1,3,8),true,(13431/100000)⟩⟩, .regular ⟨.polynomial 100,[49, 305, 12, 412, 32],⟨areaIndex (7,8,9),true,(124783/1000000)⟩⟩,
   .regular ⟨.polynomial 110,[1, 406, 16, 410, 308],⟨areaIndex (3,4,8),true,(19041/200000)⟩⟩, .regular ⟨.polynomial 24,[73, 44, 424, 459, 70, 9, 386],⟨areaIndex (0,2,6),true,(229129/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[73, 442, 96, 12, 432, 28, 54],⟨areaIndex (1,2,6),true,(241069/1000000)⟩⟩, .regular ⟨.polynomial 101,[7, 443, 410, 29, 422, 27, 378],⟨areaIndex (2,4,6),true,(37773/200000)⟩⟩,
   .regular ⟨.polynomial 88,[0, 443, 44, 455, 424, 11, 397],⟨areaIndex (2,6,7),true,(101037/1000000)⟩⟩, .regular ⟨.polynomial 30,[425, 6, 418, 72, 66, 438, 395],⟨areaIndex (4,7,8),true,(25637/100000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(25637/100000)⟩, ⟨areaIndex (2,6,7),true,(101037/1000000)⟩, ⟨areaIndex (2,4,6),true,(37773/200000)⟩,
   ⟨areaIndex (1,2,6),true,(241069/1000000)⟩, ⟨areaIndex (0,2,6),true,(229129/1000000)⟩, ⟨areaIndex (3,4,8),true,(19041/200000)⟩,
   ⟨areaIndex (7,8,9),true,(124783/1000000)⟩, ⟨areaIndex (1,3,8),true,(13431/100000)⟩, ⟨areaIndex (1,2,7),true,(164051/1000000)⟩,
   ⟨areaIndex (0,4,6),true,(14093/100000)⟩, ⟨areaIndex (2,4,5),true,(183663/1000000)⟩, ⟨areaIndex (5,6,9),true,(10597/40000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 31,[424, 7, 419, 24, 66, 439, 396],⟨areaIndex (5,7,8),true,(11919/40000)⟩⟩, .regular ⟨.polynomial 125,[430, 437, 426, 74, 19, 13, 396],⟨areaIndex (3,5,6),true,(395551/1000000)⟩⟩,
   .regular ⟨.polynomial 112,[64, 93, 414, 466, 30, 438, 60],⟨areaIndex (1,5,6),true,(148427/1000000)⟩⟩, .regular ⟨.polynomial 36,[20, 428, 17, 78, 467, 432, 407],⟨areaIndex (1,3,6),true,(320673/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[468, 70, 450, 79, 20, 429, 408],⟨areaIndex (1,6,8),true,(217453/1000000)⟩⟩, .regular ⟨.polynomial 126,[14, 427, 18, 15, 454, 430, 409],⟨areaIndex (4,6,9),true,(4037/12500)⟩⟩,
   .regular ⟨.polynomial 38,[79, 431, 442, 435, 2, 16, 400],⟨areaIndex (3,4,6),true,(50517/125000)⟩⟩, .regular ⟨.polynomial 40,[38, 426, 423, 466, 460, 431, 388],⟨areaIndex (2,3,7),true,(169029/1000000)⟩⟩,
   .regular ⟨.polynomial 113,[476, 46, 12, 447, 472, 0, 84],⟨areaIndex (0,3,7),true,(103787/500000)⟩⟩, .regular ⟨.polynomial 105,[76, 6, 31, 434, 35, 422, 404],⟨areaIndex (5,6,8),true,(56481/200000)⟩⟩,
   .regular ⟨.polynomial 114,[429, 30, 66, 432, 35, 321, 49],⟨areaIndex (5,7,9),true,(6859/62500)⟩⟩, .regular ⟨.polynomial 115,[479, 0, 86, 456, 476, 46, 415],⟨areaIndex (1,7,9),true,(122211/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(122211/1000000)⟩, ⟨areaIndex (5,7,9),true,(6859/62500)⟩, ⟨areaIndex (5,6,8),true,(56481/200000)⟩,
   ⟨areaIndex (0,3,7),true,(103787/500000)⟩, ⟨areaIndex (2,3,7),true,(169029/1000000)⟩, ⟨areaIndex (3,4,6),true,(50517/125000)⟩,
   ⟨areaIndex (4,6,9),true,(4037/12500)⟩, ⟨areaIndex (1,6,8),true,(217453/1000000)⟩, ⟨areaIndex (1,3,6),true,(320673/1000000)⟩,
   ⟨areaIndex (1,5,6),true,(148427/1000000)⟩, ⟨areaIndex (3,5,6),true,(395551/1000000)⟩, ⟨areaIndex (5,7,8),true,(11919/40000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 45,[471, 3, 4],⟨areaIndex (0,2,3),true,(145531/250000)⟩⟩, .regular ⟨.polynomial 46,[17, 22, 15],⟨areaIndex (0,2,4),true,(139731/250000)⟩⟩,
   .regular ⟨.polynomial 106,[18, 63, 439],⟨areaIndex (0,2,5),true,(489879/1000000)⟩⟩, .regular ⟨.polynomial 127,[468, 45, 20],⟨areaIndex (0,3,4),true,(174469/250000)⟩⟩,
   .regular ⟨.polynomial 116,[469, 44, 432],⟨areaIndex (0,3,5),true,(145047/200000)⟩⟩, .regular ⟨.polynomial 48,[26, 463, 62],⟨areaIndex (0,4,8),true,(25551/50000)⟩⟩,
   .regular ⟨.polynomial 49,[67, 464, 8],⟨areaIndex (0,5,8),true,(108631/200000)⟩⟩, .regular ⟨.polynomial 128,[69, 464, 25],⟨areaIndex (0,8,9),true,(213251/500000)⟩⟩,
   .regular ⟨.polynomial 50,[28, 459, 12],⟨areaIndex (1,2,3),true,(2663/6250)⟩⟩, .regular ⟨.polynomial 51,[24, 457, 23],⟨areaIndex (1,2,4),true,(261467/500000)⟩⟩,
   .regular ⟨.polynomial 51,[417, 458, 24],⟨areaIndex (1,2,6),false,(4258/15625)⟩⟩, .regular ⟨.polynomial 91,[26, 20, 448],⟨areaIndex (1,2,5),true,(7539/15625)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(7539/15625)⟩, ⟨areaIndex (1,2,6),false,(4258/15625)⟩, ⟨areaIndex (1,2,4),true,(261467/500000)⟩,
   ⟨areaIndex (1,2,3),true,(2663/6250)⟩, ⟨areaIndex (0,8,9),true,(213251/500000)⟩, ⟨areaIndex (0,5,8),true,(108631/200000)⟩,
   ⟨areaIndex (0,4,8),true,(25551/50000)⟩, ⟨areaIndex (0,3,5),true,(145047/200000)⟩, ⟨areaIndex (0,3,4),true,(174469/250000)⟩,
   ⟨areaIndex (0,2,5),true,(489879/1000000)⟩, ⟨areaIndex (0,2,4),true,(139731/250000)⟩, ⟨areaIndex (0,2,3),true,(145531/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 52,[32, 80, 443],⟨areaIndex (1,2,8),true,(1237/3125)⟩⟩, .regular ⟨.polynomial 117,[21, 461, 18],⟨areaIndex (1,3,4),true,(817809/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[462, 21, 71],⟨areaIndex (1,4,8),true,(587543/1000000)⟩⟩, .regular ⟨.polynomial 93,[24, 80, 64],⟨areaIndex (1,5,7),true,(452647/1000000)⟩⟩,
   .regular ⟨.polynomial 118,[25, 23, 18],⟨areaIndex (1,5,8),true,(129657/200000)⟩⟩, .regular ⟨.polynomial 94,[26, 80, 40],⟨areaIndex (1,5,9),true,(18341/25000)⟩⟩,
   .regular ⟨.polynomial 129,[66, 25, 86],⟨areaIndex (6,7,8),true,(37657/250000)⟩⟩, .regular ⟨.polynomial 95,[87, 19, 37],⟨areaIndex (1,8,9),true,(385783/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[458, 451, 32],⟨areaIndex (2,4,8),true,(44237/100000)⟩⟩, .regular ⟨.polynomial 56,[457, 452, 32],⟨areaIndex (2,5,8),true,(267853/500000)⟩⟩,
   .regular ⟨.polynomial 58,[39, 449, 34],⟨areaIndex (3,4,7),true,(17783/40000)⟩⟩, .regular ⟨.polynomial 59,[451, 450, 34],⟨areaIndex (3,5,7),true,(19359/40000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(19359/40000)⟩, ⟨areaIndex (3,4,7),true,(17783/40000)⟩, ⟨areaIndex (2,5,8),true,(267853/500000)⟩,
   ⟨areaIndex (2,4,8),true,(44237/100000)⟩, ⟨areaIndex (1,8,9),true,(385783/1000000)⟩, ⟨areaIndex (6,7,8),true,(37657/250000)⟩,
   ⟨areaIndex (1,5,9),true,(18341/25000)⟩, ⟨areaIndex (1,5,8),true,(129657/200000)⟩, ⟨areaIndex (1,5,7),true,(452647/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(587543/1000000)⟩, ⟨areaIndex (1,3,4),true,(817809/1000000)⟩, ⟨areaIndex (1,2,8),true,(1237/3125)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.support 60 ⟨areaIndex (0,3,5), areaIndex (0,3,4), areaIndex (0,4,5), (897/1000)⟩ [19, 438] ⟨areaIndex (0,4,5),true,(114349/1000000)⟩, .support 61 ⟨areaIndex (0,3,4), areaIndex (0,3,5), areaIndex (3,4,5), (897/1000)⟩ [21, 438] ⟨areaIndex (3,4,5),true,(93221/1000000)⟩,
   .regular ⟨.polynomial 62,[0],⟨areaIndex (2,3,5),false,(906779/1000000)⟩⟩, .regular ⟨.polynomial 96,[49],⟨areaIndex (2,3,4),false,(816337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[444, 465, 89, 44, 22, 7, 452],⟨areaIndex (4,6,8),true,(55823/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[442, 457, 22, 494, 443, 4],⟨areaIndex (0,4,8),false,(561057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[443, 458, 23, 495, 57, 434, 54],⟨areaIndex (1,4,8),false,(638719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[444, 459, 24, 496, 77, 482, 15],⟨areaIndex (1,7,8),true,(34853/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[445, 460, 25, 497, 31, 473],⟨areaIndex (2,3,8),true,(21141/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[446, 461, 26, 498, 31, 5, 55],⟨areaIndex (2,4,8),false,(266053/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[447, 462, 27, 499, 31, 7],⟨areaIndex (2,5,8),false,(315571/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,5,7, true⟩,[448, 463, 28, 500, 76, 432],⟨areaIndex (5,7,8),false,(188871/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (5,7,8),false,(188871/500000)⟩, ⟨areaIndex (2,5,8),false,(315571/500000)⟩, ⟨areaIndex (2,4,8),false,(266053/500000)⟩,
   ⟨areaIndex (2,3,8),true,(21141/125000)⟩, ⟨areaIndex (1,7,8),true,(34853/250000)⟩, ⟨areaIndex (1,4,8),false,(638719/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(561057/1000000)⟩, ⟨areaIndex (4,6,8),true,(55823/200000)⟩, ⟨areaIndex (2,3,4),false,(816337/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(906779/1000000)⟩, ⟨areaIndex (3,4,5),true,(93221/1000000)⟩, ⟨areaIndex (0,4,5),true,(114349/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,8,4), 6,1,7, false⟩,[6, 7, 494, 57, 82, 71, 4],⟨areaIndex (1,6,7),true,(17867/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,0,3, false⟩,[430, 39, 495, 98, 32, 502],⟨areaIndex (0,3,6),true,(140477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,0,9, false⟩,[431, 40, 496, 99, 497, 30],⟨areaIndex (0,6,9),true,(57549/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,9, false⟩,[432, 41, 497, 100, 512, 21, 19],⟨areaIndex (1,6,9),true,(16119/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[448, 44, 491, 60, 68, 84, 505],⟨areaIndex (0,7,8),true,(209697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,0,5, true⟩,[448, 55, 489, 56, 518, 38, 16],⟨areaIndex (0,5,6),true,(84431/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,1,3, true⟩,[449, 56, 490, 57, 33, 446],⟨areaIndex (1,3,6),false,(361313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,1,8, true⟩,[450, 57, 491, 58, 30, 12],⟨areaIndex (1,6,8),false,(15473/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,2,8, true⟩,[451, 58, 492, 59, 95, 10],⟨areaIndex (2,6,8),false,(417493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[451, 482, 54, 60, 80, 483, 100],⟨areaIndex (4,6,7),true,(34233/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,8, true⟩,[452, 483, 55, 61, 31, 25, 470],⟨areaIndex (4,6,8),true,(69947/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,0,6, true⟩,[98, 478, 15, 67, 523, 63, 505],⟨areaIndex (0,6,7),true,(2101/15625)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(2101/15625)⟩, ⟨areaIndex (4,6,8),true,(69947/250000)⟩, ⟨areaIndex (4,6,7),true,(34233/200000)⟩,
   ⟨areaIndex (2,6,8),false,(417493/1000000)⟩, ⟨areaIndex (1,6,8),false,(15473/62500)⟩, ⟨areaIndex (1,3,6),false,(361313/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(84431/500000)⟩, ⟨areaIndex (0,7,8),true,(209697/1000000)⟩, ⟨areaIndex (1,6,9),true,(16119/50000)⟩,
   ⟨areaIndex (0,6,9),true,(57549/250000)⟩, ⟨areaIndex (0,3,6),true,(140477/1000000)⟩, ⟨areaIndex (1,6,7),true,(17867/100000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[99, 479, 16, 68, 72, 70, 472],⟨areaIndex (4,5,7),true,(129819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,8,9, true⟩,[100, 480, 17, 69, 29, 373],⟨areaIndex (7,8,9),true,(25057/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,3,5, true⟩,[454, 55, 498, 58, 453, 24],⟨areaIndex (3,5,6),false,(116149/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,2, true⟩,[454, 479, 34, 70, 459, 457],⟨areaIndex (1,2,8),false,(228773/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 6,3,7, true⟩,[378, 54, 59, 61, 503, 28, 479],⟨areaIndex (3,6,7),true,(21373/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[25, 30, 491, 57, 490, 63, 478],⟨areaIndex (5,6,7),true,(127467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,6, false⟩,[20, 66, 485, 492, 43, 502, 10],⟨areaIndex (1,6,7),false,(20427/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[20, 66, 486, 491, 489, 379],⟨areaIndex (2,7,9),true,(100501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,6), 7,0,1, false⟩,[11, 37, 487, 69, 536, 532, 84],⟨areaIndex (0,1,7),true,(60927/500000)⟩⟩, .regular ⟨.polynomial 63,[473, 15, 494],⟨areaIndex (0,2,6),false,(130957/500000)⟩⟩,
   .regular ⟨.polynomial 64,[529, 17, 489],⟨areaIndex (0,2,8),true,(254109/500000)⟩⟩, .regular ⟨.polynomial 2,[524, 52, 487],⟨areaIndex (0,3,5),true,(145831/200000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(145831/200000)⟩, ⟨areaIndex (0,2,8),true,(254109/500000)⟩, ⟨areaIndex (0,2,6),false,(130957/500000)⟩,
   ⟨areaIndex (0,1,7),true,(60927/500000)⟩, ⟨areaIndex (2,7,9),true,(100501/1000000)⟩, ⟨areaIndex (1,6,7),false,(20427/100000)⟩,
   ⟨areaIndex (5,6,7),true,(127467/1000000)⟩, ⟨areaIndex (3,6,7),true,(21373/100000)⟩, ⟨areaIndex (1,2,8),false,(228773/500000)⟩,
   ⟨areaIndex (3,5,6),false,(116149/250000)⟩, ⟨areaIndex (7,8,9),true,(25057/200000)⟩, ⟨areaIndex (4,5,7),true,(129819/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 65,[81, 518, 13],⟨areaIndex (0,4,8),true,(256859/500000)⟩⟩, .regular ⟨.polynomial 130,[82, 22, 67],⟨areaIndex (0,4,9),true,(347043/500000)⟩⟩,
   .regular ⟨.polynomial 67,[20, 520, 64],⟨areaIndex (0,5,8),true,(544267/1000000)⟩⟩, .regular ⟨.polynomial 68,[22, 520, 13],⟨areaIndex (0,8,9),true,(213991/500000)⟩⟩,
   .regular ⟨.polynomial 72,[84, 32, 495],⟨areaIndex (1,2,8),true,(396463/1000000)⟩⟩, .regular ⟨.polynomial 72,[13, 33, 496],⟨areaIndex (1,2,7),false,(112567/500000)⟩⟩,
   .regular ⟨.polynomial 119,[85, 49, 494],⟨areaIndex (1,3,5),true,(175119/200000)⟩⟩, .regular ⟨.polynomial 97,[515, 30, 21],⟨areaIndex (1,4,7),true,(88567/200000)⟩⟩,
   .regular ⟨.polynomial 74,[516, 75, 21],⟨areaIndex (1,4,8),true,(590241/1000000)⟩⟩, .regular ⟨.polynomial 75,[78, 32, 15],⟨areaIndex (1,5,7),true,(113641/250000)⟩⟩,
   .regular ⟨.polynomial 108,[79, 30, 93],⟨areaIndex (1,5,9),true,(183933/250000)⟩⟩, .regular ⟨.polynomial 98,[39, 71, 21],⟨areaIndex (1,8,9),true,(96727/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(96727/250000)⟩, ⟨areaIndex (1,5,9),true,(183933/250000)⟩, ⟨areaIndex (1,5,7),true,(113641/250000)⟩,
   ⟨areaIndex (1,4,8),true,(590241/1000000)⟩, ⟨areaIndex (1,4,7),true,(88567/200000)⟩, ⟨areaIndex (1,3,5),true,(175119/200000)⟩,
   ⟨areaIndex (1,2,7),false,(112567/500000)⟩, ⟨areaIndex (1,2,8),true,(396463/1000000)⟩, ⟨areaIndex (0,8,9),true,(213991/500000)⟩,
   ⟨areaIndex (0,5,8),true,(544267/1000000)⟩, ⟨areaIndex (0,4,9),true,(347043/500000)⟩, ⟨areaIndex (0,4,8),true,(256859/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 131,[39, 51, 89],⟨areaIndex (2,3,4),true,(706703/1000000)⟩⟩, .regular ⟨.polynomial 99,[553, 35, 549, 72, 15],⟨areaIndex (0,1,3),true,(256579/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[554, 532, 550, 15, 16],⟨areaIndex (0,1,8),true,(213479/1000000)⟩⟩, .regular ⟨.polynomial 121,[552, 14, 0, 50, 468],⟨areaIndex (0,1,4),true,(61053/500000)⟩⟩,
   .regular ⟨.polynomial 78,[16, 534, 541, 34, 469],⟨areaIndex (0,3,6),true,(141269/1000000)⟩⟩, .regular ⟨.polynomial 79,[35, 13, 536, 535, 470],⟨areaIndex (0,6,9),true,(231421/1000000)⟩⟩,
   .regular ⟨.polynomial 109,[2, 502, 53, 9, 48],⟨areaIndex (1,4,5),true,(140537/1000000)⟩⟩, .regular ⟨.polynomial 83,[37, 513, 538, 516, 495],⟨areaIndex (5,6,9),true,(53173/200000)⟩⟩,
   .regular ⟨.polynomial 17,[521, 505, 517, 54, 29],⟨areaIndex (2,4,5),true,(92527/500000)⟩⟩, .regular ⟨.polynomial 122,[557, 95, 97, 529, 70],⟨areaIndex (0,4,6),true,(17831/125000)⟩⟩,
   .regular ⟨.polynomial 123,[12, 513, 50, 518, 46],⟨areaIndex (1,2,7),true,(165329/1000000)⟩⟩, .regular ⟨.polynomial 124,[8, 511, 548, 66, 476],⟨areaIndex (1,3,8),true,(67783/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(67783/500000)⟩, ⟨areaIndex (1,2,7),true,(165329/1000000)⟩, ⟨areaIndex (0,4,6),true,(17831/125000)⟩,
   ⟨areaIndex (2,4,5),true,(92527/500000)⟩, ⟨areaIndex (5,6,9),true,(53173/200000)⟩, ⟨areaIndex (1,4,5),true,(140537/1000000)⟩,
   ⟨areaIndex (0,6,9),true,(231421/1000000)⟩, ⟨areaIndex (0,3,6),true,(141269/1000000)⟩, ⟨areaIndex (0,1,4),true,(61053/500000)⟩,
   ⟨areaIndex (0,1,8),true,(213479/1000000)⟩, ⟨areaIndex (0,1,3),true,(256579/1000000)⟩, ⟨areaIndex (2,3,4),true,(706703/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 100,[52, 408, 12, 515, 32],⟨areaIndex (7,8,9),true,(25111/200000)⟩⟩, .regular ⟨.polynomial 110,[1, 509, 16, 513, 411],⟨areaIndex (3,4,8),true,(23963/250000)⟩⟩,
   .regular ⟨.polynomial 24,[77, 44, 527, 562, 74, 9, 489],⟨areaIndex (0,2,6),true,(231197/1000000)⟩⟩, .regular ⟨.polynomial 25,[77, 545, 101, 12, 535, 28, 57],⟨areaIndex (1,2,6),true,(7587/31250)⟩⟩,
   .regular ⟨.polynomial 101,[7, 546, 513, 29, 525, 27, 481],⟨areaIndex (2,4,6),true,(94937/500000)⟩⟩, .regular ⟨.polynomial 88,[0, 546, 43, 558, 527, 11, 500],⟨areaIndex (2,6,7),true,(101643/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[528, 6, 521, 76, 69, 541, 498],⟨areaIndex (4,7,8),true,(32269/125000)⟩⟩, .regular ⟨.polynomial 31,[527, 7, 522, 24, 69, 542, 499],⟨areaIndex (5,7,8),true,(6001/20000)⟩⟩,
   .regular ⟨.polynomial 112,[67, 99, 516, 568, 29, 540, 62],⟨areaIndex (1,5,6),true,(149951/1000000)⟩⟩, .regular ⟨.polynomial 36,[19, 530, 16, 81, 569, 534, 509],⟨areaIndex (1,3,6),true,(161643/500000)⟩⟩,
   .regular ⟨.polynomial 37,[570, 72, 552, 82, 19, 531, 510],⟨areaIndex (1,6,8),true,(218693/1000000)⟩⟩, .regular ⟨.polynomial 132,[571, 529, 17, 83, 568, 532, 511],⟨areaIndex (1,6,9),true,(161357/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(161357/500000)⟩, ⟨areaIndex (1,6,8),true,(218693/1000000)⟩, ⟨areaIndex (1,3,6),true,(161643/500000)⟩,
   ⟨areaIndex (1,5,6),true,(149951/1000000)⟩, ⟨areaIndex (5,7,8),true,(6001/20000)⟩, ⟨areaIndex (4,7,8),true,(32269/125000)⟩,
   ⟨areaIndex (2,6,7),true,(101643/1000000)⟩, ⟨areaIndex (2,4,6),true,(94937/500000)⟩, ⟨areaIndex (1,2,6),true,(7587/31250)⟩,
   ⟨areaIndex (0,2,6),true,(231197/1000000)⟩, ⟨areaIndex (3,4,8),true,(23963/250000)⟩, ⟨areaIndex (7,8,9),true,(25111/200000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 126,[14, 530, 18, 15, 34, 533, 512],⟨areaIndex (4,6,9),true,(325499/1000000)⟩⟩, .regular ⟨.polynomial 38,[83, 534, 545, 538, 3, 16, 503],⟨areaIndex (3,4,6),true,(203483/500000)⟩⟩,
   .regular ⟨.polynomial 40,[38, 529, 526, 569, 563, 534, 491],⟨areaIndex (2,3,7),true,(42451/250000)⟩⟩, .regular ⟨.polynomial 113,[579, 46, 12, 550, 575, 0, 88],⟨areaIndex (0,3,7),true,(52447/250000)⟩⟩,
   .regular ⟨.polynomial 133,[91, 525, 27, 7, 86, 537, 507],⟨areaIndex (3,5,6),true,(199911/500000)⟩⟩, .regular ⟨.polynomial 105,[80, 8, 32, 538, 36, 526, 508],⟨areaIndex (5,6,8),true,(14259/50000)⟩⟩,
   .regular ⟨.polynomial 114,[533, 31, 70, 536, 36, 425, 50],⟨areaIndex (5,7,9),true,(111953/1000000)⟩⟩, .regular ⟨.polynomial 115,[583, 0, 91, 560, 580, 47, 519],⟨areaIndex (1,7,9),true,(123393/1000000)⟩⟩,
   .regular ⟨.polynomial 134,[79, 19, 528, 561, 43, 1, 497],⟨areaIndex (4,7,9),true,(136199/1000000)⟩⟩, .regular ⟨.polynomial 45,[576, 5, 6],⟨areaIndex (0,2,3),true,(585113/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[19, 24, 17],⟨areaIndex (0,2,4),true,(563719/1000000)⟩⟩, .regular ⟨.polynomial 106,[20, 65, 544],⟨areaIndex (0,2,5),true,(493059/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(493059/1000000)⟩, ⟨areaIndex (0,2,4),true,(563719/1000000)⟩, ⟨areaIndex (0,2,3),true,(585113/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(136199/1000000)⟩, ⟨areaIndex (1,7,9),true,(123393/1000000)⟩, ⟨areaIndex (5,7,9),true,(111953/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(14259/50000)⟩, ⟨areaIndex (3,5,6),true,(199911/500000)⟩, ⟨areaIndex (0,3,7),true,(52447/250000)⟩,
   ⟨areaIndex (2,3,7),true,(42451/250000)⟩, ⟨areaIndex (3,4,6),true,(203483/500000)⟩, ⟨areaIndex (4,6,9),true,(325499/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 127,[573, 47, 22],⟨areaIndex (0,3,4),true,(70257/100000)⟩⟩, .regular ⟨.polynomial 116,[574, 46, 537],⟨areaIndex (0,3,5),true,(730267/1000000)⟩⟩,
   .regular ⟨.polynomial 135,[28, 62, 64],⟨areaIndex (0,4,7),true,(448277/1000000)⟩⟩, .regular ⟨.polynomial 48,[29, 569, 64],⟨areaIndex (0,4,8),true,(128859/250000)⟩⟩,
   .regular ⟨.polynomial 49,[70, 570, 10],⟨areaIndex (0,5,8),true,(273521/500000)⟩⟩, .regular ⟨.polynomial 128,[72, 570, 28],⟨areaIndex (0,8,9),true,(107063/250000)⟩⟩,
   .regular ⟨.polynomial 50,[31, 565, 15],⟨areaIndex (1,2,3),true,(428133/1000000)⟩⟩, .regular ⟨.polynomial 51,[27, 563, 26],⟨areaIndex (1,2,4),true,(262829/500000)⟩⟩,
   .regular ⟨.polynomial 51,[523, 564, 27],⟨areaIndex (1,2,6),false,(271503/1000000)⟩⟩, .regular ⟨.polynomial 91,[29, 24, 554],⟨areaIndex (1,2,5),true,(97147/200000)⟩⟩,
   .regular ⟨.polynomial 117,[24, 566, 20],⟨areaIndex (1,3,4),true,(205813/250000)⟩⟩, .regular ⟨.polynomial 136,[35, 102, 547],⟨areaIndex (1,3,5),true,(876851/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(876851/1000000)⟩, ⟨areaIndex (1,3,4),true,(205813/250000)⟩, ⟨areaIndex (1,2,5),true,(97147/200000)⟩,
   ⟨areaIndex (1,2,6),false,(271503/1000000)⟩, ⟨areaIndex (1,2,4),true,(262829/500000)⟩, ⟨areaIndex (1,2,3),true,(428133/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(107063/250000)⟩, ⟨areaIndex (0,5,8),true,(273521/500000)⟩, ⟨areaIndex (0,4,8),true,(128859/250000)⟩,
   ⟨areaIndex (0,4,7),true,(448277/1000000)⟩, ⟨areaIndex (0,3,5),true,(730267/1000000)⟩, ⟨areaIndex (0,3,4),true,(70257/100000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 54,[568, 25, 73],⟨areaIndex (1,4,8),true,(591481/1000000)⟩⟩, .regular ⟨.polynomial 93,[28, 84, 67],⟨areaIndex (1,5,7),true,(57011/125000)⟩⟩,
   .regular ⟨.polynomial 118,[29, 27, 20],⟨areaIndex (1,5,8),true,(10216/15625)⟩⟩, .regular ⟨.polynomial 94,[30, 27, 43],⟨areaIndex (1,5,9),true,(73853/100000)⟩⟩,
   .regular ⟨.polynomial 129,[69, 29, 92],⟨areaIndex (6,7,8),true,(30767/200000)⟩⟩, .regular ⟨.polynomial 95,[93, 21, 40],⟨areaIndex (1,8,9),true,(9709/25000)⟩⟩,
   .regular ⟨.polynomial 55,[564, 557, 35],⟨areaIndex (2,4,8),true,(55519/125000)⟩⟩, .regular ⟨.polynomial 56,[563, 558, 35],⟨areaIndex (2,5,8),true,(537781/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[42, 555, 37],⟨areaIndex (3,4,7),true,(111751/250000)⟩⟩, .regular ⟨.polynomial 59,[557, 556, 37],⟨areaIndex (3,5,7),true,(9721/20000)⟩⟩,
   .support 60 ⟨areaIndex (0,3,5), areaIndex (0,3,4), areaIndex (0,4,5), (897/1000)⟩ [20, 544] ⟨areaIndex (0,4,5),true,(115143/1000000)⟩, .support 61 ⟨areaIndex (0,3,4), areaIndex (0,3,5), areaIndex (3,4,5), (897/1000)⟩ [22, 544] ⟨areaIndex (3,4,5),true,(11731/125000)⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(11731/125000)⟩, ⟨areaIndex (0,4,5),true,(115143/1000000)⟩, ⟨areaIndex (3,5,7),true,(9721/20000)⟩,
   ⟨areaIndex (3,4,7),true,(111751/250000)⟩, ⟨areaIndex (2,5,8),true,(537781/1000000)⟩, ⟨areaIndex (2,4,8),true,(55519/125000)⟩,
   ⟨areaIndex (1,8,9),true,(9709/25000)⟩, ⟨areaIndex (6,7,8),true,(30767/200000)⟩, ⟨areaIndex (1,5,9),true,(73853/100000)⟩,
   ⟨areaIndex (1,5,8),true,(10216/15625)⟩, ⟨areaIndex (1,5,7),true,(57011/125000)⟩, ⟨areaIndex (1,4,8),true,(591481/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 62,[0],⟨areaIndex (2,3,5),false,(113269/125000)⟩⟩, .regular ⟨.polynomial 96,[52],⟨areaIndex (2,3,4),false,(407473/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[550, 571, 92, 47, 23, 572, 85],⟨areaIndex (4,6,7),true,(86167/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[551, 572, 93, 48, 23, 8, 559],⟨areaIndex (4,6,8),true,(56243/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[549, 564, 23, 601, 550, 5],⟨areaIndex (0,4,8),false,(280481/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[550, 565, 24, 602, 63, 17],⟨areaIndex (1,3,8),true,(13563/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,6, false⟩,[551, 566, 25, 603, 614, 95, 45],⟨areaIndex (1,6,8),false,(245769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[552, 567, 26, 604, 82, 590, 17],⟨areaIndex (1,7,8),true,(139901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[553, 568, 27, 605, 33, 6, 59],⟨areaIndex (2,4,8),false,(530307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[554, 569, 28, 606, 33, 8],⟨areaIndex (2,5,8),false,(126057/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,1,7, false⟩,[5, 6, 600, 60, 85, 74, 2],⟨areaIndex (1,6,7),true,(179657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,3,5, true⟩,[554, 38, 600, 32, 556, 11, 539],⟨areaIndex (3,5,7),false,(562821/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(562821/1000000)⟩, ⟨areaIndex (1,6,7),true,(179657/1000000)⟩, ⟨areaIndex (2,5,8),false,(126057/200000)⟩,
   ⟨areaIndex (2,4,8),false,(530307/1000000)⟩, ⟨areaIndex (1,7,8),true,(139901/1000000)⟩, ⟨areaIndex (1,6,8),false,(245769/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(13563/100000)⟩, ⟨areaIndex (0,4,8),false,(280481/500000)⟩, ⟨areaIndex (4,6,8),true,(56243/200000)⟩,
   ⟨areaIndex (4,6,7),true,(86167/500000)⟩, ⟨areaIndex (2,3,4),false,(407473/500000)⟩, ⟨areaIndex (2,3,5),false,(113269/125000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(0,8,5), 6,0,3, false⟩,[537, 42, 602, 102, 34, 609],⟨areaIndex (0,3,6),true,(35361/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,0,9, false⟩,[538, 43, 603, 103, 604, 31],⟨areaIndex (0,6,9),true,(115749/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,9, false⟩,[539, 44, 604, 104, 619, 22, 20],⟨areaIndex (1,6,9),true,(324283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[555, 48, 598, 64, 72, 88, 612],⟨areaIndex (0,7,8),true,(210483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,0,5, true⟩,[555, 59, 596, 60, 625, 40, 17],⟨areaIndex (0,5,6),true,(169809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,1,3, true⟩,[556, 60, 597, 61, 34, 553],⟨areaIndex (1,3,6),false,(179683/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,2,8, true⟩,[557, 61, 598, 62, 98, 9],⟨areaIndex (2,6,8),false,(16657/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,8, true⟩,[557, 588, 58, 63, 30, 24, 575],⟨areaIndex (4,6,8),true,(141007/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,0,6, true⟩,[100, 583, 12, 69, 628, 65, 610],⟨areaIndex (0,6,7),true,(27051/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[101, 584, 13, 70, 74, 72, 577],⟨areaIndex (4,5,7),true,(130809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,8,9, true⟩,[102, 585, 14, 71, 28, 478],⟨areaIndex (7,8,9),true,(25203/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,3,5, true⟩,[559, 57, 603, 61, 558, 23],⟨areaIndex (3,5,6),false,(230649/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (3,5,6),false,(230649/500000)⟩, ⟨areaIndex (7,8,9),true,(25203/200000)⟩, ⟨areaIndex (4,5,7),true,(130809/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(27051/200000)⟩, ⟨areaIndex (4,6,8),true,(141007/500000)⟩, ⟨areaIndex (2,6,8),false,(16657/40000)⟩,
   ⟨areaIndex (1,3,6),false,(179683/500000)⟩, ⟨areaIndex (0,5,6),true,(169809/1000000)⟩, ⟨areaIndex (0,7,8),true,(210483/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(324283/1000000)⟩, ⟨areaIndex (0,6,9),true,(115749/500000)⟩, ⟨areaIndex (0,3,6),true,(35361/250000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,1,2, true⟩,[559, 584, 33, 18, 564, 562],⟨areaIndex (1,2,8),false,(228711/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 6,3,7, true⟩,[483, 55, 62, 64, 608, 27, 584],⟨areaIndex (3,6,7),true,(215063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[24, 29, 596, 59, 595, 57, 583],⟨areaIndex (5,6,7),true,(128013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,6, false⟩,[18, 68, 590, 597, 42, 607, 20],⟨areaIndex (1,6,7),false,(50767/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[18, 68, 591, 596, 594, 484],⟨areaIndex (2,7,9),true,(50319/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,6), 7,0,1, false⟩,[10, 36, 592, 71, 641, 637, 86],⟨areaIndex (0,1,7),true,(122407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,7, true⟩,[18, 70, 589, 590, 18],⟨areaIndex (5,7,8),false,(376821/1000000)⟩⟩, .regular ⟨.polynomial 63,[579, 14, 600],⟨areaIndex (0,2,6),false,(260967/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[635, 16, 595],⟨areaIndex (0,2,8),true,(127251/250000)⟩⟩, .regular ⟨.polynomial 2,[630, 52, 593],⟨areaIndex (0,3,5),true,(366521/500000)⟩⟩,
   .regular ⟨.polynomial 65,[84, 624, 14],⟨areaIndex (0,4,8),true,(258831/500000)⟩⟩, .regular ⟨.polynomial 130,[85, 21, 70],⟨areaIndex (0,4,9),true,(139929/200000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(139929/200000)⟩, ⟨areaIndex (0,4,8),true,(258831/500000)⟩, ⟨areaIndex (0,3,5),true,(366521/500000)⟩,
   ⟨areaIndex (0,2,8),true,(127251/250000)⟩, ⟨areaIndex (0,2,6),false,(260967/1000000)⟩, ⟨areaIndex (5,7,8),false,(376821/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(122407/1000000)⟩, ⟨areaIndex (2,7,9),true,(50319/500000)⟩, ⟨areaIndex (1,6,7),false,(50767/250000)⟩,
   ⟨areaIndex (5,6,7),true,(128013/1000000)⟩, ⟨areaIndex (3,6,7),true,(215063/1000000)⟩, ⟨areaIndex (1,2,8),false,(228711/500000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 67,[19, 626, 66],⟨areaIndex (0,5,8),true,(547989/1000000)⟩⟩, .regular ⟨.polynomial 68,[21, 626, 14],⟨areaIndex (0,8,9),true,(214749/500000)⟩⟩,
   .regular ⟨.polynomial 72,[87, 30, 601],⟨areaIndex (1,2,8),true,(39823/100000)⟩⟩, .regular ⟨.polynomial 72,[14, 31, 602],⟨areaIndex (1,2,7),false,(224521/1000000)⟩⟩,
   .regular ⟨.polynomial 119,[34, 49, 600],⟨areaIndex (1,3,5),true,(441227/500000)⟩⟩, .regular ⟨.polynomial 97,[621, 30, 38],⟨areaIndex (1,4,7),true,(444991/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[622, 79, 22],⟨areaIndex (1,4,8),true,(593707/1000000)⟩⟩, .regular ⟨.polynomial 75,[82, 32, 16],⟨areaIndex (1,5,7),true,(457621/1000000)⟩⟩,
   .regular ⟨.polynomial 108,[83, 29, 96],⟨areaIndex (1,5,9),true,(740099/1000000)⟩⟩, .regular ⟨.polynomial 98,[37, 73, 22],⟨areaIndex (1,8,9),true,(389309/1000000)⟩⟩,
   .regular ⟨.polynomial 137,[79, 616, 49],⟨areaIndex (2,3,4),true,(44363/62500)⟩⟩, .regular ⟨.polynomial 99,[659, 34, 655, 73, 15],⟨areaIndex (0,1,3),true,(6473/25000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(6473/25000)⟩, ⟨areaIndex (2,3,4),true,(44363/62500)⟩, ⟨areaIndex (1,8,9),true,(389309/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(740099/1000000)⟩, ⟨areaIndex (1,5,7),true,(457621/1000000)⟩, ⟨areaIndex (1,4,8),true,(593707/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(444991/1000000)⟩, ⟨areaIndex (1,3,5),true,(441227/500000)⟩, ⟨areaIndex (1,2,7),false,(224521/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(39823/100000)⟩, ⟨areaIndex (0,8,9),true,(214749/500000)⟩, ⟨areaIndex (0,5,8),true,(547989/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 77,[660, 638, 656, 15, 16],⟨areaIndex (0,1,8),true,(107267/500000)⟩⟩, .regular ⟨.polynomial 121,[658, 14, 0, 50, 574],⟨areaIndex (0,1,4),true,(123219/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[16, 640, 647, 33, 575],⟨areaIndex (0,3,6),true,(142029/1000000)⟩⟩, .regular ⟨.polynomial 79,[34, 13, 642, 641, 576],⟨areaIndex (0,6,9),true,(116271/500000)⟩⟩,
   .regular ⟨.polynomial 109,[2, 608, 53, 9, 47],⟨areaIndex (1,4,5),true,(35573/250000)⟩⟩, .regular ⟨.polynomial 83,[36, 619, 644, 622, 601],⟨areaIndex (5,6,9),true,(53333/200000)⟩⟩,
   .regular ⟨.polynomial 17,[627, 611, 623, 54, 30],⟨areaIndex (2,4,5),true,(23313/125000)⟩⟩, .regular ⟨.polynomial 122,[663, 98, 100, 635, 70],⟨areaIndex (0,4,6),true,(18029/125000)⟩⟩,
   .regular ⟨.polynomial 123,[12, 619, 48, 624, 25],⟨areaIndex (1,2,7),true,(6667/40000)⟩⟩, .regular ⟨.polynomial 124,[8, 617, 654, 66, 582],⟨areaIndex (1,3,8),true,(136603/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[50, 514, 12, 621, 33],⟨areaIndex (7,8,9),true,(63121/500000)⟩⟩, .regular ⟨.polynomial 110,[1, 615, 16, 619, 517],⟨areaIndex (3,4,8),true,(96447/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(96447/1000000)⟩, ⟨areaIndex (7,8,9),true,(63121/500000)⟩, ⟨areaIndex (1,3,8),true,(136603/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(6667/40000)⟩, ⟨areaIndex (0,4,6),true,(18029/125000)⟩, ⟨areaIndex (2,4,5),true,(23313/125000)⟩,
   ⟨areaIndex (5,6,9),true,(53333/200000)⟩, ⟨areaIndex (1,4,5),true,(35573/250000)⟩, ⟨areaIndex (0,6,9),true,(116271/500000)⟩,
   ⟨areaIndex (0,3,6),true,(142029/1000000)⟩, ⟨areaIndex (0,1,4),true,(123219/1000000)⟩, ⟨areaIndex (0,1,8),true,(107267/500000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 24,[77, 43, 633, 668, 74, 9, 595],⟨areaIndex (0,2,6),true,(58219/250000)⟩⟩, .regular ⟨.polynomial 25,[77, 651, 104, 12, 641, 28, 56],⟨areaIndex (1,2,6),true,(61037/250000)⟩⟩,
   .regular ⟨.polynomial 138,[65, 13, 20, 659, 645, 27, 598],⟨areaIndex (0,7,8),true,(42121/200000)⟩⟩, .regular ⟨.polynomial 101,[8, 653, 620, 30, 632, 28, 588],⟨areaIndex (2,4,6),true,(95423/500000)⟩⟩,
   .regular ⟨.polynomial 88,[0, 653, 61, 665, 634, 12, 607],⟨areaIndex (2,6,7),true,(102247/1000000)⟩⟩, .regular ⟨.polynomial 30,[635, 7, 628, 78, 70, 648, 605],⟨areaIndex (4,7,8),true,(1623/6250)⟩⟩,
   .regular ⟨.polynomial 31,[634, 8, 629, 25, 70, 649, 606],⟨areaIndex (5,7,8),true,(302001/1000000)⟩⟩, .regular ⟨.polynomial 112,[68, 104, 623, 675, 30, 647, 62],⟨areaIndex (1,5,6),true,(37789/250000)⟩⟩,
   .regular ⟨.polynomial 36,[20, 637, 17, 82, 676, 641, 616],⟨areaIndex (1,3,6),true,(325281/1000000)⟩⟩, .regular ⟨.polynomial 37,[677, 73, 659, 83, 20, 638, 617],⟨areaIndex (1,6,8),true,(13739/62500)⟩⟩,
   .regular ⟨.polynomial 132,[678, 636, 18, 84, 675, 639, 618],⟨areaIndex (1,6,9),true,(65037/200000)⟩⟩, .regular ⟨.polynomial 126,[15, 637, 19, 16, 35, 640, 619],⟨areaIndex (4,6,9),true,(10277/31250)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (4,6,9),true,(10277/31250)⟩, ⟨areaIndex (1,6,9),true,(65037/200000)⟩, ⟨areaIndex (1,6,8),true,(13739/62500)⟩,
   ⟨areaIndex (1,3,6),true,(325281/1000000)⟩, ⟨areaIndex (1,5,6),true,(37789/250000)⟩, ⟨areaIndex (5,7,8),true,(302001/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(1623/6250)⟩, ⟨areaIndex (2,6,7),true,(102247/1000000)⟩, ⟨areaIndex (2,4,6),true,(95423/500000)⟩,
   ⟨areaIndex (0,7,8),true,(42121/200000)⟩, ⟨areaIndex (1,2,6),true,(61037/250000)⟩, ⟨areaIndex (0,2,6),true,(58219/250000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 38,[85, 641, 652, 645, 3, 17, 610],⟨areaIndex (3,4,6),true,(409537/1000000)⟩⟩, .regular ⟨.polynomial 40,[39, 636, 633, 676, 670, 641, 598],⟨areaIndex (2,3,7),true,(34083/200000)⟩⟩,
   .regular ⟨.polynomial 113,[686, 48, 13, 657, 682, 0, 89],⟨areaIndex (0,3,7),true,(211809/1000000)⟩⟩, .regular ⟨.polynomial 133,[92, 632, 28, 7, 88, 644, 614],⟨areaIndex (3,5,6),true,(201731/500000)⟩⟩,
   .regular ⟨.polynomial 105,[81, 8, 33, 645, 37, 633, 615],⟨areaIndex (5,6,8),true,(57501/200000)⟩⟩, .regular ⟨.polynomial 114,[640, 32, 69, 643, 37, 532, 52],⟨areaIndex (5,7,9),true,(56907/500000)⟩⟩,
   .regular ⟨.polynomial 115,[690, 0, 92, 667, 687, 49, 626],⟨areaIndex (1,7,9),true,(124323/1000000)⟩⟩, .regular ⟨.polynomial 134,[80, 20, 635, 668, 44, 1, 604],⟨areaIndex (4,7,9),true,(69439/500000)⟩⟩,
   .regular ⟨.polynomial 46,[19, 24, 16],⟨areaIndex (0,2,4),true,(283977/500000)⟩⟩, .regular ⟨.polynomial 106,[20, 64, 650],⟨areaIndex (0,2,5),true,(99137/200000)⟩⟩,
   .regular ⟨.polynomial 47,[685, 19, 645],⟨areaIndex (0,2,8),true,(254563/500000)⟩⟩, .regular ⟨.polynomial 127,[680, 48, 23],⟨areaIndex (0,3,4),true,(707109/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(707109/1000000)⟩, ⟨areaIndex (0,2,8),true,(254563/500000)⟩, ⟨areaIndex (0,2,5),true,(99137/200000)⟩,
   ⟨areaIndex (0,2,4),true,(283977/500000)⟩, ⟨areaIndex (4,7,9),true,(69439/500000)⟩, ⟨areaIndex (1,7,9),true,(124323/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(56907/500000)⟩, ⟨areaIndex (5,6,8),true,(57501/200000)⟩, ⟨areaIndex (3,5,6),true,(201731/500000)⟩,
   ⟨areaIndex (0,3,7),true,(211809/1000000)⟩, ⟨areaIndex (2,3,7),true,(34083/200000)⟩, ⟨areaIndex (3,4,6),true,(409537/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 116,[681, 47, 644],⟨areaIndex (0,3,5),true,(733989/1000000)⟩⟩, .regular ⟨.polynomial 135,[29, 64, 82],⟨areaIndex (0,4,7),true,(451821/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[30, 676, 66],⟨areaIndex (0,4,8),true,(259623/500000)⟩⟩, .regular ⟨.polynomial 49,[70, 677, 10],⟨areaIndex (0,5,8),true,(275157/500000)⟩⟩,
   .regular ⟨.polynomial 128,[25, 677, 29],⟨areaIndex (0,8,9),true,(429847/1000000)⟩⟩, .regular ⟨.polynomial 50,[32, 672, 15],⟨areaIndex (1,2,3),true,(43009/100000)⟩⟩,
   .regular ⟨.polynomial 51,[28, 670, 26],⟨areaIndex (1,2,4),true,(263997/500000)⟩⟩, .regular ⟨.polynomial 51,[630, 671, 27],⟨areaIndex (1,2,6),false,(270531/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[30, 24, 661],⟨areaIndex (1,2,5),true,(30519/62500)⟩⟩, .regular ⟨.polynomial 136,[35, 102, 653],⟨areaIndex (1,3,5),true,(883427/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[674, 24, 74],⟨areaIndex (1,4,8),true,(297419/500000)⟩⟩, .regular ⟨.polynomial 93,[27, 84, 68],⟨areaIndex (1,5,7),true,(229413/500000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(229413/500000)⟩, ⟨areaIndex (1,4,8),true,(297419/500000)⟩, ⟨areaIndex (1,3,5),true,(883427/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(30519/62500)⟩, ⟨areaIndex (1,2,6),false,(270531/1000000)⟩, ⟨areaIndex (1,2,4),true,(263997/500000)⟩,
   ⟨areaIndex (1,2,3),true,(43009/100000)⟩, ⟨areaIndex (0,8,9),true,(429847/1000000)⟩, ⟨areaIndex (0,5,8),true,(275157/500000)⟩,
   ⟨areaIndex (0,4,8),true,(259623/500000)⟩, ⟨areaIndex (0,4,7),true,(451821/1000000)⟩, ⟨areaIndex (0,3,5),true,(733989/1000000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 118,[28, 26, 19],⟨areaIndex (1,5,8),true,(131697/200000)⟩⟩, .regular ⟨.polynomial 94,[29, 26, 43],⟨areaIndex (1,5,9),true,(371503/500000)⟩⟩,
   .regular ⟨.polynomial 129,[70, 28, 90],⟨areaIndex (6,7,8),true,(156657/1000000)⟩⟩, .regular ⟨.polynomial 95,[91, 20, 40],⟨areaIndex (1,8,9),true,(195233/500000)⟩⟩,
   .regular ⟨.polynomial 55,[670, 663, 34],⟨areaIndex (2,4,8),true,(5571/12500)⟩⟩, .regular ⟨.polynomial 56,[669, 664, 34],⟨areaIndex (2,5,8),true,(134933/250000)⟩⟩,
   .regular ⟨.polynomial 58,[42, 661, 36],⟨areaIndex (3,4,7),true,(449127/1000000)⟩⟩, .regular ⟨.polynomial 59,[663, 662, 36],⟨areaIndex (3,5,7),true,(488001/1000000)⟩⟩,
   .support 60 ⟨areaIndex (0,3,5), areaIndex (0,3,4), areaIndex (0,4,5), (897/1000)⟩ [19, 650] ⟨areaIndex (0,4,5),true,(11573/100000)⟩, .support 61 ⟨areaIndex (0,3,4), areaIndex (0,3,5), areaIndex (3,4,5), (897/1000)⟩ [21, 650] ⟨areaIndex (3,4,5),true,(47227/500000)⟩,
   .support 139 ⟨areaIndex (1,2,8), areaIndex (2,6,8), areaIndex (1,2,6), (1023/1000)⟩ [14, 87] ⟨areaIndex (1,2,8),false,(7129/15625)⟩, .regular ⟨.polynomial 62,[1],⟨areaIndex (2,3,5),false,(452773/500000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(452773/500000)⟩, ⟨areaIndex (1,2,8),false,(7129/15625)⟩, ⟨areaIndex (3,4,5),true,(47227/500000)⟩,
   ⟨areaIndex (0,4,5),true,(11573/100000)⟩, ⟨areaIndex (3,5,7),true,(488001/1000000)⟩, ⟨areaIndex (3,4,7),true,(449127/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(134933/250000)⟩, ⟨areaIndex (2,4,8),true,(5571/12500)⟩, ⟨areaIndex (1,8,9),true,(195233/500000)⟩,
   ⟨areaIndex (6,7,8),true,(156657/1000000)⟩, ⟨areaIndex (1,5,9),true,(371503/500000)⟩, ⟨areaIndex (1,5,8),true,(131697/200000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 96,[53],⟨areaIndex (2,3,4),false,(101687/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[657, 678, 92, 48, 23, 679, 87],⟨areaIndex (4,6,7),true,(173521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[658, 679, 93, 49, 23, 9, 666],⟨areaIndex (4,6,8),true,(141511/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[656, 671, 23, 708, 657, 6],⟨areaIndex (0,4,8),false,(140223/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[657, 672, 24, 709, 64, 18],⟨areaIndex (1,3,8),true,(136697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,6, false⟩,[658, 673, 25, 710, 721, 95, 45],⟨areaIndex (1,6,8),false,(15259/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[659, 674, 26, 711, 84, 697, 18],⟨areaIndex (1,7,8),true,(70147/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[660, 675, 27, 712, 34, 6, 60],⟨areaIndex (2,4,8),false,(132131/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[661, 676, 28, 713, 34, 8],⟨areaIndex (2,5,8),false,(62951/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,1,7, false⟩,[5, 6, 707, 61, 87, 75, 2],⟨areaIndex (1,6,7),true,(180493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,2, false⟩,[661, 38, 707, 32, 37, 719],⟨areaIndex (0,2,7),true,(51489/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,3,5, true⟩,[662, 39, 708, 33, 664, 13, 647],⟨areaIndex (3,5,7),false,(112369/200000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(112369/200000)⟩, ⟨areaIndex (0,2,7),true,(51489/250000)⟩, ⟨areaIndex (1,6,7),true,(180493/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(62951/100000)⟩, ⟨areaIndex (2,4,8),false,(132131/250000)⟩, ⟨areaIndex (1,7,8),true,(70147/500000)⟩,
   ⟨areaIndex (1,6,8),false,(15259/62500)⟩, ⟨areaIndex (1,3,8),true,(136697/1000000)⟩, ⟨areaIndex (0,4,8),false,(140223/250000)⟩,
   ⟨areaIndex (4,6,8),true,(141511/500000)⟩, ⟨areaIndex (4,6,7),true,(173521/1000000)⟩, ⟨areaIndex (2,3,4),false,(101687/125000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.barycentric ⟨(0,8,5), 6,0,3, false⟩,[645, 43, 710, 103, 35, 717],⟨areaIndex (0,3,6),true,(71089/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,0,9, false⟩,[646, 44, 711, 104, 712, 32],⟨areaIndex (0,6,9),true,(232643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,9, false⟩,[647, 45, 712, 105, 727, 24, 22],⟨areaIndex (1,6,9),true,(162967/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[663, 49, 706, 66, 74, 40, 720],⟨areaIndex (0,7,8),true,(42231/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,0,5, true⟩,[663, 60, 704, 62, 733, 42, 19],⟨areaIndex (0,5,6),true,(170563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,1,3, true⟩,[664, 61, 705, 63, 35, 661],⟨areaIndex (1,3,6),false,(178747/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,2,8, true⟩,[665, 62, 706, 64, 19, 10],⟨areaIndex (2,6,8),false,(414983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,8, true⟩,[665, 696, 59, 65, 32, 26, 683],⟨areaIndex (4,6,8),true,(141929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,0,6, true⟩,[21, 691, 13, 71, 736, 67, 718],⟨areaIndex (0,6,7),true,(13601/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,1,2, true⟩,[22, 692, 14, 72, 22],⟨areaIndex (1,2,7),false,(111481/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[23, 693, 15, 73, 77, 75, 686],⟨areaIndex (4,5,7),true,(65899/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,8,9, true⟩,[24, 694, 16, 74, 31, 587],⟨areaIndex (7,8,9),true,(126933/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(126933/1000000)⟩, ⟨areaIndex (4,5,7),true,(65899/500000)⟩, ⟨areaIndex (1,2,7),false,(111481/500000)⟩,
   ⟨areaIndex (0,6,7),true,(13601/100000)⟩, ⟨areaIndex (4,6,8),true,(141929/500000)⟩, ⟨areaIndex (2,6,8),false,(414983/1000000)⟩,
   ⟨areaIndex (1,3,6),false,(178747/500000)⟩, ⟨areaIndex (0,5,6),true,(170563/1000000)⟩, ⟨areaIndex (0,7,8),true,(42231/200000)⟩,
   ⟨areaIndex (1,6,9),true,(162967/500000)⟩, ⟨areaIndex (0,6,9),true,(232643/1000000)⟩, ⟨areaIndex (0,3,6),true,(71089/500000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 6,3,5, true⟩,[668, 59, 712, 63, 667, 26],⟨areaIndex (3,5,6),false,(45873/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 6,3,7, true⟩,[591, 56, 63, 65, 716, 29, 692],⟨areaIndex (3,6,7),true,(216303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[25, 31, 704, 60, 703, 58, 691],⟨areaIndex (5,6,7),true,(32123/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,6, false⟩,[19, 69, 698, 705, 43, 715, 21],⟨areaIndex (1,6,7),false,(201921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[19, 69, 699, 704, 684, 661],⟨areaIndex (0,5,7),false,(235753/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[20, 70, 700, 705, 703, 593],⟨areaIndex (2,7,9),true,(50381/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,6), 7,0,1, false⟩,[11, 39, 701, 73, 750, 746, 89],⟨areaIndex (0,1,7),true,(1921/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,7, true⟩,[19, 72, 698, 699, 19],⟨areaIndex (5,7,8),false,(75169/200000)⟩⟩,
   .regular ⟨.polynomial 140,[21, 65, 66],⟨areaIndex (0,2,3),true,(29409/50000)⟩⟩, .regular ⟨.polynomial 63,[689, 16, 710],⟨areaIndex (0,2,6),false,(260213/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[23, 18, 705],⟨areaIndex (0,2,8),true,(510111/1000000)⟩⟩, .regular ⟨.polynomial 2,[740, 55, 703],⟨areaIndex (0,3,5),true,(368157/500000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(368157/500000)⟩, ⟨areaIndex (0,2,8),true,(510111/1000000)⟩, ⟨areaIndex (0,2,6),false,(260213/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(29409/50000)⟩, ⟨areaIndex (5,7,8),false,(75169/200000)⟩, ⟨areaIndex (0,1,7),true,(1921/15625)⟩,
   ⟨areaIndex (2,7,9),true,(50381/500000)⟩, ⟨areaIndex (0,5,7),false,(235753/500000)⟩, ⟨areaIndex (1,6,7),false,(201921/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(32123/250000)⟩, ⟨areaIndex (3,6,7),true,(216303/1000000)⟩, ⟨areaIndex (3,5,6),false,(45873/100000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.polynomial 141,[88, 15, 34],⟨areaIndex (0,4,7),true,(453763/1000000)⟩⟩, .regular ⟨.polynomial 65,[89, 735, 17],⟨areaIndex (0,4,8),true,(52109/100000)⟩⟩,
   .regular ⟨.polynomial 130,[90, 24, 74],⟨areaIndex (0,4,9),true,(705739/1000000)⟩⟩, .regular ⟨.polynomial 67,[22, 737, 70],⟨areaIndex (0,5,8),true,(137767/250000)⟩⟩,
   .regular ⟨.polynomial 72,[91, 33, 711],⟨areaIndex (1,2,8),true,(399969/1000000)⟩⟩, .regular ⟨.polynomial 107,[36, 54, 89],⟨areaIndex (1,3,4),true,(413991/500000)⟩⟩,
   .regular ⟨.polynomial 119,[37, 53, 710],⟨areaIndex (1,3,5),true,(444091/500000)⟩⟩, .regular ⟨.polynomial 97,[731, 33, 41],⟨areaIndex (1,4,7),true,(223507/500000)⟩⟩,
   .regular ⟨.polynomial 74,[732, 82, 24],⟨areaIndex (1,4,8),true,(298341/500000)⟩⟩, .regular ⟨.polynomial 75,[85, 35, 18],⟨areaIndex (1,5,7),true,(460141/1000000)⟩⟩,
   .regular ⟨.polynomial 108,[86, 31, 100],⟨areaIndex (1,5,9),true,(148751/200000)⟩⟩, .regular ⟨.polynomial 98,[40, 76, 23],⟨areaIndex (1,8,9),true,(7831/20000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(7831/20000)⟩, ⟨areaIndex (1,5,9),true,(148751/200000)⟩, ⟨areaIndex (1,5,7),true,(460141/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(298341/500000)⟩, ⟨areaIndex (1,4,7),true,(223507/500000)⟩, ⟨areaIndex (1,3,5),true,(444091/500000)⟩,
   ⟨areaIndex (1,3,4),true,(413991/500000)⟩, ⟨areaIndex (1,2,8),true,(399969/1000000)⟩, ⟨areaIndex (0,5,8),true,(137767/250000)⟩,
   ⟨areaIndex (0,4,9),true,(705739/1000000)⟩, ⟨areaIndex (0,4,8),true,(52109/100000)⟩, ⟨areaIndex (0,4,7),true,(453763/1000000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.polynomial 137,[82, 726, 53],⟨areaIndex (2,3,4),true,(356271/500000)⟩⟩, .regular ⟨.polynomial 99,[769, 36, 765, 16, 15],⟨areaIndex (0,1,3),true,(261029/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[770, 748, 766, 15, 16],⟨areaIndex (0,1,8),true,(215551/1000000)⟩⟩, .regular ⟨.polynomial 121,[768, 13, 0, 54, 684],⟨areaIndex (0,1,4),true,(12417/100000)⟩⟩,
   .regular ⟨.polynomial 142,[79, 749, 761, 15, 703],⟨areaIndex (0,2,7),true,(103281/500000)⟩⟩, .regular ⟨.polynomial 78,[17, 751, 758, 36, 686],⟨areaIndex (0,3,6),true,(142663/1000000)⟩⟩,
   .regular ⟨.polynomial 143,[37, 751, 753, 33, 25],⟨areaIndex (0,6,9),true,(29229/125000)⟩⟩, .regular ⟨.polynomial 9,[5, 723, 760, 12, 708],⟨areaIndex (1,3,8),true,(68759/500000)⟩⟩,
   .regular ⟨.polynomial 109,[4, 720, 59, 11, 52],⟨areaIndex (1,4,5),true,(71851/500000)⟩⟩, .regular ⟨.polynomial 83,[40, 731, 756, 734, 713],⟨areaIndex (5,6,9),true,(133651/500000)⟩⟩,
   .regular ⟨.polynomial 17,[739, 723, 735, 60, 33],⟨areaIndex (2,4,5),true,(18767/100000)⟩⟩, .regular ⟨.polynomial 122,[775, 103, 106, 747, 75],⟨areaIndex (0,4,6),true,(72831/500000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(72831/500000)⟩, ⟨areaIndex (2,4,5),true,(18767/100000)⟩, ⟨areaIndex (5,6,9),true,(133651/500000)⟩,
   ⟨areaIndex (1,4,5),true,(71851/500000)⟩, ⟨areaIndex (1,3,8),true,(68759/500000)⟩, ⟨areaIndex (0,6,9),true,(29229/125000)⟩,
   ⟨areaIndex (0,3,6),true,(142663/1000000)⟩, ⟨areaIndex (0,2,7),true,(103281/500000)⟩, ⟨areaIndex (0,1,4),true,(12417/100000)⟩,
   ⟨areaIndex (0,1,8),true,(215551/1000000)⟩, ⟨areaIndex (0,1,3),true,(261029/1000000)⟩, ⟨areaIndex (2,3,4),true,(356271/500000)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.polynomial 123,[14, 731, 53, 736, 28],⟨areaIndex (1,2,7),true,(167883/1000000)⟩⟩, .regular ⟨.polynomial 100,[54, 625, 13, 732, 62],⟨areaIndex (7,8,9),true,(63577/500000)⟩⟩,
   .regular ⟨.polynomial 110,[6, 726, 17, 730, 628],⟨areaIndex (3,4,8),true,(96961/1000000)⟩⟩, .regular ⟨.polynomial 24,[81, 46, 744, 779, 78, 9, 706],⟨areaIndex (0,2,6),true,(234291/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[81, 762, 108, 13, 752, 29, 60],⟨areaIndex (1,2,6),true,(245467/1000000)⟩⟩, .regular ⟨.polynomial 138,[70, 14, 21, 770, 756, 27, 709],⟨areaIndex (0,7,8),true,(212217/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[7, 764, 731, 31, 743, 28, 699],⟨areaIndex (2,4,6),true,(191743/1000000)⟩⟩, .regular ⟨.polynomial 88,[0, 764, 65, 776, 745, 12, 718],⟨areaIndex (2,6,7),true,(25717/250000)⟩⟩,
   .regular ⟨.polynomial 30,[746, 12, 739, 26, 75, 759, 716],⟨areaIndex (4,7,8),true,(261007/1000000)⟩⟩, .regular ⟨.polynomial 31,[745, 13, 740, 26, 75, 760, 717],⟨areaIndex (5,7,8),true,(60737/200000)⟩⟩,
   .regular ⟨.polynomial 112,[73, 108, 734, 786, 30, 758, 66],⟨areaIndex (1,5,6),true,(152147/1000000)⟩⟩, .regular ⟨.polynomial 36,[21, 748, 17, 86, 787, 752, 727],⟨areaIndex (1,3,6),true,(326943/1000000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (1,3,6),true,(326943/1000000)⟩, ⟨areaIndex (1,5,6),true,(152147/1000000)⟩, ⟨areaIndex (5,7,8),true,(60737/200000)⟩,
   ⟨areaIndex (4,7,8),true,(261007/1000000)⟩, ⟨areaIndex (2,6,7),true,(25717/250000)⟩, ⟨areaIndex (2,4,6),true,(191743/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(212217/1000000)⟩, ⟨areaIndex (1,2,6),true,(245467/1000000)⟩, ⟨areaIndex (0,2,6),true,(234291/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(96961/1000000)⟩, ⟨areaIndex (7,8,9),true,(63577/500000)⟩, ⟨areaIndex (1,2,7),true,(167883/1000000)⟩] ++ state57

theorem steps58_checked : replay facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.polynomial 37,[788, 78, 770, 87, 21, 749, 728],⟨areaIndex (1,6,8),true,(220807/1000000)⟩⟩, .regular ⟨.polynomial 132,[789, 747, 18, 88, 786, 750, 729],⟨areaIndex (1,6,9),true,(40941/125000)⟩⟩,
   .regular ⟨.polynomial 126,[14, 748, 19, 15, 35, 751, 730],⟨areaIndex (4,6,9),true,(166067/500000)⟩⟩, .regular ⟨.polynomial 38,[33, 752, 763, 756, 3, 16, 721],⟨areaIndex (3,4,6),true,(25731/62500)⟩⟩,
   .regular ⟨.polynomial 40,[40, 747, 744, 23, 781, 752, 709],⟨areaIndex (2,3,7),true,(85547/500000)⟩⟩, .regular ⟨.polynomial 144,[80, 748, 741, 24, 37, 755, 73],⟨areaIndex (2,5,7),true,(144809/1000000)⟩⟩,
   .regular ⟨.polynomial 113,[798, 52, 14, 769, 794, 1, 94],⟨areaIndex (0,3,7),true,(53429/250000)⟩⟩, .regular ⟨.polynomial 133,[97, 744, 30, 8, 37, 756, 726],⟨areaIndex (3,5,6),true,(406603/1000000)⟩⟩,
   .regular ⟨.polynomial 145,[758, 9, 36, 757, 19, 745, 727],⟨areaIndex (5,6,7),true,(32169/250000)⟩⟩, .regular ⟨.polynomial 105,[88, 10, 36, 758, 40, 746, 728],⟨areaIndex (5,6,8),true,(289509/1000000)⟩⟩,
   .regular ⟨.polynomial 114,[753, 35, 75, 756, 60, 645, 83],⟨areaIndex (5,7,9),true,(116429/1000000)⟩⟩, .regular ⟨.polynomial 115,[803, 0, 98, 780, 800, 53, 739],⟨areaIndex (1,7,9),true,(25053/200000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(25053/200000)⟩, ⟨areaIndex (5,7,9),true,(116429/1000000)⟩, ⟨areaIndex (5,6,8),true,(289509/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(32169/250000)⟩, ⟨areaIndex (3,5,6),true,(406603/1000000)⟩, ⟨areaIndex (0,3,7),true,(53429/250000)⟩,
   ⟨areaIndex (2,5,7),true,(144809/1000000)⟩, ⟨areaIndex (2,3,7),true,(85547/500000)⟩, ⟨areaIndex (3,4,6),true,(25731/62500)⟩,
   ⟨areaIndex (4,6,9),true,(166067/500000)⟩, ⟨areaIndex (1,6,9),true,(40941/125000)⟩, ⟨areaIndex (1,6,8),true,(220807/1000000)⟩] ++ state58

theorem steps59_checked : replay facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.polynomial 134,[87, 22, 748, 781, 46, 1, 717],⟨areaIndex (4,7,9),true,(142147/1000000)⟩⟩, .regular ⟨.polynomial 46,[21, 25, 18],⟨areaIndex (0,2,4),true,(35731/62500)⟩⟩,
   .regular ⟨.polynomial 106,[22, 69, 763],⟨areaIndex (0,2,5),true,(248927/500000)⟩⟩, .regular ⟨.polynomial 127,[792, 49, 24],⟨areaIndex (0,3,4),true,(711051/1000000)⟩⟩,
   .regular ⟨.polynomial 116,[793, 48, 756],⟨areaIndex (0,3,5),true,(184267/250000)⟩⟩, .regular ⟨.polynomial 135,[29, 68, 87],⟨areaIndex (0,4,7),true,(455193/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[30, 788, 70],⟨areaIndex (0,4,8),true,(13063/25000)⟩⟩, .regular ⟨.polynomial 49,[74, 789, 9],⟨areaIndex (0,5,8),true,(34567/62500)⟩⟩,
   .regular ⟨.polynomial 128,[26, 789, 30],⟨areaIndex (0,8,9),true,(432371/1000000)⟩⟩, .regular ⟨.polynomial 50,[32, 784, 16],⟨areaIndex (1,2,3),true,(431977/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[29, 782, 27],⟨areaIndex (1,2,4),true,(53021/100000)⟩⟩, .regular ⟨.polynomial 51,[742, 783, 28],⟨areaIndex (1,2,6),false,(134817/500000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (1,2,6),false,(134817/500000)⟩, ⟨areaIndex (1,2,4),true,(53021/100000)⟩, ⟨areaIndex (1,2,3),true,(431977/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(432371/1000000)⟩, ⟨areaIndex (0,5,8),true,(34567/62500)⟩, ⟨areaIndex (0,4,8),true,(13063/25000)⟩,
   ⟨areaIndex (0,4,7),true,(455193/1000000)⟩, ⟨areaIndex (0,3,5),true,(184267/250000)⟩, ⟨areaIndex (0,3,4),true,(711051/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(248927/500000)⟩, ⟨areaIndex (0,2,4),true,(35731/62500)⟩, ⟨areaIndex (4,7,9),true,(142147/1000000)⟩] ++ state59

theorem steps60_checked : replay facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.regular ⟨.polynomial 52,[35, 89, 767],⟨areaIndex (1,2,8),true,(401177/1000000)⟩⟩, .regular ⟨.polynomial 136,[41, 108, 765],⟨areaIndex (1,3,5),true,(889003/1000000)⟩⟩,
   .regular ⟨.polynomial 146,[26, 789, 70],⟨areaIndex (3,6,7),true,(109011/500000)⟩⟩, .regular ⟨.polynomial 54,[787, 26, 79],⟨areaIndex (1,4,8),true,(119533/200000)⟩⟩,
   .regular ⟨.polynomial 93,[29, 90, 19],⟨areaIndex (1,5,7),true,(115329/250000)⟩⟩, .regular ⟨.polynomial 118,[30, 28, 19],⟨areaIndex (1,5,8),true,(662463/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[31, 28, 44],⟨areaIndex (1,5,9),true,(746977/1000000)⟩⟩, .regular ⟨.polynomial 129,[75, 30, 96],⟨areaIndex (6,7,8),true,(7959/50000)⟩⟩,
   .regular ⟨.polynomial 95,[97, 20, 42],⟨areaIndex (1,8,9),true,(392713/1000000)⟩⟩, .regular ⟨.polynomial 55,[783, 776, 36],⟨areaIndex (2,4,8),true,(447007/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[28, 777, 36],⟨areaIndex (2,5,8),true,(270747/500000)⟩⟩, .regular ⟨.polynomial 58,[44, 774, 38],⟨areaIndex (3,4,7),true,(56371/125000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(56371/125000)⟩, ⟨areaIndex (2,5,8),true,(270747/500000)⟩, ⟨areaIndex (2,4,8),true,(447007/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(392713/1000000)⟩, ⟨areaIndex (6,7,8),true,(7959/50000)⟩, ⟨areaIndex (1,5,9),true,(746977/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(662463/1000000)⟩, ⟨areaIndex (1,5,7),true,(115329/250000)⟩, ⟨areaIndex (1,4,8),true,(119533/200000)⟩,
   ⟨areaIndex (3,6,7),true,(109011/500000)⟩, ⟨areaIndex (1,3,5),true,(889003/1000000)⟩, ⟨areaIndex (1,2,8),true,(401177/1000000)⟩] ++ state60

theorem steps61_checked : replay facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step :=
  [.support 60 ⟨areaIndex (0,3,5), areaIndex (0,3,4), areaIndex (0,4,5), (897/1000)⟩ [19, 762] ⟨areaIndex (0,4,5),true,(23243/200000)⟩, .support 61 ⟨areaIndex (0,3,4), areaIndex (0,3,5), areaIndex (3,4,5), (897/1000)⟩ [21, 762] ⟨areaIndex (3,4,5),true,(94981/1000000)⟩,
   .support 139 ⟨areaIndex (1,2,8), areaIndex (2,6,8), areaIndex (1,2,6), (1023/1000)⟩ [14, 91] ⟨areaIndex (1,2,8),false,(90733/200000)⟩, .regular ⟨.polynomial 62,[1],⟨areaIndex (2,3,5),false,(905019/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[53],⟨areaIndex (2,3,4),false,(81233/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[769, 790, 96, 49, 23, 791, 90],⟨areaIndex (4,6,7),true,(21833/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[770, 791, 97, 50, 23, 8, 778],⟨areaIndex (4,6,8),true,(284543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[768, 783, 23, 820, 769, 6],⟨areaIndex (0,4,8),false,(280417/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[769, 784, 24, 821, 66, 18],⟨areaIndex (1,3,8),true,(8601/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,6, false⟩,[770, 785, 25, 822, 833, 99, 46],⟨areaIndex (1,6,8),false,(242601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[771, 786, 26, 823, 87, 809, 17],⟨areaIndex (1,7,8),true,(140657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[772, 787, 27, 824, 33, 6, 60],⟨areaIndex (2,4,8),false,(10541/20000)⟩⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(10541/20000)⟩, ⟨areaIndex (1,7,8),true,(140657/1000000)⟩, ⟨areaIndex (1,6,8),false,(242601/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(8601/62500)⟩, ⟨areaIndex (0,4,8),false,(280417/500000)⟩, ⟨areaIndex (4,6,8),true,(284543/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(21833/125000)⟩, ⟨areaIndex (2,3,4),false,(81233/100000)⟩, ⟨areaIndex (2,3,5),false,(905019/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(90733/200000)⟩, ⟨areaIndex (3,4,5),true,(94981/1000000)⟩, ⟨areaIndex (0,4,5),true,(23243/200000)⟩] ++ state61

theorem steps62_checked : replay facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[773, 788, 28, 825, 33, 8],⟨areaIndex (2,5,8),false,(628849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,1,2, false⟩,[5, 6, 819, 61, 841, 26, 24],⟨areaIndex (1,2,6),true,(245541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,2, false⟩,[773, 37, 819, 32, 36, 831],⟨areaIndex (0,2,7),true,(51859/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,3,5, true⟩,[774, 38, 820, 33, 776, 13, 759],⟨areaIndex (3,5,7),false,(560923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,0,3, false⟩,[757, 42, 822, 107, 35, 829],⟨areaIndex (0,3,6),true,(142781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,0,9, false⟩,[758, 43, 823, 108, 824, 32],⟨areaIndex (0,6,9),true,(233919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[759, 44, 824, 109, 95, 25, 7],⟨areaIndex (1,6,7),true,(45321/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,0,5, true⟩,[774, 60, 815, 5, 844, 40, 18],⟨areaIndex (0,5,6),true,(85599/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,2,8, true⟩,[775, 61, 816, 6, 17, 8],⟨areaIndex (2,6,8),false,(413253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,8, true⟩,[775, 806, 58, 7, 29, 23, 793],⟨areaIndex (4,6,8),true,(285413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,0,6, true⟩,[19, 801, 11, 69, 846, 66, 828],⟨areaIndex (0,6,7),true,(68403/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[20, 802, 12, 70, 74, 72, 795],⟨areaIndex (4,5,7),true,(26549/200000)⟩⟩]

def state63 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(26549/200000)⟩, ⟨areaIndex (0,6,7),true,(68403/500000)⟩, ⟨areaIndex (4,6,8),true,(285413/1000000)⟩,
   ⟨areaIndex (2,6,8),false,(413253/1000000)⟩, ⟨areaIndex (0,5,6),true,(85599/500000)⟩, ⟨areaIndex (1,6,7),true,(45321/250000)⟩,
   ⟨areaIndex (0,6,9),true,(233919/1000000)⟩, ⟨areaIndex (0,3,6),true,(142781/1000000)⟩, ⟨areaIndex (3,5,7),false,(560923/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(51859/250000)⟩, ⟨areaIndex (1,2,6),true,(245541/1000000)⟩, ⟨areaIndex (2,5,8),false,(628849/1000000)⟩] ++ state62

theorem steps63_checked : replay facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,4,8, true⟩,[21, 803, 13, 71, 32, 26],⟨areaIndex (4,7,8),true,(32639/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,5,8, true⟩,[22, 804, 14, 72, 31, 26],⟨areaIndex (5,7,8),true,(303691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,5,9, true⟩,[23, 805, 15, 73, 31, 808, 697],⟨areaIndex (5,7,9),true,(120389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,8,9, true⟩,[24, 806, 16, 74, 30, 699],⟨areaIndex (7,8,9),true,(64121/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,3,5, true⟩,[780, 60, 824, 64, 779, 26],⟨areaIndex (3,5,6),false,(456581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[24, 29, 815, 60, 814, 57, 802],⟨areaIndex (5,6,7),true,(64451/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,6, false⟩,[18, 5, 809, 816, 42, 826, 20],⟨areaIndex (1,6,7),false,(50219/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[18, 5, 810, 61, 795, 772],⟨areaIndex (0,5,7),false,(471199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,6), 7,0,1, false⟩,[11, 36, 811, 72, 860, 856, 89],⟨areaIndex (0,1,7),true,(24701/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,7, true⟩,[17, 7, 808, 809, 17],⟨areaIndex (5,7,8),false,(374923/1000000)⟩⟩,
   .regular ⟨.polynomial 140,[19, 63, 65],⟨areaIndex (0,2,3),true,(296123/500000)⟩⟩, .regular ⟨.polynomial 63,[799, 15, 820],⟨areaIndex (0,2,6),false,(129789/500000)⟩⟩]

def state64 : List Endpoint :=
  [⟨areaIndex (0,2,6),false,(129789/500000)⟩, ⟨areaIndex (0,2,3),true,(296123/500000)⟩, ⟨areaIndex (5,7,8),false,(374923/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(24701/200000)⟩, ⟨areaIndex (0,5,7),false,(471199/1000000)⟩, ⟨areaIndex (1,6,7),false,(50219/250000)⟩,
   ⟨areaIndex (5,6,7),true,(64451/500000)⟩, ⟨areaIndex (3,5,6),false,(456581/1000000)⟩, ⟨areaIndex (7,8,9),true,(64121/500000)⟩,
   ⟨areaIndex (5,7,9),true,(120389/1000000)⟩, ⟨areaIndex (5,7,8),true,(303691/1000000)⟩, ⟨areaIndex (4,7,8),true,(32639/125000)⟩] ++ state63

theorem steps64_checked : replay facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step :=
  [.regular ⟨.polynomial 64,[21, 78, 815],⟨areaIndex (0,2,8),true,(512653/1000000)⟩⟩, .regular ⟨.polynomial 2,[850, 53, 813],⟨areaIndex (0,3,5),true,(11548/15625)⟩⟩,
   .regular ⟨.polynomial 141,[86, 15, 32],⟨areaIndex (0,4,7),true,(114283/250000)⟩⟩, .regular ⟨.polynomial 65,[87, 845, 17],⟨areaIndex (0,4,8),true,(20963/40000)⟩⟩,
   .regular ⟨.polynomial 130,[88, 22, 73],⟨areaIndex (0,4,9),true,(142343/200000)⟩⟩, .regular ⟨.polynomial 67,[21, 847, 67],⟨areaIndex (0,5,8),true,(553707/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[28, 838, 83],⟨areaIndex (1,2,4),true,(132571/250000)⟩⟩, .regular ⟨.polynomial 71,[29, 80, 828],⟨areaIndex (1,2,5),true,(7667/15625)⟩⟩,
   .regular ⟨.polynomial 72,[91, 33, 823],⟨areaIndex (1,2,8),true,(20077/50000)⟩⟩, .regular ⟨.polynomial 107,[36, 53, 90],⟨areaIndex (1,3,4),true,(416121/500000)⟩⟩,
   .regular ⟨.polynomial 119,[37, 52, 822],⟨areaIndex (1,3,5),true,(893079/1000000)⟩⟩, .regular ⟨.polynomial 97,[843, 28, 41],⟨areaIndex (1,4,7),true,(112237/250000)⟩⟩]

def state65 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(112237/250000)⟩, ⟨areaIndex (1,3,5),true,(893079/1000000)⟩, ⟨areaIndex (1,3,4),true,(416121/500000)⟩,
   ⟨areaIndex (1,2,8),true,(20077/50000)⟩, ⟨areaIndex (1,2,5),true,(7667/15625)⟩, ⟨areaIndex (1,2,4),true,(132571/250000)⟩,
   ⟨areaIndex (0,5,8),true,(553707/1000000)⟩, ⟨areaIndex (0,4,9),true,(142343/200000)⟩, ⟨areaIndex (0,4,8),true,(20963/40000)⟩,
   ⟨areaIndex (0,4,7),true,(114283/250000)⟩, ⟨areaIndex (0,3,5),true,(11548/15625)⟩, ⟨areaIndex (0,2,8),true,(512653/1000000)⟩] ++ state64

theorem steps65_checked : replay facts clauses state64 steps65 = some state65 := by decide +kernel

def steps66 : List Step :=
  [.regular ⟨.polynomial 74,[844, 83, 26],⟨areaIndex (1,4,8),true,(29961/50000)⟩⟩, .regular ⟨.polynomial 75,[86, 30, 19],⟨areaIndex (1,5,7),true,(462333/1000000)⟩⟩,
   .regular ⟨.polynomial 98,[39, 74, 22],⟨areaIndex (1,8,9),true,(98541/250000)⟩⟩, .regular ⟨.polynomial 3,[837, 830, 26],⟨areaIndex (2,4,8),true,(55889/125000)⟩⟩,
   .regular ⟨.polynomial 147,[82, 831, 26],⟨areaIndex (2,5,8),true,(1083/2000)⟩⟩, .regular ⟨.polynomial 148,[98, 828, 28],⟨areaIndex (3,4,7),true,(451073/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[882, 37, 878, 19, 18],⟨areaIndex (0,1,3),true,(13167/50000)⟩⟩, .regular ⟨.polynomial 77,[883, 861, 879, 18, 19],⟨areaIndex (0,1,8),true,(216989/1000000)⟩⟩,
   .regular ⟨.polynomial 121,[881, 16, 0, 55, 797],⟨areaIndex (0,1,4),true,(125099/1000000)⟩⟩, .regular ⟨.polynomial 142,[79, 862, 874, 18, 816],⟨areaIndex (0,2,7),true,(208041/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[20, 864, 871, 38, 799],⟨areaIndex (0,3,6),true,(35799/250000)⟩⟩, .regular ⟨.polynomial 143,[39, 864, 866, 36, 27],⟨areaIndex (0,6,9),true,(117641/500000)⟩⟩]

def state66 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(117641/500000)⟩, ⟨areaIndex (0,3,6),true,(35799/250000)⟩, ⟨areaIndex (0,2,7),true,(208041/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(125099/1000000)⟩, ⟨areaIndex (0,1,8),true,(216989/1000000)⟩, ⟨areaIndex (0,1,3),true,(13167/50000)⟩,
   ⟨areaIndex (3,4,7),true,(451073/1000000)⟩, ⟨areaIndex (2,5,8),true,(1083/2000)⟩, ⟨areaIndex (2,4,8),true,(55889/125000)⟩,
   ⟨areaIndex (1,8,9),true,(98541/250000)⟩, ⟨areaIndex (1,5,7),true,(462333/1000000)⟩, ⟨areaIndex (1,4,8),true,(29961/50000)⟩] ++ state65

theorem steps66_checked : replay facts clauses state65 steps66 = some state66 := by decide +kernel

def steps67 : List Step :=
  [.regular ⟨.polynomial 9,[5, 836, 873, 13, 821],⟨areaIndex (1,3,8),true,(138381/1000000)⟩⟩, .regular ⟨.polynomial 109,[4, 833, 60, 12, 53],⟨areaIndex (1,4,5),true,(144913/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[851, 835, 847, 60, 33],⟨areaIndex (2,4,5),true,(188661/1000000)⟩⟩, .regular ⟨.polynomial 122,[887, 104, 107, 859, 75],⟨areaIndex (0,4,6),true,(2296/15625)⟩⟩,
   .regular ⟨.polynomial 123,[14, 843, 53, 94, 30],⟨areaIndex (1,2,7),true,(169009/1000000)⟩⟩, .regular ⟨.polynomial 100,[54, 737, 14, 844, 62],⟨areaIndex (7,8,9),true,(128539/1000000)⟩⟩,
   .regular ⟨.polynomial 110,[5, 838, 17, 842, 740],⟨areaIndex (3,4,8),true,(9741/100000)⟩⟩, .regular ⟨.polynomial 24,[81, 47, 856, 891, 23, 8, 818],⟨areaIndex (0,2,6),true,(47113/200000)⟩⟩,
   .regular ⟨.polynomial 25,[25, 874, 109, 12, 864, 31, 60],⟨areaIndex (1,2,6),true,(24713/100000)⟩⟩, .regular ⟨.polynomial 138,[15, 13, 21, 882, 868, 29, 821],⟨areaIndex (0,7,8),true,(4279/20000)⟩⟩,
   .regular ⟨.polynomial 101,[7, 876, 843, 33, 855, 30, 811],⟨areaIndex (2,4,6),true,(3012/15625)⟩⟩, .regular ⟨.polynomial 88,[0, 876, 65, 888, 857, 11, 830],⟨areaIndex (2,6,7),true,(25877/250000)⟩⟩]

def state67 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(25877/250000)⟩, ⟨areaIndex (2,4,6),true,(3012/15625)⟩, ⟨areaIndex (0,7,8),true,(4279/20000)⟩,
   ⟨areaIndex (1,2,6),true,(24713/100000)⟩, ⟨areaIndex (0,2,6),true,(47113/200000)⟩, ⟨areaIndex (3,4,8),true,(9741/100000)⟩,
   ⟨areaIndex (7,8,9),true,(128539/1000000)⟩, ⟨areaIndex (1,2,7),true,(169009/1000000)⟩, ⟨areaIndex (0,4,6),true,(2296/15625)⟩,
   ⟨areaIndex (2,4,5),true,(188661/1000000)⟩, ⟨areaIndex (1,4,5),true,(144913/1000000)⟩, ⟨areaIndex (1,3,8),true,(138381/1000000)⟩] ++ state66

theorem steps67_checked : replay facts clauses state66 steps67 = some state67 := by decide +kernel

def steps68 : List Step :=
  [.regular ⟨.polynomial 30,[858, 11, 851, 26, 20, 871, 828],⟨areaIndex (4,7,8),true,(262219/1000000)⟩⟩, .regular ⟨.polynomial 31,[103, 12, 852, 26, 20, 872, 829],⟨areaIndex (5,7,8),true,(76297/250000)⟩⟩,
   .regular ⟨.polynomial 112,[73, 109, 846, 898, 32, 870, 66],⟨areaIndex (1,5,6),true,(30599/200000)⟩⟩, .regular ⟨.polynomial 36,[20, 860, 16, 31, 899, 864, 839],⟨areaIndex (1,3,6),true,(164251/500000)⟩⟩,
   .regular ⟨.polynomial 37,[900, 23, 882, 32, 20, 861, 840],⟨areaIndex (1,6,8),true,(1109/5000)⟩⟩, .regular ⟨.polynomial 126,[13, 859, 17, 14, 36, 862, 841],⟨areaIndex (4,6,9),true,(335243/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[32, 863, 874, 867, 2, 15, 832],⟨areaIndex (3,4,6),true,(6463/15625)⟩⟩, .regular ⟨.polynomial 40,[41, 858, 855, 21, 892, 109, 820],⟨areaIndex (2,3,7),true,(42943/250000)⟩⟩,
   .regular ⟨.polynomial 144,[79, 859, 852, 22, 38, 866, 72],⟨areaIndex (2,5,7),true,(145587/1000000)⟩⟩, .regular ⟨.polynomial 113,[909, 90, 13, 880, 905, 1, 93],⟨areaIndex (0,3,7),true,(215693/1000000)⟩⟩,
   .regular ⟨.polynomial 145,[868, 7, 34, 867, 17, 855, 837],⟨areaIndex (5,6,7),true,(129331/1000000)⟩⟩, .regular ⟨.polynomial 105,[31, 8, 34, 868, 38, 856, 838],⟨areaIndex (5,6,8),true,(11651/40000)⟩⟩]

def state68 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(11651/40000)⟩, ⟨areaIndex (5,6,7),true,(129331/1000000)⟩, ⟨areaIndex (0,3,7),true,(215693/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(145587/1000000)⟩, ⟨areaIndex (2,3,7),true,(42943/250000)⟩, ⟨areaIndex (3,4,6),true,(6463/15625)⟩,
   ⟨areaIndex (4,6,9),true,(335243/1000000)⟩, ⟨areaIndex (1,6,8),true,(1109/5000)⟩, ⟨areaIndex (1,3,6),true,(164251/500000)⟩,
   ⟨areaIndex (1,5,6),true,(30599/200000)⟩, ⟨areaIndex (5,7,8),true,(76297/250000)⟩, ⟨areaIndex (4,7,8),true,(262219/1000000)⟩] ++ state67

theorem steps68_checked : replay facts clauses state67 steps68 = some state68 := by decide +kernel

def steps69 : List Step :=
  [.regular ⟨.polynomial 134,[83, 18, 856, 889, 44, 57, 825],⟨areaIndex (4,7,9),true,(73311/500000)⟩⟩, .regular ⟨.polynomial 46,[17, 21, 14],⟨areaIndex (0,2,4),true,(575277/1000000)⟩⟩,
   .regular ⟨.polynomial 106,[18, 66, 871],⟨areaIndex (0,2,5),true,(499763/1000000)⟩⟩, .regular ⟨.polynomial 149,[51, 893, 66],⟨areaIndex (0,2,8),false,(579831/1000000)⟩⟩,
   .regular ⟨.polynomial 127,[901, 48, 21],⟨areaIndex (0,3,4),true,(142897/200000)⟩⟩, .regular ⟨.polynomial 116,[902, 47, 865],⟨areaIndex (0,3,5),true,(739707/1000000)⟩⟩,
   .regular ⟨.polynomial 135,[26, 67, 84],⟨areaIndex (0,4,7),true,(229207/500000)⟩⟩, .regular ⟨.polynomial 49,[71, 897, 7],⟨areaIndex (0,5,8),true,(555473/1000000)⟩⟩,
   .regular ⟨.polynomial 128,[22, 897, 26],⟨areaIndex (0,8,9),true,(435489/1000000)⟩⟩, .regular ⟨.polynomial 50,[28, 892, 13],⟨areaIndex (1,2,3),true,(433781/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[25, 890, 23],⟨areaIndex (1,2,4),true,(266449/500000)⟩⟩, .regular ⟨.polynomial 51,[850, 891, 24],⟨areaIndex (1,2,6),false,(268609/1000000)⟩⟩]

def state69 : List Endpoint :=
  [⟨areaIndex (1,2,6),false,(268609/1000000)⟩, ⟨areaIndex (1,2,4),true,(266449/500000)⟩, ⟨areaIndex (1,2,3),true,(433781/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(435489/1000000)⟩, ⟨areaIndex (0,5,8),true,(555473/1000000)⟩, ⟨areaIndex (0,4,7),true,(229207/500000)⟩,
   ⟨areaIndex (0,3,5),true,(739707/1000000)⟩, ⟨areaIndex (0,3,4),true,(142897/200000)⟩, ⟨areaIndex (0,2,8),false,(579831/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(499763/1000000)⟩, ⟨areaIndex (0,2,4),true,(575277/1000000)⟩, ⟨areaIndex (4,7,9),true,(73311/500000)⟩] ++ state68

theorem steps69_checked : replay facts clauses state68 steps69 = some state69 := by decide +kernel

def steps70 : List Step :=
  [.regular ⟨.polynomial 91,[27, 21, 881],⟨areaIndex (1,2,5),true,(789/1600)⟩⟩, .regular ⟨.polynomial 136,[36, 103, 873],⟨areaIndex (1,3,5),true,(223461/250000)⟩⟩,
   .regular ⟨.polynomial 146,[22, 897, 67],⟨areaIndex (3,6,7),true,(110313/500000)⟩⟩, .regular ⟨.polynomial 54,[895, 22, 77],⟨areaIndex (1,4,8),true,(600213/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[25, 81, 17],⟨areaIndex (1,5,7),true,(46361/100000)⟩⟩, .regular ⟨.polynomial 118,[26, 24, 17],⟨areaIndex (1,5,8),true,(66607/100000)⟩⟩,
   .regular ⟨.polynomial 129,[71, 25, 91],⟨areaIndex (6,7,8),true,(161581/1000000)⟩⟩, .regular ⟨.polynomial 55,[889, 882, 30],⟨areaIndex (2,4,8),true,(448219/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[23, 883, 30],⟨areaIndex (2,5,8),true,(21751/40000)⟩⟩, .regular ⟨.polynomial 57,[33, 884, 2],⟨areaIndex (2,6,8),true,(358089/1000000)⟩⟩,
   .support 60 ⟨areaIndex (0,3,5), areaIndex (0,3,4), areaIndex (0,4,5), (897/1000)⟩ [16, 868] ⟨areaIndex (0,4,5),true,(116631/1000000)⟩, .support 61 ⟨areaIndex (0,3,4), areaIndex (0,3,5), areaIndex (3,4,5), (897/1000)⟩ [18, 868] ⟨areaIndex (3,4,5),true,(95439/1000000)⟩]

def state70 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(95439/1000000)⟩, ⟨areaIndex (0,4,5),true,(116631/1000000)⟩, ⟨areaIndex (2,6,8),true,(358089/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(21751/40000)⟩, ⟨areaIndex (2,4,8),true,(448219/1000000)⟩, ⟨areaIndex (6,7,8),true,(161581/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(66607/100000)⟩, ⟨areaIndex (1,5,7),true,(46361/100000)⟩, ⟨areaIndex (1,4,8),true,(600213/1000000)⟩,
   ⟨areaIndex (3,6,7),true,(110313/500000)⟩, ⟨areaIndex (1,3,5),true,(223461/250000)⟩, ⟨areaIndex (1,2,5),true,(789/1600)⟩] ++ state69

theorem steps70_checked : replay facts clauses state69 steps70 = some state70 := by decide +kernel

def steps71 : List Step :=
  [.support 139 ⟨areaIndex (1,2,8), areaIndex (2,6,8), areaIndex (1,2,6), (1023/1000)⟩ [12, 87] ⟨areaIndex (1,2,8),false,(225329/500000)⟩, .regular ⟨.polynomial 96,[46],⟨areaIndex (2,3,4),false,(811339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[874, 895, 90, 42, 19, 896, 86],⟨areaIndex (4,6,7),true,(43939/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[872, 887, 19, 924, 873, 4],⟨areaIndex (0,4,8),false,(35049/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[873, 888, 20, 925, 57, 14],⟨areaIndex (1,3,8),true,(17309/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[874, 889, 21, 926, 56, 865, 51],⟨areaIndex (1,4,8),false,(159353/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[875, 890, 22, 927, 81, 913, 13],⟨areaIndex (1,7,8),true,(70499/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[876, 891, 23, 928, 29, 5, 52],⟨areaIndex (2,4,8),false,(525749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,2, false⟩,[875, 31, 921, 25, 30, 933],⟨areaIndex (0,2,7),true,(208851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,3,5, true⟩,[876, 32, 922, 26, 878, 9, 861],⟨areaIndex (3,5,7),false,(35003/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,0,3, false⟩,[859, 34, 924, 98, 28, 931],⟨areaIndex (0,3,6),true,(2239/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,0,9, false⟩,[860, 35, 925, 99, 926, 26],⟨areaIndex (0,6,9),true,(117643/500000)⟩⟩]

def state71 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(117643/500000)⟩, ⟨areaIndex (0,3,6),true,(2239/15625)⟩, ⟨areaIndex (3,5,7),false,(35003/62500)⟩,
   ⟨areaIndex (0,2,7),true,(208851/1000000)⟩, ⟨areaIndex (2,4,8),false,(525749/1000000)⟩, ⟨areaIndex (1,7,8),true,(70499/500000)⟩,
   ⟨areaIndex (1,4,8),false,(159353/250000)⟩, ⟨areaIndex (1,3,8),true,(17309/125000)⟩, ⟨areaIndex (0,4,8),false,(35049/62500)⟩,
   ⟨areaIndex (4,6,7),true,(43939/250000)⟩, ⟨areaIndex (2,3,4),false,(811339/1000000)⟩, ⟨areaIndex (1,2,8),false,(225329/500000)⟩] ++ state70

theorem steps71_checked : replay facts clauses state70 steps71 = some state71 := by decide +kernel

def steps72 : List Step :=
  [.regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[861, 36, 926, 100, 87, 19, 5],⟨areaIndex (1,6,7),true,(182073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,0,5, true⟩,[876, 50, 917, 52, 946, 34, 14],⟨areaIndex (0,5,6),true,(171771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,1,3, true⟩,[877, 51, 918, 53, 28, 874],⟨areaIndex (1,3,6),false,(353823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,2,8, true⟩,[878, 52, 919, 54, 14, 7],⟨areaIndex (2,6,8),false,(411441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,8, true⟩,[878, 909, 49, 55, 24, 20, 896],⟨areaIndex (4,6,8),true,(35849/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,0,6, true⟩,[16, 904, 10, 60, 949, 57, 931],⟨areaIndex (0,6,7),true,(34401/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,1,4, false⟩,[17, 905, 11, 61, 881, 12],⟨areaIndex (1,4,7),false,(239947/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,8, true⟩,[18, 906, 12, 62, 27, 23],⟨areaIndex (4,7,8),true,(264097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,5,8, true⟩,[19, 907, 13, 63, 26, 23],⟨areaIndex (5,7,8),true,(61517/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,3,5, true⟩,[881, 50, 925, 53, 880, 21],⟨areaIndex (3,5,6),false,(454577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,7, true⟩,[12, 1, 905, 906, 12],⟨areaIndex (5,7,8),false,(11689/31250)⟩⟩, .regular ⟨.polynomial 140,[14, 49, 51],⟨areaIndex (0,2,3),true,(149079/250000)⟩⟩]

def state72 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(149079/250000)⟩, ⟨areaIndex (5,7,8),false,(11689/31250)⟩, ⟨areaIndex (3,5,6),false,(454577/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(61517/200000)⟩, ⟨areaIndex (4,7,8),true,(264097/1000000)⟩, ⟨areaIndex (1,4,7),false,(239947/500000)⟩,
   ⟨areaIndex (0,6,7),true,(34401/250000)⟩, ⟨areaIndex (4,6,8),true,(35849/125000)⟩, ⟨areaIndex (2,6,8),false,(411441/1000000)⟩,
   ⟨areaIndex (1,3,6),false,(353823/1000000)⟩, ⟨areaIndex (0,5,6),true,(171771/1000000)⟩, ⟨areaIndex (1,6,7),true,(182073/1000000)⟩] ++ state71

theorem steps72_checked : replay facts clauses state71 steps72 = some state72 := by decide +kernel

def steps73 : List Step :=
  [.regular ⟨.polynomial 63,[896, 10, 917],⟨areaIndex (0,2,6),false,(51801/200000)⟩⟩, .regular ⟨.polynomial 64,[16, 63, 912],⟨areaIndex (0,2,8),true,(515801/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[947, 42, 910],⟨areaIndex (0,3,5),true,(741473/1000000)⟩⟩, .regular ⟨.polynomial 141,[71, 9, 24],⟨areaIndex (0,4,7),true,(28769/62500)⟩⟩,
   .regular ⟨.polynomial 65,[72, 942, 11],⟨areaIndex (0,4,8),true,(32921/62500)⟩⟩, .regular ⟨.polynomial 130,[73, 17, 59],⟨areaIndex (0,4,9),true,(717473/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[16, 944, 54],⟨areaIndex (0,5,8),true,(278023/500000)⟩⟩, .regular ⟨.polynomial 72,[74, 24, 918],⟨areaIndex (1,2,8),true,(403007/1000000)⟩⟩,
   .regular ⟨.polynomial 107,[27, 40, 73],⟨areaIndex (1,3,4),true,(167219/200000)⟩⟩, .regular ⟨.polynomial 119,[28, 39, 917],⟨areaIndex (1,3,5),true,(448771/500000)⟩⟩,
   .regular ⟨.polynomial 97,[938, 21, 31],⟨areaIndex (1,4,7),true,(450829/1000000)⟩⟩, .regular ⟨.polynomial 74,[939, 66, 18],⟨areaIndex (1,4,8),true,(75199/125000)⟩⟩]

def state73 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(75199/125000)⟩, ⟨areaIndex (1,4,7),true,(450829/1000000)⟩, ⟨areaIndex (1,3,5),true,(448771/500000)⟩,
   ⟨areaIndex (1,3,4),true,(167219/200000)⟩, ⟨areaIndex (1,2,8),true,(403007/1000000)⟩, ⟨areaIndex (0,5,8),true,(278023/500000)⟩,
   ⟨areaIndex (0,4,9),true,(717473/1000000)⟩, ⟨areaIndex (0,4,8),true,(32921/62500)⟩, ⟨areaIndex (0,4,7),true,(28769/62500)⟩,
   ⟨areaIndex (0,3,5),true,(741473/1000000)⟩, ⟨areaIndex (0,2,8),true,(515801/1000000)⟩, ⟨areaIndex (0,2,6),false,(51801/200000)⟩] ++ state72

theorem steps73_checked : replay facts clauses state72 steps73 = some state73 := by decide +kernel

def steps74 : List Step :=
  [.regular ⟨.polynomial 75,[69, 23, 61],⟨areaIndex (1,5,7),true,(464399/1000000)⟩⟩, .regular ⟨.polynomial 3,[931, 924, 17],⟨areaIndex (2,4,8),true,(450097/1000000)⟩⟩,
   .regular ⟨.polynomial 148,[79, 921, 18],⟨areaIndex (3,4,7),true,(454507/1000000)⟩⟩, .regular ⟨.polynomial 99,[975, 28, 971, 15, 14],⟨areaIndex (0,1,3),true,(265569/1000000)⟩⟩,
   .regular ⟨.polynomial 150,[976, 22, 972, 31, 15],⟨areaIndex (0,1,7),true,(311/2500)⟩⟩, .regular ⟨.polynomial 77,[977, 955, 973, 15, 16],⟨areaIndex (0,1,8),true,(1093/5000)⟩⟩,
   .regular ⟨.polynomial 151,[978, 30, 974, 967, 17],⟨areaIndex (0,1,9),true,(43837/250000)⟩⟩, .regular ⟨.polynomial 142,[65, 956, 968, 15, 910],⟨areaIndex (0,2,7),true,(1309/6250)⟩⟩,
   .regular ⟨.polynomial 78,[17, 958, 965, 30, 893],⟨areaIndex (0,3,6),true,(8979/62500)⟩⟩, .regular ⟨.polynomial 9,[5, 929, 966, 11, 914],⟨areaIndex (1,3,8),true,(139181/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[22, 930, 967, 943, 915],⟨areaIndex (2,3,8),true,(170827/1000000)⟩⟩, .regular ⟨.polynomial 17,[944, 928, 940, 47, 25],⟨areaIndex (2,4,5),true,(189587/1000000)⟩⟩]

def state74 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(189587/1000000)⟩, ⟨areaIndex (2,3,8),true,(170827/1000000)⟩, ⟨areaIndex (1,3,8),true,(139181/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(8979/62500)⟩, ⟨areaIndex (0,2,7),true,(1309/6250)⟩, ⟨areaIndex (0,1,9),true,(43837/250000)⟩,
   ⟨areaIndex (0,1,8),true,(1093/5000)⟩, ⟨areaIndex (0,1,7),true,(311/2500)⟩, ⟨areaIndex (0,1,3),true,(265569/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(454507/1000000)⟩, ⟨areaIndex (2,4,8),true,(450097/1000000)⟩, ⟨areaIndex (1,5,7),true,(464399/1000000)⟩] ++ state73

theorem steps74_checked : replay facts clauses state73 steps74 = some state74 := by decide +kernel

def steps75 : List Step :=
  [.regular ⟨.polynomial 122,[980, 85, 88, 952, 60],⟨areaIndex (0,4,6),true,(1483/10000)⟩⟩, .regular ⟨.polynomial 123,[12, 936, 42, 76, 26],⟨areaIndex (1,2,7),true,(170343/1000000)⟩⟩,
   .regular ⟨.polynomial 152,[14, 937, 43, 12, 49],⟨areaIndex (4,7,8),true,(264969/1000000)⟩⟩, .regular ⟨.polynomial 110,[5, 931, 15, 935, 833],⟨areaIndex (3,4,8),true,(97829/1000000)⟩⟩,
   .regular ⟨.polynomial 153,[65, 966, 14, 984, 20, 3, 46],⟨areaIndex (0,2,6),true,(3706/15625)⟩⟩, .regular ⟨.polynomial 25,[66, 967, 90, 11, 957, 27, 49],⟨areaIndex (1,2,6),true,(124529/500000)⟩⟩,
   .regular ⟨.polynomial 138,[15, 12, 19, 975, 961, 25, 914],⟨areaIndex (0,7,8),true,(216107/1000000)⟩⟩, .regular ⟨.polynomial 101,[7, 969, 936, 29, 948, 26, 904],⟨areaIndex (2,4,6),true,(48457/250000)⟩⟩,
   .regular ⟨.polynomial 154,[23, 969, 17, 13, 963, 26, 37],⟨areaIndex (0,3,9),true,(233571/500000)⟩⟩, .regular ⟨.polynomial 155,[32, 51, 971, 70, 31, 961, 59],⟨areaIndex (0,1,4),false,(4717/25000)⟩⟩,
   .regular ⟨.polynomial 112,[59, 89, 938, 990, 27, 962, 54],⟨areaIndex (1,5,6),true,(76883/500000)⟩⟩, .regular ⟨.polynomial 36,[44, 931, 19, 952, 14, 70, 956],⟨areaIndex (0,1,6),false,(13501/125000)⟩⟩]

def state75 : List Endpoint :=
  [⟨areaIndex (0,1,6),false,(13501/125000)⟩, ⟨areaIndex (1,5,6),true,(76883/500000)⟩, ⟨areaIndex (0,1,4),false,(4717/25000)⟩,
   ⟨areaIndex (0,3,9),true,(233571/500000)⟩, ⟨areaIndex (2,4,6),true,(48457/250000)⟩, ⟨areaIndex (0,7,8),true,(216107/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(124529/500000)⟩, ⟨areaIndex (0,2,6),true,(3706/15625)⟩, ⟨areaIndex (3,4,8),true,(97829/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(264969/1000000)⟩, ⟨areaIndex (1,2,7),true,(170343/1000000)⟩, ⟨areaIndex (0,4,6),true,(1483/10000)⟩] ++ state74

theorem steps75_checked : replay facts clauses state74 steps75 = some state75 := by decide +kernel

def steps76 : List Step :=
  [.regular ⟨.polynomial 40,[33, 947, 944, 16, 981, 87, 909],⟨areaIndex (2,3,7),true,(172493/1000000)⟩⟩, .regular ⟨.polynomial 156,[87, 841, 974, 14, 4, 948, 81],⟨areaIndex (3,7,9),true,(159599/1000000)⟩⟩,
   .regular ⟨.polynomial 113,[998, 71, 9, 969, 994, 1, 74],⟨areaIndex (0,3,7),true,(54557/250000)⟩⟩, .regular ⟨.polynomial 145,[957, 4, 28, 956, 13, 944, 926],⟨areaIndex (5,6,7),true,(13/100)⟩⟩,
   .regular ⟨.polynomial 105,[26, 5, 28, 957, 32, 945, 927],⟨areaIndex (5,6,8),true,(293369/1000000)⟩⟩, .regular ⟨.polynomial 157,[5, 20, 50],⟨areaIndex (0,1,3),false,(318167/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[22, 3, 5],⟨areaIndex (0,2,3),true,(600161/1000000)⟩⟩, .regular ⟨.polynomial 46,[14, 18, 11],⟨areaIndex (0,2,4),true,(36207/62500)⟩⟩,
   .regular ⟨.polynomial 106,[15, 54, 961],⟨areaIndex (0,2,5),true,(100391/200000)⟩⟩, .regular ⟨.polynomial 106,[941, 16, 962],⟨areaIndex (0,5,6),false,(24199/125000)⟩⟩,
   .regular ⟨.polynomial 127,[991, 41, 18],⟨areaIndex (0,3,4),true,(143513/200000)⟩⟩, .regular ⟨.polynomial 116,[992, 40, 955],⟨areaIndex (0,3,5),true,(371023/500000)⟩⟩]

def state76 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(371023/500000)⟩, ⟨areaIndex (0,3,4),true,(143513/200000)⟩, ⟨areaIndex (0,5,6),false,(24199/125000)⟩,
   ⟨areaIndex (0,2,5),true,(100391/200000)⟩, ⟨areaIndex (0,2,4),true,(36207/62500)⟩, ⟨areaIndex (0,2,3),true,(600161/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(318167/1000000)⟩, ⟨areaIndex (5,6,8),true,(293369/1000000)⟩, ⟨areaIndex (5,6,7),true,(13/100)⟩,
   ⟨areaIndex (0,3,7),true,(54557/250000)⟩, ⟨areaIndex (3,7,9),true,(159599/1000000)⟩, ⟨areaIndex (2,3,7),true,(172493/1000000)⟩] ++ state75

theorem steps76_checked : replay facts clauses state75 steps76 = some state76 := by decide +kernel

def steps77 : List Step :=
  [.regular ⟨.polynomial 158,[0, 15, 938],⟨areaIndex (3,5,9),true,(54001/125000)⟩⟩, .regular ⟨.polynomial 159,[10, 986, 11],⟨areaIndex (0,3,9),true,(470827/1000000)⟩⟩,
   .regular ⟨.polynomial 160,[60, 56, 10],⟨areaIndex (0,5,7),true,(703/1600)⟩⟩, .regular ⟨.polynomial 49,[61, 989, 10],⟨areaIndex (0,5,8),true,(27907/50000)⟩⟩,
   .regular ⟨.polynomial 50,[26, 983, 15],⟨areaIndex (1,2,3),true,(108959/250000)⟩⟩, .regular ⟨.polynomial 51,[23, 981, 21],⟨areaIndex (1,2,4),true,(267943/500000)⟩⟩,
   .regular ⟨.polynomial 51,[941, 982, 22],⟨areaIndex (1,2,6),false,(267549/1000000)⟩⟩, .regular ⟨.polynomial 91,[25, 20, 972],⟨areaIndex (1,2,5),true,(30989/62500)⟩⟩,
   .regular ⟨.polynomial 161,[34, 44, 28],⟨areaIndex (1,3,4),true,(419301/500000)⟩⟩, .regular ⟨.polynomial 93,[22, 68, 17],⟨areaIndex (1,5,7),true,(465839/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[30, 965, 31],⟨areaIndex (3,4,7),true,(227899/500000)⟩⟩, .support 60 ⟨areaIndex (0,3,5), areaIndex (0,3,4), areaIndex (0,4,5), (897/1000)⟩ [11, 953] ⟨areaIndex (0,4,5),true,(117/1000)⟩]

def state77 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(117/1000)⟩, ⟨areaIndex (3,4,7),true,(227899/500000)⟩, ⟨areaIndex (1,5,7),true,(465839/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(419301/500000)⟩, ⟨areaIndex (1,2,5),true,(30989/62500)⟩, ⟨areaIndex (1,2,6),false,(267549/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(267943/500000)⟩, ⟨areaIndex (1,2,3),true,(108959/250000)⟩, ⟨areaIndex (0,5,8),true,(27907/50000)⟩,
   ⟨areaIndex (0,5,7),true,(703/1600)⟩, ⟨areaIndex (0,3,9),true,(470827/1000000)⟩, ⟨areaIndex (3,5,9),true,(54001/125000)⟩] ++ state76

theorem steps77_checked : replay facts clauses state76 steps77 = some state77 := by decide +kernel

def steps78 : List Step :=
  [.support 61 ⟨areaIndex (0,3,4), areaIndex (0,3,5), areaIndex (3,4,5), (897/1000)⟩ [13, 953] ⟨areaIndex (3,4,5),true,(95851/1000000)⟩, .support 139 ⟨areaIndex (1,2,8), areaIndex (2,6,8), areaIndex (1,2,6), (1023/1000)⟩ [6, 69] ⟨areaIndex (1,2,8),false,(8951/20000)⟩,
   .regular ⟨.polynomial 62,[1],⟨areaIndex (2,3,5),false,(904149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[956, 971, 11, 1008, 46, 994, 5],⟨areaIndex (1,7,8),true,(35343/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[957, 972, 12, 1009, 21, 985],⟨areaIndex (2,3,8),true,(171287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[958, 973, 13, 1010, 20, 2],⟨areaIndex (2,5,8),false,(627697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[959, 974, 14, 1011, 16, 17],⟨areaIndex (3,8,9),true,(27009/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,2,9, false⟩,[940, 26, 1005, 77, 1016, 981, 871],⟨areaIndex (2,6,9),true,(248521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,3,9, true⟩,[941, 27, 1006, 78, 18, 19, 1],⟨areaIndex (3,6,9),true,(339033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,0,5, true⟩,[956, 37, 997, 39, 1026, 24, 9],⟨areaIndex (0,5,6),true,(86193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,1,2, true⟩,[8, 981, 6, 44, 8],⟨areaIndex (1,2,7),false,(106589/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,2,5, false⟩,[9, 982, 7, 45, 15, 5],⟨areaIndex (2,5,7),false,(39191/200000)⟩⟩]

def state78 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(39191/200000)⟩, ⟨areaIndex (1,2,7),false,(106589/500000)⟩, ⟨areaIndex (0,5,6),true,(86193/500000)⟩,
   ⟨areaIndex (3,6,9),true,(339033/1000000)⟩, ⟨areaIndex (2,6,9),true,(248521/1000000)⟩, ⟨areaIndex (3,8,9),true,(27009/250000)⟩,
   ⟨areaIndex (2,5,8),false,(627697/1000000)⟩, ⟨areaIndex (2,3,8),true,(171287/1000000)⟩, ⟨areaIndex (1,7,8),true,(35343/250000)⟩,
   ⟨areaIndex (2,3,5),false,(904149/1000000)⟩, ⟨areaIndex (1,2,8),false,(8951/20000)⟩, ⟨areaIndex (3,4,5),true,(95851/1000000)⟩] ++ state77

theorem steps78_checked : replay facts clauses state77 steps78 = some state78 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(318167/1000000)⟩, ⟨areaIndex (0,1,4),false,(4717/25000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,6),false,(13501/125000)⟩, ⟨areaIndex (0,2,4),true,(36207/62500)⟩, ⟨areaIndex (0,2,5),true,(100391/200000)⟩,
   ⟨areaIndex (0,3,4),true,(143513/200000)⟩, ⟨areaIndex (0,3,9),true,(470827/1000000)⟩, ⟨areaIndex (0,4,5),true,(117/1000)⟩,
   ⟨areaIndex (0,5,6),true,(86193/500000)⟩, ⟨areaIndex (0,5,6),false,(24199/125000)⟩, ⟨areaIndex (0,5,7),true,(703/1600)⟩,
   ⟨areaIndex (0,7,8),true,(216107/1000000)⟩, ⟨areaIndex (1,2,3),true,(108959/250000)⟩, ⟨areaIndex (1,2,4),true,(267943/500000)⟩,
   ⟨areaIndex (1,2,6),true,(124529/500000)⟩, ⟨areaIndex (1,2,6),false,(267549/1000000)⟩, ⟨areaIndex (1,2,7),false,(106589/500000)⟩,
   ⟨areaIndex (1,3,4),true,(419301/500000)⟩, ⟨areaIndex (1,7,8),true,(35343/250000)⟩, ⟨areaIndex (2,3,5),false,(904149/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(172493/1000000)⟩, ⟨areaIndex (2,3,8),true,(171287/1000000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),false,(39191/200000)⟩, ⟨areaIndex (2,6,9),true,(248521/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(95851/1000000)⟩, ⟨areaIndex (3,4,7),true,(227899/500000)⟩, ⟨areaIndex (3,4,8),true,(97829/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(339033/1000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(27009/250000)⟩,
   ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩]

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
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hb54 := replay_sound hs hx hr hb53 steps53_checked
  have hb55 := replay_sound hs hx hr hb54 steps54_checked
  have hb56 := replay_sound hs hx hr hb55 steps55_checked
  have hb57 := replay_sound hs hx hr hb56 steps56_checked
  have hb58 := replay_sound hs hx hr hb57 steps57_checked
  have hb59 := replay_sound hs hx hr hb58 steps58_checked
  have hb60 := replay_sound hs hx hr hb59 steps59_checked
  have hb61 := replay_sound hs hx hr hb60 steps60_checked
  have hb62 := replay_sound hs hx hr hb61 steps61_checked
  have hb63 := replay_sound hs hx hr hb62 steps62_checked
  have hb64 := replay_sound hs hx hr hb63 steps63_checked
  have hb65 := replay_sound hs hx hr hb64 steps64_checked
  have hb66 := replay_sound hs hx hr hb65 steps65_checked
  have hb67 := replay_sound hs hx hr hb66 steps66_checked
  have hb68 := replay_sound hs hx hr hb67 steps67_checked
  have hb69 := replay_sound hs hx hr hb68 steps68_checked
  have hb70 := replay_sound hs hx hr hb69 steps69_checked
  have hb71 := replay_sound hs hx hr hb70 steps70_checked
  have hb72 := replay_sound hs hx hr hb71 steps71_checked
  have hb73 := replay_sound hs hx hr hb72 steps72_checked
  have hb74 := replay_sound hs hx hr hb73 steps73_checked
  have hb75 := replay_sound hs hx hr hb74 steps74_checked
  have hb76 := replay_sound hs hx hr hb75 steps75_checked
  have hb77 := replay_sound hs hx hr hb76 steps76_checked
  have hb78 := replay_sound hs hx hr hb77 steps77_checked
  have hb79 := replay_sound hs hx hr hb78 steps78_checked
  have hsub : exported.all (state78.contains) = true := by decide +kernel
  intro e he
  exact hb79 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhllhhStage0
