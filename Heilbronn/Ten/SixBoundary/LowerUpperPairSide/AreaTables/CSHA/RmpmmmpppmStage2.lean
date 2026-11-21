module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmpmmmpppm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmpppmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((334629/1000000),(120099/200000)), ((139771/1000000),(336417/1000000)), ((515613/1000000),(711341/1000000)), ((37349/50000),(907/1000)), ((354511/1000000),(660501/1000000)), ((831367/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((584871/1000000),(155987/200000)), ((18687/62500),(497069/1000000)), ((38069/200000),(486533/1000000)), ((506117/1000000),(375081/500000)), ((229579/250000),(1)), ((53031/125000),(145667/250000))]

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
  [⟨areaIndex (4,5,9),false,(437535506619/1000000000000)⟩, ⟨areaIndex (3,4,9),false,(9975241179/31250000000)⟩, ⟨areaIndex (3,4,5),false,(224370697887/1000000000000)⟩,
   ⟨areaIndex (2,7,9),false,(217173462431/1000000000000)⟩, ⟨areaIndex (2,5,9),false,(196204548871/250000000000)⟩, ⟨areaIndex (2,5,7),false,(520617238297/1000000000000)⟩,
   ⟨areaIndex (2,4,9),false,(72281997517/125000000000)⟩, ⟨areaIndex (2,3,9),false,(3653731141/15625000000)⟩, ⟨areaIndex (2,3,5),false,(952047991/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(235417272257/250000000000)⟩, ⟨areaIndex (1,4,9),false,(4807037403/6250000000)⟩, ⟨areaIndex (1,4,5),false,(660501/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(6488707347/15625000000)⟩, ⟨areaIndex (1,3,5),false,(987001297/1000000000)⟩, ⟨areaIndex (1,3,4),false,(1749556287/2500000000)⟩,
   ⟨areaIndex (1,2,9),false,(8325888719/25000000000)⟩, ⟨areaIndex (1,2,7),false,(28410972833/100000000000)⟩, ⟨areaIndex (1,2,4),false,(57157/100000)⟩,
   ⟨areaIndex (1,2,3),false,(51841399/100000000)⟩, ⟨areaIndex (0,5,9),false,(665371/1000000)⟩, ⟨areaIndex (0,5,7),false,(103789226177/200000000000)⟩,
   ⟨areaIndex (0,4,9),false,(633600078691/1000000000000)⟩, ⟨areaIndex (0,4,5),false,(439478210871/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(665371/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(519188034639/1000000000000)⟩, ⟨areaIndex (0,2,9),false,(591303167049/1000000000000)⟩, ⟨areaIndex (0,2,5),false,(473305672511/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(17358211541/25000000000)⟩, ⟨areaIndex (0,2,3),false,(163704914641/200000000000)⟩, ⟨areaIndex (0,1,9),false,(598003302383/1000000000000)⟩,
   ⟨areaIndex (0,1,5),false,(223842115707/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(26551391079/50000000000)⟩, ⟨areaIndex (0,1,3),false,(140721698517/200000000000)⟩,
   ⟨areaIndex (0,1,2),false,(6864498543/20000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(36987196163/250000000000)⟩, ⟨areaIndex (4,5,7),true,(178294571741/1000000000000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(20539/125000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(50499387581/500000000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(354511/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(771339067033/1000000000000)⟩, ⟨areaIndex (2,3,4),true,(408294329/1250000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,4,9),true,(24566601493/62500000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(15914937479/50000000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(802977778621/1000000000000)⟩, ⟨areaIndex (1,3,4),true,(92409703/250000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(373191701177/1000000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(14880075567/125000000000)⟩, ⟨areaIndex (0,2,4),true,(41887205451/100000000000)⟩,
   ⟨areaIndex (0,2,3),true,(547242536163/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(18372590523/100000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(392263711621/1000000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (437535506619/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (9975241179/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (224370697887/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,7,9) false false
      [((-1),[8, 13]), ((1),[2, 13]), ((1),[9, 12]), ((-1),[2, 9])] (217173462431/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (196204548871/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (520617238297/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (72281997517/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (3653731141/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (952047991/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (235417272257/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (4807037403/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (660501/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (6488707347/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (987001297/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (1749556287/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (8325888719/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,7) true false
      [((1),[2, 9]), ((-1),[1, 9])] (28410972833/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (57157/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (51841399/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (665371/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (103789226177/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (633600078691/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (439478210871/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (665371/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (519188034639/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (591303167049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (473305672511/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (17358211541/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (163704914641/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (598003302383/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (223842115707/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (26551391079/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (140721698517/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (6864498543/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (36987196163/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (178294571741/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (20539/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,8) true true
      [((-1),[4, 11]), ((1),[3, 4]), ((1),[11]), ((1),[10]), ((-1),[]), ((-1),[3, 10])] (50499387581/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (354511/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (771339067033/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (408294329/1250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (24566601493/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (15914937479/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (802977778621/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (92409703/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (373191701177/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (14880075567/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (41887205451/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (547242536163/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (18372590523/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (392263711621/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,9) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,3,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,3,4,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,2,3,4,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,3,5,7,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨9,0,1,3,4⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 3 2 5 7 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 7 1 3 5 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 8 1 3 5 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 5 7 0 3 4 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 5 8 0 2 3 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 7 9 0 1 3 4

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,1,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,3,4,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,3,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,5,8,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,2,3,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,5,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (2,7,8,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def terms28 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-1),[(1,3,9),(0,1,9)]), ((1156/625),[(1,3,9)]), ((-1156/625),[(0,3,9)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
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
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((1),[(5,7,8)]), ((1),[(7,8,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(5,7,8)]), ((1),[(7,8,9)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 9 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (0,1,4) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,3,5) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,5,7) 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (1,2,3) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (2,3,4) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨5,0,2,7,8⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨9,2,5,7,8⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 2 5 0 1 7 9

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 2 5 0 3 8 9

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (0,1,7,9)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (0,4,8,9)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (0,5,7,8)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (1,3,5,7)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (1,4,5,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (0,4,9) 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (0,5,9) 8

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 2 7 0 1 5 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 4 8 1 2 3 5

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (0,1,3,8)

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (0,2,4,8)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (1,5,7,8)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (1,5,8,9)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (2,4,5,8)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (0,2,4) 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (1,5,9) 8

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .fan (2,4,5) 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨5,1,2,8,9⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 0 8 1 2 3 5

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .affine (0,2,3,7)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 0 9 2 3 5 7

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (0,2,7,9)

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (1,2,5,9)

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .affine (2,3,5,9)

def clause72 : Clause := [(relation72.index facts true).getD []]

def terms73 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause73 : Clause := [(terms73.index facts).getD []]

theorem clause73_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause73).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms73 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms73,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation74 : Relation := .fan (1,4,5) 8

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨1,0,2,5,9⟩

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .plucker ⟨5,0,1,2,7⟩

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .plucker ⟨9,0,1,3,5⟩

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .six 2 5 1 3 4 7

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .six 3 8 0 1 5 9

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .affine (1,4,7,9)

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .affine (2,4,7,9)

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .affine (2,5,7,9)

def clause87 : Clause := [(relation87.index facts true).getD []]

def terms88 : SignedPoly := [((1),[(3,8,9),(3,7,9)]), ((-1023/1000),[(3,8,9)]), ((-1023/1000),[(3,7,8)])]

def clause88 : Clause := [(terms88.index facts).getD []]

theorem clause88_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause88).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms88 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 8) (c := 0) (d := 7) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms88,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   clause73_holds S hs,
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   clause88_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[73, 63, 54],⟨areaIndex (0,1,9),true,(14789/40000)⟩⟩, .regular ⟨.polynomial 0,[30, 64, 55],⟨areaIndex (0,1,7),false,(103001/250000)⟩⟩,
   .regular ⟨.polynomial 1,[27, 65, 46],⟨areaIndex (0,2,7),false,(50663/125000)⟩⟩, .regular ⟨.polynomial 2,[72, 71, 45],⟨areaIndex (0,3,4),true,(143499/500000)⟩⟩,
   .regular ⟨.polynomial 2,[28, 73, 72],⟨areaIndex (3,4,8),false,(333189/1000000)⟩⟩, .regular ⟨.polynomial 3,[13, 56, 52],⟨areaIndex (3,5,7),false,(36253/62500)⟩⟩,
   .regular ⟨.polynomial 4,[82, 74, 81, 75, 30],⟨areaIndex (0,1,8),true,(1503/12500)⟩⟩, .regular ⟨.polynomial 5,[79, 75, 78, 76, 31],⟨areaIndex (0,2,8),true,(2704/15625)⟩⟩,
   .regular ⟨.polynomial 6,[69, 62, 68, 63, 20],⟨areaIndex (1,5,7),true,(335243/1000000)⟩⟩, .regular ⟨.polynomial 7,[81, 56, 79, 60, 17],⟨areaIndex (0,2,7),true,(171999/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[61, 55, 60, 57, 18],⟨areaIndex (2,7,9),true,(47523/500000)⟩⟩, .regular ⟨.polynomial 9,[87, 62, 83, 71, 29],⟨areaIndex (0,3,7),true,(168541/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(168541/1000000)⟩, ⟨areaIndex (2,7,9),true,(47523/500000)⟩, ⟨areaIndex (0,2,7),true,(171999/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(335243/1000000)⟩, ⟨areaIndex (0,2,8),true,(2704/15625)⟩, ⟨areaIndex (0,1,8),true,(1503/12500)⟩,
   ⟨areaIndex (3,5,7),false,(36253/62500)⟩, ⟨areaIndex (3,4,8),false,(333189/1000000)⟩, ⟨areaIndex (0,3,4),true,(143499/500000)⟩,
   ⟨areaIndex (0,2,7),false,(50663/125000)⟩, ⟨areaIndex (0,1,7),false,(103001/250000)⟩, ⟨areaIndex (0,1,9),true,(14789/40000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[73, 63, 72, 64, 30],⟨areaIndex (3,5,7),true,(282421/1000000)⟩⟩, .regular ⟨.polynomial 11,[81, 69, 80, 70, 44],⟨areaIndex (4,8,9),true,(33549/250000)⟩⟩,
   .regular ⟨.polynomial 12,[60, 49, 59, 50, 19],⟨areaIndex (5,8,9),true,(28117/200000)⟩⟩, .regular ⟨.polynomial 13,[75, 62, 6, 66, 9],⟨areaIndex (1,2,7),true,(49241/500000)⟩⟩,
   .regular ⟨.polynomial 14,[15, 57, 83, 75, 26],⟨areaIndex (0,3,9),true,(2251/12500)⟩⟩, .regular ⟨.polynomial 15,[64, 86, 53, 89, 63, 5, 40],⟨areaIndex (2,7,8),true,(69521/500000)⟩⟩,
   .regular ⟨.polynomial 16,[79, 81, 58, 91, 77, 84, 27],⟨areaIndex (0,3,7),true,(194023/1000000)⟩⟩, .regular ⟨.polynomial 17,[59, 12, 74, 88, 78, 84, 32],⟨areaIndex (0,8,9),true,(111697/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[16, 56, 88, 7, 89, 58, 40],⟨areaIndex (3,4,8),true,(133997/1000000)⟩⟩, .regular ⟨.polynomial 19,[93, 57, 72, 86, 2, 67, 18],⟨areaIndex (3,5,8),true,(47857/250000)⟩⟩,
   .regular ⟨.polynomial 20,[84, 85, 18, 76, 97, 61, 54],⟨areaIndex (4,7,9),true,(30917/250000)⟩⟩, .regular ⟨.polynomial 21,[16, 91, 80],⟨areaIndex (0,1,4),true,(957/3125)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(957/3125)⟩, ⟨areaIndex (4,7,9),true,(30917/250000)⟩, ⟨areaIndex (3,5,8),true,(47857/250000)⟩,
   ⟨areaIndex (3,4,8),true,(133997/1000000)⟩, ⟨areaIndex (0,8,9),true,(111697/1000000)⟩, ⟨areaIndex (0,3,7),true,(194023/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(69521/500000)⟩, ⟨areaIndex (0,3,9),true,(2251/12500)⟩, ⟨areaIndex (1,2,7),true,(49241/500000)⟩,
   ⟨areaIndex (5,8,9),true,(28117/200000)⟩, ⟨areaIndex (4,8,9),true,(33549/250000)⟩, ⟨areaIndex (3,5,7),true,(282421/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[93, 92, 3],⟨areaIndex (0,3,4),true,(319997/1000000)⟩⟩, .regular ⟨.polynomial 23,[94, 90, 3],⟨areaIndex (0,3,5),true,(94357/250000)⟩⟩,
   .regular ⟨.polynomial 24,[91, 6, 11],⟨areaIndex (0,5,9),true,(172641/500000)⟩⟩, .regular ⟨.polynomial 25,[11, 87, 78],⟨areaIndex (1,2,3),true,(142241/500000)⟩⟩,
   .regular ⟨.polynomial 26,[74, 10, 64],⟨areaIndex (2,5,7),true,(162521/500000)⟩⟩, .regular ⟨.polynomial 27,[11, 18, 63],⟨areaIndex (2,8,9),true,(20443/62500)⟩⟩,
   .support 28 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [96, 35] ⟨areaIndex (0,2,5),true,(137013/1000000)⟩, .regular ⟨.polynomial 29,[3],⟨areaIndex (1,2,5),true,(142241/500000)⟩⟩,
   .regular ⟨.polynomial 30,[75],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[64, 90, 101, 26, 16, 92, 74],⟨areaIndex (3,8,9),true,(5633/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,0,4, false⟩,[63, 88, 97, 107, 65, 55],⟨areaIndex (0,4,7),false,(519113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,0,5, false⟩,[64, 89, 98, 108, 65, 54],⟨areaIndex (0,5,7),false,(493229/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(493229/1000000)⟩, ⟨areaIndex (0,4,7),false,(519113/1000000)⟩, ⟨areaIndex (3,8,9),true,(5633/40000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(142241/500000)⟩, ⟨areaIndex (0,2,5),true,(137013/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(20443/62500)⟩, ⟨areaIndex (2,5,7),true,(162521/500000)⟩, ⟨areaIndex (1,2,3),true,(142241/500000)⟩,
   ⟨areaIndex (0,5,9),true,(172641/500000)⟩, ⟨areaIndex (0,3,5),true,(94357/250000)⟩, ⟨areaIndex (0,3,4),true,(319997/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,1,5, false⟩,[65, 90, 99, 109, 110, 45],⟨areaIndex (1,5,7),false,(317157/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[66, 91, 100, 110, 6, 5, 41],⟨areaIndex (2,5,7),false,(475163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[67, 92, 101, 111, 13, 100, 79],⟨areaIndex (3,4,7),true,(42831/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[68, 93, 102, 112, 13, 100, 79],⟨areaIndex (3,5,7),true,(296779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[65, 29, 103, 30, 13, 85],⟨areaIndex (5,7,9),true,(41163/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, false⟩,[65, 20, 109, 110, 117, 17],⟨areaIndex (0,1,8),true,(391/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[66, 21, 110, 111, 63, 83],⟨areaIndex (4,8,9),false,(194977/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[66, 21, 108, 112, 106, 82, 2],⟨areaIndex (7,8,9),true,(51507/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[65, 30, 24, 112, 69, 50],⟨areaIndex (2,8,9),false,(125553/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[9, 81, 109, 110, 112, 82, 22],⟨areaIndex (4,8,9),true,(87647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[64, 97, 106, 30, 4, 38, 115],⟨areaIndex (0,7,8),true,(113123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[65, 98, 107, 31, 105, 96, 90],⟨areaIndex (4,5,7),true,(18033/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(18033/100000)⟩, ⟨areaIndex (0,7,8),true,(113123/1000000)⟩, ⟨areaIndex (4,8,9),true,(87647/500000)⟩,
   ⟨areaIndex (2,8,9),false,(125553/250000)⟩, ⟨areaIndex (7,8,9),true,(51507/500000)⟩, ⟨areaIndex (4,8,9),false,(194977/500000)⟩,
   ⟨areaIndex (0,1,8),true,(391/3125)⟩, ⟨areaIndex (5,7,9),true,(41163/250000)⟩, ⟨areaIndex (3,5,7),true,(296779/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(42831/250000)⟩, ⟨areaIndex (2,5,7),false,(475163/1000000)⟩, ⟨areaIndex (1,5,7),false,(317157/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[15, 8, 19, 99, 120, 17],⟨areaIndex (0,2,7),true,(52541/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[16, 9, 20, 100, 21, 17],⟨areaIndex (1,2,7),true,(131119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[17, 10, 21, 101, 100, 95],⟨areaIndex (2,7,9),true,(13061/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[18, 11, 22, 102, 18],⟨areaIndex (3,5,7),false,(244479/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[14, 88, 34, 98, 105, 95, 13],⟨areaIndex (3,4,8),true,(154057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[15, 89, 35, 99, 105, 13],⟨areaIndex (3,5,8),true,(104527/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[16, 90, 36, 100, 103, 6],⟨areaIndex (4,5,8),true,(2617/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[17, 91, 37, 101, 100, 14],⟨areaIndex (5,8,9),true,(168057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[60, 15, 5, 27, 133, 130, 55],⟨areaIndex (0,1,7),true,(207609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[61, 1, 27, 103, 134, 131, 56],⟨areaIndex (0,1,8),true,(125791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[13, 14, 7, 40, 110, 4, 98],⟨areaIndex (3,5,7),true,(149067/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[14, 15, 8, 41, 104, 3],⟨areaIndex (5,7,9),true,(88659/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(88659/500000)⟩, ⟨areaIndex (3,5,7),true,(149067/500000)⟩, ⟨areaIndex (0,1,8),true,(125791/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(207609/1000000)⟩, ⟨areaIndex (5,8,9),true,(168057/1000000)⟩, ⟨areaIndex (4,5,8),true,(2617/25000)⟩,
   ⟨areaIndex (3,5,8),true,(104527/500000)⟩, ⟨areaIndex (3,4,8),true,(154057/1000000)⟩, ⟨areaIndex (3,5,7),false,(244479/500000)⟩,
   ⟨areaIndex (2,7,9),true,(13061/125000)⟩, ⟨areaIndex (1,2,7),true,(131119/1000000)⟩, ⟨areaIndex (0,2,7),true,(52541/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.support 31 ⟨areaIndex (1,3,9), areaIndex (0,1,9), areaIndex (0,3,9), (1156/625)⟩ [119, 89] ⟨areaIndex (0,3,9),true,(37759/200000)⟩, .regular ⟨.polynomial 32,[97, 17],⟨areaIndex (1,5,9),true,(43929/62500)⟩⟩,
   .regular ⟨.polynomial 33,[98, 18],⟨areaIndex (2,5,9),true,(43929/62500)⟩⟩, .regular ⟨.polynomial 34,[5, 131, 120],⟨areaIndex (0,1,4),true,(311791/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[7, 127, 118],⟨areaIndex (0,1,9),true,(393609/1000000)⟩⟩, .regular ⟨.polynomial 2,[134, 133, 12],⟨areaIndex (0,3,4),true,(340057/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[135, 131, 12],⟨areaIndex (0,3,5),true,(197527/500000)⟩⟩, .regular ⟨.polynomial 36,[132, 20, 103],⟨areaIndex (0,5,7),true,(299123/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[18, 128, 119],⟨areaIndex (1,2,3),true,(317119/1000000)⟩⟩, .regular ⟨.polynomial 38,[120, 117, 30],⟨areaIndex (2,3,4),true,(89331/250000)⟩⟩,
   .regular ⟨.polynomial 4,[146, 138, 6, 139, 94],⟨areaIndex (0,1,8),true,(63057/500000)⟩⟩, .regular ⟨.polynomial 39,[2, 42, 39, 122, 38],⟨areaIndex (1,2,7),true,(28563/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(28563/200000)⟩, ⟨areaIndex (0,1,8),true,(63057/500000)⟩, ⟨areaIndex (2,3,4),true,(89331/250000)⟩,
   ⟨areaIndex (1,2,3),true,(317119/1000000)⟩, ⟨areaIndex (0,5,7),true,(299123/1000000)⟩, ⟨areaIndex (0,3,5),true,(197527/500000)⟩,
   ⟨areaIndex (0,3,4),true,(340057/1000000)⟩, ⟨areaIndex (0,1,9),true,(393609/1000000)⟩, ⟨areaIndex (0,1,4),true,(311791/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(43929/62500)⟩, ⟨areaIndex (1,5,9),true,(43929/62500)⟩, ⟨areaIndex (0,3,9),true,(37759/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 8,[123, 9, 122, 43, 39],⟨areaIndex (2,7,9),true,(105397/1000000)⟩⟩, .regular ⟨.polynomial 40,[147, 125, 6, 41, 86],⟨areaIndex (0,2,5),true,(37309/200000)⟩⟩,
   .regular ⟨.polynomial 41,[0, 110, 6, 120, 36],⟨areaIndex (0,5,8),true,(5941/62500)⟩⟩, .regular ⟨.polynomial 42,[43, 21, 136, 121, 42],⟨areaIndex (1,5,8),true,(2311/15625)⟩⟩,
   .regular ⟨.polynomial 43,[128, 112, 122, 17, 38],⟨areaIndex (3,5,8),true,(209319/1000000)⟩⟩, .regular ⟨.polynomial 12,[123, 17, 14, 113, 39],⟨areaIndex (5,8,9),true,(172271/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[15, 34, 5, 0, 33],⟨areaIndex (5,7,9),true,(7213/40000)⟩⟩, .regular ⟨.polynomial 15,[50, 148, 115, 151, 125, 60, 102],⟨areaIndex (2,7,8),true,(149039/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[141, 143, 120, 23, 139, 12, 89],⟨areaIndex (0,3,7),true,(204153/1000000)⟩⟩, .regular ⟨.polynomial 45,[135, 7, 144, 49, 16, 52, 85],⟨areaIndex (0,1,7),true,(109417/500000)⟩⟩,
   .regular ⟨.polynomial 46,[151, 19, 48, 8, 21, 128, 49],⟨areaIndex (0,8,9),true,(12039/100000)⟩⟩, .regular ⟨.polynomial 18,[17, 119, 151, 24, 152, 35, 47],⟨areaIndex (3,4,8),true,(77167/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(77167/500000)⟩, ⟨areaIndex (0,8,9),true,(12039/100000)⟩, ⟨areaIndex (0,1,7),true,(109417/500000)⟩,
   ⟨areaIndex (0,3,7),true,(204153/1000000)⟩, ⟨areaIndex (2,7,8),true,(149039/1000000)⟩, ⟨areaIndex (5,7,9),true,(7213/40000)⟩,
   ⟨areaIndex (5,8,9),true,(172271/1000000)⟩, ⟨areaIndex (3,5,8),true,(209319/1000000)⟩, ⟨areaIndex (1,5,8),true,(2311/15625)⟩,
   ⟨areaIndex (0,5,8),true,(5941/62500)⟩, ⟨areaIndex (0,2,5),true,(37309/200000)⟩, ⟨areaIndex (2,7,9),true,(105397/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 20,[146, 147, 18, 138, 20, 123, 116],⟨areaIndex (4,7,9),true,(27003/200000)⟩⟩, .regular ⟨.polynomial 21,[14, 153, 142],⟨areaIndex (0,1,4),true,(156057/500000)⟩⟩,
   .regular ⟨.polynomial 47,[4, 149, 140],⟨areaIndex (0,1,9),true,(202417/500000)⟩⟩, .regular ⟨.polynomial 22,[156, 155, 3],⟨areaIndex (0,3,4),true,(170167/500000)⟩⟩,
   .regular ⟨.polynomial 23,[157, 13, 11],⟨areaIndex (0,3,5),true,(3179/8000)⟩⟩, .regular ⟨.polynomial 48,[157, 6, 43],⟨areaIndex (0,4,9),true,(97171/250000)⟩⟩,
   .regular ⟨.polynomial 49,[15, 43, 126],⟨areaIndex (0,5,7),true,(301179/1000000)⟩⟩, .regular ⟨.polynomial 25,[19, 151, 142],⟨areaIndex (1,2,3),true,(65763/200000)⟩⟩,
   .regular ⟨.polynomial 50,[153, 152, 40],⟨areaIndex (1,5,7),true,(407019/1000000)⟩⟩, .regular ⟨.polynomial 51,[150, 17, 38],⟨areaIndex (1,4,5),true,(21599/62500)⟩⟩,
   .regular ⟨.polynomial 26,[140, 14, 130],⟨areaIndex (2,5,7),true,(335039/1000000)⟩⟩, .regular ⟨.polynomial 27,[15, 22, 51],⟨areaIndex (2,8,9),true,(7149/20000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(7149/20000)⟩, ⟨areaIndex (2,5,7),true,(335039/1000000)⟩, ⟨areaIndex (1,4,5),true,(21599/62500)⟩,
   ⟨areaIndex (1,5,7),true,(407019/1000000)⟩, ⟨areaIndex (1,2,3),true,(65763/200000)⟩, ⟨areaIndex (0,5,7),true,(301179/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(97171/250000)⟩, ⟨areaIndex (0,3,5),true,(3179/8000)⟩, ⟨areaIndex (0,3,4),true,(170167/500000)⟩,
   ⟨areaIndex (0,1,9),true,(202417/500000)⟩, ⟨areaIndex (0,1,4),true,(156057/500000)⟩, ⟨areaIndex (4,7,9),true,(27003/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 29,[4],⟨areaIndex (1,2,5),true,(65763/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[128, 154, 165, 26, 36, 156, 138],⟨areaIndex (3,8,9),true,(142351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[127, 152, 161, 16, 24, 1, 102],⟨areaIndex (2,5,7),false,(92113/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[124, 26, 162, 50, 11, 29, 140],⟨areaIndex (3,4,7),true,(89329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[125, 27, 163, 51, 11, 152, 140],⟨areaIndex (3,5,7),true,(301327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, false⟩,[125, 17, 169, 170, 177, 15],⟨areaIndex (0,1,8),true,(31543/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[125, 25, 27, 171, 20, 162, 9],⟨areaIndex (1,7,8),true,(176477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[126, 26, 28, 172, 16, 162, 41],⟨areaIndex (1,8,9),true,(37783/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[127, 27, 29, 173, 167, 143, 25],⟨areaIndex (7,8,9),true,(21041/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[126, 59, 22, 173, 130, 111],⟨areaIndex (2,8,9),false,(502033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,0,1, true⟩,[70, 142, 59, 31, 136, 104],⟨areaIndex (0,1,8),false,(72791/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[71, 143, 60, 32, 17, 144, 22],⟨areaIndex (4,8,9),true,(185811/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(185811/1000000)⟩, ⟨areaIndex (0,1,8),false,(72791/250000)⟩, ⟨areaIndex (2,8,9),false,(502033/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(21041/200000)⟩, ⟨areaIndex (1,8,9),true,(37783/100000)⟩, ⟨areaIndex (1,7,8),true,(176477/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(31543/250000)⟩, ⟨areaIndex (3,5,7),true,(301327/1000000)⟩, ⟨areaIndex (3,4,7),true,(89329/500000)⟩,
   ⟨areaIndex (2,5,7),false,(92113/200000)⟩, ⟨areaIndex (3,8,9),true,(142351/1000000)⟩, ⟨areaIndex (1,2,5),true,(65763/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[126, 159, 168, 36, 6, 100, 177],⟨areaIndex (0,7,8),true,(3541/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[127, 160, 169, 37, 15, 158, 152],⟨areaIndex (4,5,7),true,(7409/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[77, 9, 15, 161, 18, 13],⟨areaIndex (1,2,7),true,(155177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[78, 10, 16, 162, 161, 48],⟨areaIndex (2,7,9),true,(53211/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[13, 148, 32, 158, 38, 21],⟨areaIndex (0,5,8),true,(24621/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,3, true⟩,[14, 149, 33, 159, 21, 126, 173],⟨areaIndex (1,3,8),false,(62903/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[15, 150, 34, 160, 44, 157, 14],⟨areaIndex (3,4,8),true,(16367/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[16, 151, 35, 161, 167, 14],⟨areaIndex (3,5,8),true,(216599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[17, 152, 36, 162, 165, 6],⟨areaIndex (4,5,8),true,(54493/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[18, 153, 37, 163, 54, 38],⟨areaIndex (5,8,9),true,(89169/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[122, 39, 6, 23, 195, 192, 31],⟨areaIndex (0,1,7),true,(226121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[123, 1, 23, 165, 196, 193, 32],⟨areaIndex (0,1,8),true,(129951/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(129951/1000000)⟩, ⟨areaIndex (0,1,7),true,(226121/1000000)⟩, ⟨areaIndex (5,8,9),true,(89169/500000)⟩,
   ⟨areaIndex (4,5,8),true,(54493/500000)⟩, ⟨areaIndex (3,5,8),true,(216599/1000000)⟩, ⟨areaIndex (3,4,8),true,(16367/100000)⟩,
   ⟨areaIndex (1,3,8),false,(62903/125000)⟩, ⟨areaIndex (0,5,8),true,(24621/250000)⟩, ⟨areaIndex (2,7,9),true,(53211/500000)⟩,
   ⟨areaIndex (1,2,7),true,(155177/1000000)⟩, ⟨areaIndex (4,5,7),true,(7409/40000)⟩, ⟨areaIndex (0,7,8),true,(3541/31250)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[14, 15, 8, 40, 172, 4, 160],⟨areaIndex (3,5,7),true,(302603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[15, 16, 9, 41, 58, 3],⟨areaIndex (5,7,9),true,(37019/200000)⟩⟩,
   .regular ⟨.polynomial 33,[158, 17],⟨areaIndex (2,5,9),true,(141011/200000)⟩⟩, .regular ⟨.polynomial 34,[3, 191, 180],⟨areaIndex (0,1,4),true,(315951/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[5, 187, 178],⟨areaIndex (0,1,9),true,(412121/1000000)⟩⟩, .regular ⟨.polynomial 2,[194, 193, 10],⟨areaIndex (0,3,4),true,(34967/100000)⟩⟩,
   .regular ⟨.polynomial 35,[195, 13, 10],⟨areaIndex (0,3,5),true,(408083/1000000)⟩⟩, .regular ⟨.polynomial 52,[195, 44, 19],⟨areaIndex (0,4,9),true,(399201/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[15, 19, 164],⟨areaIndex (0,5,7),true,(76199/250000)⟩⟩, .regular ⟨.polynomial 53,[16, 46, 11],⟨areaIndex (0,5,9),true,(99303/250000)⟩⟩,
   .regular ⟨.polynomial 37,[19, 190, 181],⟨areaIndex (1,2,3),true,(341177/1000000)⟩⟩, .regular ⟨.polynomial 38,[182, 179, 31],⟨areaIndex (2,3,4),true,(182329/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(182329/500000)⟩, ⟨areaIndex (1,2,3),true,(341177/1000000)⟩, ⟨areaIndex (0,5,9),true,(99303/250000)⟩,
   ⟨areaIndex (0,5,7),true,(76199/250000)⟩, ⟨areaIndex (0,4,9),true,(399201/1000000)⟩, ⟨areaIndex (0,3,5),true,(408083/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(34967/100000)⟩, ⟨areaIndex (0,1,9),true,(412121/1000000)⟩, ⟨areaIndex (0,1,4),true,(315951/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(141011/200000)⟩, ⟨areaIndex (5,7,9),true,(37019/200000)⟩, ⟨areaIndex (3,5,7),true,(302603/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 39,[1, 37, 35, 183, 99],⟨areaIndex (1,2,7),true,(159743/1000000)⟩⟩, .regular ⟨.polynomial 8,[184, 10, 183, 38, 100],⟨areaIndex (2,7,9),true,(53323/500000)⟩⟩,
   .regular ⟨.polynomial 40,[208, 186, 7, 37, 147],⟨areaIndex (0,2,5),true,(20863/100000)⟩⟩, .regular ⟨.polynomial 41,[0, 171, 6, 181, 36],⟨areaIndex (0,5,8),true,(51837/500000)⟩⟩,
   .regular ⟨.polynomial 42,[39, 20, 197, 182, 103],⟨areaIndex (1,5,8),true,(160857/1000000)⟩⟩, .regular ⟨.polynomial 43,[189, 173, 183, 16, 38],⟨areaIndex (3,5,8),true,(27107/125000)⟩⟩,
   .regular ⟨.polynomial 12,[184, 16, 15, 174, 39],⟨areaIndex (5,8,9),true,(5617/31250)⟩⟩, .regular ⟨.polynomial 14,[14, 180, 11, 198, 149],⟨areaIndex (0,3,9),true,(97321/500000)⟩⟩,
   .regular ⟨.polynomial 44,[17, 35, 6, 1, 34],⟨areaIndex (5,7,9),true,(46483/250000)⟩⟩, .regular ⟨.polynomial 15,[46, 210, 177, 213, 187, 60, 164],⟨areaIndex (2,7,8),true,(37963/250000)⟩⟩,
   .regular ⟨.polynomial 16,[203, 205, 182, 23, 201, 13, 151],⟨areaIndex (0,3,7),true,(26133/125000)⟩⟩, .regular ⟨.polynomial 45,[197, 8, 206, 46, 18, 48, 147],⟨areaIndex (0,1,7),true,(239621/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(239621/1000000)⟩, ⟨areaIndex (0,3,7),true,(26133/125000)⟩, ⟨areaIndex (2,7,8),true,(37963/250000)⟩,
   ⟨areaIndex (5,7,9),true,(46483/250000)⟩, ⟨areaIndex (0,3,9),true,(97321/500000)⟩, ⟨areaIndex (5,8,9),true,(5617/31250)⟩,
   ⟨areaIndex (3,5,8),true,(27107/125000)⟩, ⟨areaIndex (1,5,8),true,(160857/1000000)⟩, ⟨areaIndex (0,5,8),true,(51837/500000)⟩,
   ⟨areaIndex (0,2,5),true,(20863/100000)⟩, ⟨areaIndex (2,7,9),true,(53323/500000)⟩, ⟨areaIndex (1,2,7),true,(159743/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 46,[213, 21, 46, 9, 4, 190, 111],⟨areaIndex (0,8,9),true,(24999/200000)⟩⟩, .regular ⟨.polynomial 54,[219, 11, 15, 12, 20, 50, 154],⟨areaIndex (0,2,7),true,(7017/31250)⟩⟩,
   .regular ⟨.polynomial 55,[15, 29, 198, 203, 49, 31, 159],⟨areaIndex (2,4,8),true,(82439/500000)⟩⟩, .regular ⟨.polynomial 20,[209, 210, 21, 201, 23, 186, 179],⟨areaIndex (4,7,9),true,(34209/250000)⟩⟩,
   .regular ⟨.polynomial 56,[41, 217, 34],⟨areaIndex (0,1,3),false,(175347/250000)⟩⟩, .regular ⟨.polynomial 47,[5, 212, 203],⟨areaIndex (0,1,9),true,(425621/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[142, 218, 3],⟨areaIndex (0,2,4),true,(215467/500000)⟩⟩, .regular ⟨.polynomial 23,[220, 15, 13],⟨areaIndex (0,3,5),true,(41353/100000)⟩⟩,
   .regular ⟨.polynomial 48,[220, 7, 44],⟨areaIndex (0,4,9),true,(201903/500000)⟩⟩, .regular ⟨.polynomial 49,[17, 44, 189],⟨areaIndex (0,5,7),true,(154993/500000)⟩⟩,
   .regular ⟨.polynomial 25,[21, 214, 205],⟨areaIndex (1,2,3),true,(345743/1000000)⟩⟩, .regular ⟨.polynomial 51,[212, 18, 38],⟨areaIndex (1,4,5),true,(362843/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(362843/1000000)⟩, ⟨areaIndex (1,2,3),true,(345743/1000000)⟩, ⟨areaIndex (0,5,7),true,(154993/500000)⟩,
   ⟨areaIndex (0,4,9),true,(201903/500000)⟩, ⟨areaIndex (0,3,5),true,(41353/100000)⟩, ⟨areaIndex (0,2,4),true,(215467/500000)⟩,
   ⟨areaIndex (0,1,9),true,(425621/1000000)⟩, ⟨areaIndex (0,1,3),false,(175347/250000)⟩, ⟨areaIndex (4,7,9),true,(34209/250000)⟩,
   ⟨areaIndex (2,4,8),true,(82439/500000)⟩, ⟨areaIndex (0,2,7),true,(7017/31250)⟩, ⟨areaIndex (0,8,9),true,(24999/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 58,[19, 53, 192],⟨areaIndex (1,5,7),true,(215167/500000)⟩⟩, .regular ⟨.polynomial 59,[20, 53, 18],⟨areaIndex (1,5,9),true,(718431/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[11, 204, 41],⟨areaIndex (2,4,5),true,(22929/62500)⟩⟩, .regular ⟨.polynomial 26,[205, 17, 195],⟨areaIndex (2,5,7),true,(84463/250000)⟩⟩,
   .regular ⟨.polynomial 27,[18, 26, 55],⟨areaIndex (2,8,9),true,(363703/1000000)⟩⟩, .regular ⟨.polynomial 29,[6],⟨areaIndex (1,2,5),true,(345743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[193, 219, 230, 42, 22, 221, 203],⟨areaIndex (3,8,9),true,(1147/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[192, 217, 226, 19, 28, 1, 167],⟨areaIndex (2,5,7),false,(227249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[189, 30, 227, 18, 38, 32, 205],⟨areaIndex (3,4,7),true,(91009/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[190, 31, 228, 19, 13, 217, 205],⟨areaIndex (3,5,7),true,(304733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,2, false⟩,[190, 51, 234, 235, 238, 15],⟨areaIndex (0,2,8),true,(10951/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[190, 29, 31, 236, 23, 227, 10],⟨areaIndex (1,7,8),true,(5873/31250)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(5873/31250)⟩, ⟨areaIndex (0,2,8),true,(10951/62500)⟩, ⟨areaIndex (3,5,7),true,(304733/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(91009/500000)⟩, ⟨areaIndex (2,5,7),false,(227249/500000)⟩, ⟨areaIndex (3,8,9),true,(1147/8000)⟩,
   ⟨areaIndex (1,2,5),true,(345743/1000000)⟩, ⟨areaIndex (2,8,9),true,(363703/1000000)⟩, ⟨areaIndex (2,5,7),true,(84463/250000)⟩,
   ⟨areaIndex (2,4,5),true,(22929/62500)⟩, ⟨areaIndex (1,5,9),true,(718431/1000000)⟩, ⟨areaIndex (1,5,7),true,(215167/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[191, 30, 32, 237, 18, 227, 10],⟨areaIndex (1,8,9),true,(194103/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[192, 31, 33, 238, 232, 208, 28],⟨areaIndex (7,8,9),true,(105989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[191, 62, 25, 238, 195, 176],⟨areaIndex (2,8,9),false,(250969/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,0,1, true⟩,[135, 207, 62, 35, 201, 169],⟨areaIndex (0,1,8),false,(72773/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[136, 208, 63, 36, 19, 209, 24],⟨areaIndex (4,8,9),true,(189727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[191, 224, 233, 40, 53, 6, 242],⟨areaIndex (0,7,8),true,(114377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[192, 225, 234, 41, 18, 15, 217],⟨areaIndex (4,5,7),true,(190537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[142, 9, 15, 226, 20, 13],⟨areaIndex (1,2,7),true,(82119/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[143, 10, 16, 227, 226, 53],⟨areaIndex (2,7,9),true,(21387/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[13, 213, 35, 223, 42, 23],⟨areaIndex (0,5,8),true,(106119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,3, true⟩,[14, 214, 36, 224, 23, 191, 238],⟨areaIndex (1,3,8),false,(493303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[15, 215, 37, 225, 47, 222, 14],⟨areaIndex (3,4,8),true,(83401/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(83401/500000)⟩, ⟨areaIndex (1,3,8),false,(493303/1000000)⟩, ⟨areaIndex (0,5,8),true,(106119/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(21387/200000)⟩, ⟨areaIndex (1,2,7),true,(82119/500000)⟩, ⟨areaIndex (4,5,7),true,(190537/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(114377/1000000)⟩, ⟨areaIndex (4,8,9),true,(189727/1000000)⟩, ⟨areaIndex (0,1,8),false,(72773/250000)⟩,
   ⟨areaIndex (2,8,9),false,(250969/500000)⟩, ⟨areaIndex (7,8,9),true,(105989/1000000)⟩, ⟨areaIndex (1,8,9),true,(194103/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[16, 216, 38, 226, 232, 14],⟨areaIndex (3,5,8),true,(220187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[17, 217, 39, 227, 22, 6],⟨areaIndex (4,5,8),true,(14257/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[18, 218, 40, 228, 59, 41],⟨areaIndex (5,8,9),true,(91157/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[187, 0, 22, 229, 260, 257, 33],⟨areaIndex (0,1,8),true,(26483/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[188, 1, 23, 230, 22, 26],⟨areaIndex (1,5,8),true,(165449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[14, 15, 8, 43, 62, 2],⟨areaIndex (5,7,9),true,(4693/25000)⟩⟩,
   .regular ⟨.polynomial 33,[222, 16],⟨areaIndex (2,5,9),true,(705839/1000000)⟩⟩, .regular ⟨.polynomial 34,[3, 255, 244],⟨areaIndex (0,1,4),true,(63683/200000)⟩⟩,
   .regular ⟨.polynomial 61,[21, 256, 41],⟨areaIndex (0,2,4),true,(216547/500000)⟩⟩, .regular ⟨.polynomial 2,[258, 257, 9],⟨areaIndex (0,3,4),true,(176401/500000)⟩⟩,
   .regular ⟨.polynomial 52,[258, 45, 17],⟨areaIndex (0,4,9),true,(203861/500000)⟩⟩, .regular ⟨.polynomial 36,[13, 17, 227],⟨areaIndex (0,5,7),true,(39187/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(39187/125000)⟩, ⟨areaIndex (0,4,9),true,(203861/500000)⟩, ⟨areaIndex (0,3,4),true,(176401/500000)⟩,
   ⟨areaIndex (0,2,4),true,(216547/500000)⟩, ⟨areaIndex (0,1,4),true,(63683/200000)⟩, ⟨areaIndex (2,5,9),true,(705839/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(4693/25000)⟩, ⟨areaIndex (1,5,8),true,(165449/1000000)⟩, ⟨areaIndex (0,1,8),true,(26483/200000)⟩,
   ⟨areaIndex (5,8,9),true,(91157/500000)⟩, ⟨areaIndex (4,5,8),true,(14257/125000)⟩, ⟨areaIndex (3,5,8),true,(220187/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 53,[14, 47, 9],⟨areaIndex (0,5,9),true,(103357/250000)⟩⟩, .regular ⟨.polynomial 37,[17, 253, 244],⟨areaIndex (1,2,3),true,(175119/500000)⟩⟩,
   .regular ⟨.polynomial 62,[9, 25, 11],⟨areaIndex (1,5,9),true,(735969/1000000)⟩⟩, .regular ⟨.polynomial 38,[246, 243, 30],⟨areaIndex (2,3,4),true,(184009/500000)⟩⟩,
   .regular ⟨.polynomial 63,[49, 242, 14],⟨areaIndex (2,4,5),true,(185967/500000)⟩⟩, .regular ⟨.polynomial 5,[269, 265, 8, 266, 221],⟨areaIndex (0,2,8),true,(175603/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 38, 36, 249, 165],⟨areaIndex (1,2,7),true,(20739/125000)⟩⟩, .regular ⟨.polynomial 8,[250, 12, 249, 39, 166],⟨areaIndex (2,7,9),true,(21403/200000)⟩⟩,
   .regular ⟨.polynomial 64,[274, 13, 7, 38, 209],⟨areaIndex (0,2,5),true,(221503/1000000)⟩⟩, .regular ⟨.polynomial 41,[0, 237, 9, 247, 37],⟨areaIndex (0,5,8),true,(3421/31250)⟩⟩,
   .regular ⟨.polynomial 65,[40, 19, 7, 248, 206],⟨areaIndex (1,5,8),true,(167527/1000000)⟩⟩, .regular ⟨.polynomial 66,[6, 239, 249, 28, 39],⟨areaIndex (4,5,8),true,(115093/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(115093/1000000)⟩, ⟨areaIndex (1,5,8),true,(167527/1000000)⟩, ⟨areaIndex (0,5,8),true,(3421/31250)⟩,
   ⟨areaIndex (0,2,5),true,(221503/1000000)⟩, ⟨areaIndex (2,7,9),true,(21403/200000)⟩, ⟨areaIndex (1,2,7),true,(20739/125000)⟩,
   ⟨areaIndex (0,2,8),true,(175603/1000000)⟩, ⟨areaIndex (2,4,5),true,(185967/500000)⟩, ⟨areaIndex (2,3,4),true,(184009/500000)⟩,
   ⟨areaIndex (1,5,9),true,(735969/1000000)⟩, ⟨areaIndex (1,2,3),true,(175119/500000)⟩, ⟨areaIndex (0,5,9),true,(103357/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 12,[250, 18, 17, 240, 40],⟨areaIndex (5,8,9),true,(182841/1000000)⟩⟩, .regular ⟨.polynomial 14,[55, 246, 14, 264, 215],⟨areaIndex (0,3,9),true,(39873/200000)⟩⟩,
   .regular ⟨.polynomial 44,[19, 36, 6, 1, 35],⟨areaIndex (5,7,9),true,(188027/1000000)⟩⟩, .regular ⟨.polynomial 15,[47, 276, 243, 279, 253, 64, 230],⟨areaIndex (2,7,8),true,(38233/250000)⟩⟩,
   .regular ⟨.polynomial 16,[269, 271, 248, 64, 267, 16, 217],⟨areaIndex (0,3,7),true,(213997/1000000)⟩⟩, .regular ⟨.polynomial 45,[263, 8, 272, 47, 59, 49, 213],⟨areaIndex (0,1,7),true,(250441/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[279, 23, 47, 9, 4, 256, 177],⟨areaIndex (0,8,9),true,(12783/100000)⟩⟩, .regular ⟨.polynomial 54,[285, 11, 18, 12, 61, 51, 220],⟨areaIndex (0,2,7),true,(118057/500000)⟩⟩,
   .regular ⟨.polynomial 55,[18, 8, 264, 269, 50, 32, 225],⟨areaIndex (2,4,8),true,(3439/20000)⟩⟩, .regular ⟨.polynomial 20,[275, 276, 23, 267, 25, 252, 64],⟨areaIndex (4,7,9),true,(138011/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[42, 283, 35],⟨areaIndex (0,1,3),false,(138279/200000)⟩⟩, .regular ⟨.polynomial 47,[5, 278, 269],⟨areaIndex (0,1,9),true,(436441/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(436441/1000000)⟩, ⟨areaIndex (0,1,3),false,(138279/200000)⟩, ⟨areaIndex (4,7,9),true,(138011/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(3439/20000)⟩, ⟨areaIndex (0,2,7),true,(118057/500000)⟩, ⟨areaIndex (0,8,9),true,(12783/100000)⟩,
   ⟨areaIndex (0,1,7),true,(250441/1000000)⟩, ⟨areaIndex (0,3,7),true,(213997/1000000)⟩, ⟨areaIndex (2,7,8),true,(38233/250000)⟩,
   ⟨areaIndex (5,7,9),true,(188027/1000000)⟩, ⟨areaIndex (0,3,9),true,(39873/200000)⟩, ⟨areaIndex (5,8,9),true,(182841/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 57,[18, 284, 3],⟨areaIndex (0,2,4),true,(440553/1000000)⟩⟩, .regular ⟨.polynomial 23,[286, 15, 36],⟨areaIndex (0,3,5),true,(422659/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[286, 7, 45],⟨areaIndex (0,4,9),true,(410557/1000000)⟩⟩, .regular ⟨.polynomial 49,[17, 45, 255],⟨areaIndex (0,5,7),true,(316849/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[21, 280, 271],⟨areaIndex (1,2,3),true,(43989/125000)⟩⟩, .regular ⟨.polynomial 51,[278, 18, 17],⟨areaIndex (1,4,5),true,(18781/50000)⟩⟩,
   .regular ⟨.polynomial 58,[19, 54, 258],⟨areaIndex (1,5,7),true,(448463/1000000)⟩⟩, .regular ⟨.polynomial 59,[20, 54, 18],⟨areaIndex (1,5,9),true,(369287/500000)⟩⟩,
   .regular ⟨.polynomial 60,[11, 270, 20],⟨areaIndex (2,4,5),true,(380043/1000000)⟩⟩, .regular ⟨.polynomial 26,[271, 17, 261],⟨areaIndex (2,5,7),true,(84733/250000)⟩⟩,
   .regular ⟨.polynomial 27,[18, 26, 56],⟨areaIndex (2,8,9),true,(22871/62500)⟩⟩, .regular ⟨.polynomial 29,[6],⟨areaIndex (1,2,5),true,(43989/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(43989/125000)⟩, ⟨areaIndex (2,8,9),true,(22871/62500)⟩, ⟨areaIndex (2,5,7),true,(84733/250000)⟩,
   ⟨areaIndex (2,4,5),true,(380043/1000000)⟩, ⟨areaIndex (1,5,9),true,(369287/500000)⟩, ⟨areaIndex (1,5,7),true,(448463/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(18781/50000)⟩, ⟨areaIndex (1,2,3),true,(43989/125000)⟩, ⟨areaIndex (0,5,7),true,(316849/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(410557/1000000)⟩, ⟨areaIndex (0,3,5),true,(422659/1000000)⟩, ⟨areaIndex (0,2,4),true,(440553/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[259, 285, 296, 44, 22, 287, 269],⟨areaIndex (3,8,9),true,(72101/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[258, 283, 292, 19, 28, 1, 233],⟨areaIndex (2,5,7),false,(451537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[255, 30, 293, 18, 40, 34, 271],⟨areaIndex (3,4,7),true,(91637/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[256, 31, 294, 19, 13, 283, 271],⟨areaIndex (3,5,7),true,(306541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,2, false⟩,[256, 52, 300, 301, 304, 15],⟨areaIndex (0,2,8),true,(176939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[256, 52, 31, 302, 23, 293, 10],⟨areaIndex (1,7,8),true,(6087/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[257, 53, 32, 303, 18, 293, 10],⟨areaIndex (1,8,9),true,(49417/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[258, 54, 33, 304, 298, 274, 28],⟨areaIndex (7,8,9),true,(53141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[257, 63, 25, 304, 261, 242],⟨areaIndex (2,8,9),false,(12547/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,0,1, true⟩,[201, 273, 63, 35, 267, 235],⟨areaIndex (0,1,8),false,(145343/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[202, 274, 64, 36, 19, 275, 24],⟨areaIndex (4,8,9),true,(23963/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[257, 290, 299, 40, 55, 6, 308],⟨areaIndex (0,7,8),true,(14391/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(14391/125000)⟩, ⟨areaIndex (4,8,9),true,(23963/125000)⟩, ⟨areaIndex (0,1,8),false,(145343/500000)⟩,
   ⟨areaIndex (2,8,9),false,(12547/25000)⟩, ⟨areaIndex (7,8,9),true,(53141/500000)⟩, ⟨areaIndex (1,8,9),true,(49417/125000)⟩,
   ⟨areaIndex (1,7,8),true,(6087/31250)⟩, ⟨areaIndex (0,2,8),true,(176939/1000000)⟩, ⟨areaIndex (3,5,7),true,(306541/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(91637/500000)⟩, ⟨areaIndex (2,5,7),false,(451537/1000000)⟩, ⟨areaIndex (3,8,9),true,(72101/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[258, 291, 300, 41, 18, 15, 283],⟨areaIndex (4,5,7),true,(195193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[208, 9, 15, 292, 20, 13],⟨areaIndex (1,2,7),true,(167587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[209, 10, 16, 293, 292, 55],⟨areaIndex (2,7,9),true,(53563/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[13, 279, 35, 289, 42, 23],⟨areaIndex (0,5,8),true,(693/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,3, true⟩,[14, 280, 36, 290, 23, 257, 304],⟨areaIndex (1,3,8),false,(244397/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[15, 281, 37, 291, 49, 288, 14],⟨areaIndex (3,4,8),true,(42059/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[16, 282, 38, 292, 298, 14],⟨areaIndex (3,5,8),true,(222003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[17, 283, 39, 293, 22, 6],⟨areaIndex (4,5,8),true,(118477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[18, 284, 40, 294, 61, 41],⟨areaIndex (5,8,9),true,(184103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[253, 0, 22, 295, 326, 323, 33],⟨areaIndex (0,1,8),true,(133697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[254, 1, 23, 296, 22, 26],⟨areaIndex (1,5,8),true,(170071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[14, 15, 8, 43, 64, 2],⟨areaIndex (5,7,9),true,(18877/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(18877/100000)⟩, ⟨areaIndex (1,5,8),true,(170071/1000000)⟩, ⟨areaIndex (0,1,8),true,(133697/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(184103/1000000)⟩, ⟨areaIndex (4,5,8),true,(118477/1000000)⟩, ⟨areaIndex (3,5,8),true,(222003/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(42059/250000)⟩, ⟨areaIndex (1,3,8),false,(244397/500000)⟩, ⟨areaIndex (0,5,8),true,(693/6250)⟩,
   ⟨areaIndex (2,7,9),true,(53563/500000)⟩, ⟨areaIndex (1,2,7),true,(167587/1000000)⟩, ⟨areaIndex (4,5,7),true,(195193/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 33,[288, 16],⟨areaIndex (2,5,9),true,(176533/250000)⟩⟩, .regular ⟨.polynomial 34,[3, 321, 310],⟨areaIndex (0,1,4),true,(319697/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[323, 322, 8],⟨areaIndex (0,3,4),true,(88559/250000)⟩⟩, .regular ⟨.polynomial 52,[323, 44, 16],⟨areaIndex (0,4,9),true,(206267/500000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 16, 292],⟨areaIndex (0,5,7),true,(9969/31250)⟩⟩, .regular ⟨.polynomial 53,[13, 46, 8],⟨areaIndex (0,5,9),true,(422813/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[16, 318, 309],⟨areaIndex (1,2,3),true,(353587/1000000)⟩⟩, .regular ⟨.polynomial 62,[8, 24, 10],⟨areaIndex (1,5,9),true,(74951/100000)⟩⟩,
   .regular ⟨.polynomial 38,[311, 308, 29],⟨areaIndex (2,3,4),true,(184637/500000)⟩⟩, .regular ⟨.polynomial 63,[48, 307, 13],⟨areaIndex (2,4,5),true,(383427/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[3, 36, 34, 313, 229],⟨areaIndex (1,2,7),true,(168213/1000000)⟩⟩, .regular ⟨.polynomial 8,[314, 10, 313, 37, 230],⟨areaIndex (2,7,9),true,(26789/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(26789/250000)⟩, ⟨areaIndex (1,2,7),true,(168213/1000000)⟩, ⟨areaIndex (2,4,5),true,(383427/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(184637/500000)⟩, ⟨areaIndex (1,5,9),true,(74951/100000)⟩, ⟨areaIndex (1,2,3),true,(353587/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(422813/1000000)⟩, ⟨areaIndex (0,5,7),true,(9969/31250)⟩, ⟨areaIndex (0,4,9),true,(206267/500000)⟩,
   ⟨areaIndex (0,3,4),true,(88559/250000)⟩, ⟨areaIndex (0,1,4),true,(319697/1000000)⟩, ⟨areaIndex (2,5,9),true,(176533/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 64,[338, 11, 6, 36, 273],⟨areaIndex (0,2,5),true,(227747/1000000)⟩⟩, .regular ⟨.polynomial 41,[0, 301, 8, 311, 35],⟨areaIndex (0,5,8),true,(112611/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[38, 17, 6, 312, 270],⟨areaIndex (1,5,8),true,(171367/1000000)⟩⟩, .regular ⟨.polynomial 66,[5, 303, 313, 26, 37],⟨areaIndex (4,5,8),true,(59587/500000)⟩⟩,
   .regular ⟨.polynomial 12,[314, 16, 15, 304, 38],⟨areaIndex (5,8,9),true,(46079/250000)⟩⟩, .regular ⟨.polynomial 14,[53, 310, 13, 328, 279],⟨areaIndex (0,3,9),true,(202419/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[17, 34, 6, 1, 33],⟨areaIndex (5,7,9),true,(188889/1000000)⟩⟩, .regular ⟨.polynomial 15,[45, 340, 307, 343, 317, 62, 294],⟨areaIndex (2,7,8),true,(38443/250000)⟩⟩,
   .regular ⟨.polynomial 16,[333, 335, 312, 62, 331, 15, 281],⟨areaIndex (0,3,7),true,(108759/500000)⟩⟩, .regular ⟨.polynomial 67,[14, 7, 325, 23, 45, 342, 286],⟨areaIndex (0,2,8),true,(2781/15625)⟩⟩,
   .regular ⟨.polynomial 45,[328, 9, 337, 46, 58, 48, 278],⟨areaIndex (0,1,7),true,(25717/100000)⟩⟩, .regular ⟨.polynomial 46,[344, 22, 46, 10, 5, 321, 242],⟨areaIndex (0,8,9),true,(16171/125000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(16171/125000)⟩, ⟨areaIndex (0,1,7),true,(25717/100000)⟩, ⟨areaIndex (0,2,8),true,(2781/15625)⟩,
   ⟨areaIndex (0,3,7),true,(108759/500000)⟩, ⟨areaIndex (2,7,8),true,(38443/250000)⟩, ⟨areaIndex (5,7,9),true,(188889/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(202419/1000000)⟩, ⟨areaIndex (5,8,9),true,(46079/250000)⟩, ⟨areaIndex (4,5,8),true,(59587/500000)⟩,
   ⟨areaIndex (1,5,8),true,(171367/1000000)⟩, ⟨areaIndex (0,5,8),true,(112611/1000000)⟩, ⟨areaIndex (0,2,5),true,(227747/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 54,[350, 12, 18, 13, 60, 50, 285],⟨areaIndex (0,2,7),true,(243197/1000000)⟩⟩, .regular ⟨.polynomial 55,[18, 9, 329, 334, 49, 31, 290],⟨areaIndex (2,4,8),true,(43839/250000)⟩⟩,
   .regular ⟨.polynomial 20,[340, 341, 23, 332, 24, 317, 63],⟨areaIndex (4,7,9),true,(140371/1000000)⟩⟩, .regular ⟨.polynomial 56,[41, 348, 34],⟨areaIndex (0,1,3),false,(8581/12500)⟩⟩,
   .regular ⟨.polynomial 47,[5, 343, 334],⟨areaIndex (0,1,9),true,(44317/100000)⟩⟩, .regular ⟨.polynomial 68,[4, 8, 332],⟨areaIndex (0,2,3),true,(110743/200000)⟩⟩,
   .regular ⟨.polynomial 57,[8, 350, 4],⟨areaIndex (0,2,4),true,(22317/50000)⟩⟩, .regular ⟨.polynomial 23,[352, 17, 36],⟨areaIndex (0,3,5),true,(213807/500000)⟩⟩,
   .regular ⟨.polynomial 48,[352, 8, 45],⟨areaIndex (0,4,9),true,(51759/125000)⟩⟩, .regular ⟨.polynomial 49,[19, 45, 321],⟨areaIndex (0,5,7),true,(320739/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[23, 346, 337],⟨areaIndex (1,2,3),true,(354213/1000000)⟩⟩, .regular ⟨.polynomial 51,[344, 20, 19],⟨areaIndex (1,4,5),true,(383541/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(383541/1000000)⟩, ⟨areaIndex (1,2,3),true,(354213/1000000)⟩, ⟨areaIndex (0,5,7),true,(320739/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(51759/125000)⟩, ⟨areaIndex (0,3,5),true,(213807/500000)⟩, ⟨areaIndex (0,2,4),true,(22317/50000)⟩,
   ⟨areaIndex (0,2,3),true,(110743/200000)⟩, ⟨areaIndex (0,1,9),true,(44317/100000)⟩, ⟨areaIndex (0,1,3),false,(8581/12500)⟩,
   ⟨areaIndex (4,7,9),true,(140371/1000000)⟩, ⟨areaIndex (2,4,8),true,(43839/250000)⟩, ⟨areaIndex (0,2,7),true,(243197/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 58,[21, 54, 324],⟨areaIndex (1,5,7),true,(459151/1000000)⟩⟩, .regular ⟨.polynomial 59,[22, 54, 20],⟨areaIndex (1,5,9),true,(751019/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[12, 336, 22],⟨areaIndex (2,4,5),true,(38753/100000)⟩⟩, .regular ⟨.polynomial 26,[337, 19, 327],⟨areaIndex (2,5,7),true,(84943/250000)⟩⟩,
   .regular ⟨.polynomial 27,[20, 28, 56],⟨areaIndex (2,8,9),true,(36721/100000)⟩⟩, .regular ⟨.polynomial 29,[6],⟨areaIndex (1,2,5),true,(354213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[325, 351, 362, 44, 24, 353, 335],⟨areaIndex (3,8,9),true,(144737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[324, 349, 358, 20, 30, 1, 299],⟨areaIndex (2,5,7),false,(14069/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[321, 32, 359, 19, 41, 35, 337],⟨areaIndex (3,4,7),true,(183793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[322, 33, 360, 20, 13, 349, 337],⟨areaIndex (3,5,7),true,(123/400)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,2, false⟩,[322, 52, 366, 367, 16, 15],⟨areaIndex (0,2,8),true,(35827/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[322, 52, 33, 368, 24, 359, 10],⟨areaIndex (1,7,8),true,(198953/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(198953/1000000)⟩, ⟨areaIndex (0,2,8),true,(35827/200000)⟩, ⟨areaIndex (3,5,7),true,(123/400)⟩,
   ⟨areaIndex (3,4,7),true,(183793/1000000)⟩, ⟨areaIndex (2,5,7),false,(14069/31250)⟩, ⟨areaIndex (3,8,9),true,(144737/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(354213/1000000)⟩, ⟨areaIndex (2,8,9),true,(36721/100000)⟩, ⟨areaIndex (2,5,7),true,(84943/250000)⟩,
   ⟨areaIndex (2,4,5),true,(38753/100000)⟩, ⟨areaIndex (1,5,9),true,(751019/1000000)⟩, ⟨areaIndex (1,5,7),true,(459151/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[323, 53, 34, 369, 19, 359, 10],⟨areaIndex (1,8,9),true,(1599/4000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[324, 54, 35, 370, 364, 340, 30],⟨areaIndex (7,8,9),true,(53201/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[323, 63, 26, 370, 327, 308],⟨areaIndex (2,8,9),false,(62731/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,0,1, true⟩,[267, 339, 63, 37, 333, 301],⟨areaIndex (0,1,8),false,(363/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[268, 340, 64, 38, 19, 341, 25],⟨areaIndex (4,8,9),true,(193747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[323, 356, 365, 42, 55, 6, 374],⟨areaIndex (0,7,8),true,(14469/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[324, 357, 366, 43, 18, 15, 349],⟨areaIndex (4,5,7),true,(197957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[274, 9, 15, 358, 20, 13],⟨areaIndex (1,2,7),true,(169011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[275, 10, 16, 359, 358, 55],⟨areaIndex (2,7,9),true,(53621/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[13, 345, 37, 355, 44, 23],⟨areaIndex (0,5,8),true,(113301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,3, true⟩,[14, 346, 38, 356, 23, 323, 370],⟨areaIndex (1,3,8),false,(7607/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[15, 347, 39, 357, 50, 354, 14],⟨areaIndex (3,4,8),true,(6753/40000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(6753/40000)⟩, ⟨areaIndex (1,3,8),false,(7607/15625)⟩, ⟨areaIndex (0,5,8),true,(113301/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(53621/500000)⟩, ⟨areaIndex (1,2,7),true,(169011/1000000)⟩, ⟨areaIndex (4,5,7),true,(197957/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(14469/125000)⟩, ⟨areaIndex (4,8,9),true,(193747/1000000)⟩, ⟨areaIndex (0,1,8),false,(363/1250)⟩,
   ⟨areaIndex (2,8,9),false,(62731/125000)⟩, ⟨areaIndex (7,8,9),true,(53201/500000)⟩, ⟨areaIndex (1,8,9),true,(1599/4000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[16, 348, 40, 358, 364, 14],⟨areaIndex (3,5,8),true,(222857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[17, 349, 41, 359, 22, 6],⟨areaIndex (4,5,8),true,(7559/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[18, 350, 42, 360, 61, 43],⟨areaIndex (5,8,9),true,(36977/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[319, 0, 22, 361, 392, 389, 34],⟨areaIndex (0,1,8),true,(67247/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[320, 1, 23, 362, 22, 26],⟨areaIndex (1,5,8),true,(172439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[14, 15, 8, 45, 64, 2],⟨areaIndex (5,7,9),true,(189223/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[354, 16],⟨areaIndex (2,5,9),true,(176563/250000)⟩⟩, .regular ⟨.polynomial 34,[3, 387, 376],⟨areaIndex (0,1,4),true,(160247/500000)⟩⟩,
   .regular ⟨.polynomial 2,[389, 388, 8],⟨areaIndex (0,3,4),true,(14193/40000)⟩⟩, .regular ⟨.polynomial 52,[389, 45, 16],⟨areaIndex (0,4,9),true,(83223/200000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 16, 358],⟨areaIndex (0,5,7),true,(322053/1000000)⟩⟩, .regular ⟨.polynomial 53,[13, 47, 8],⟨areaIndex (0,5,9),true,(213777/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(213777/500000)⟩, ⟨areaIndex (0,5,7),true,(322053/1000000)⟩, ⟨areaIndex (0,4,9),true,(83223/200000)⟩,
   ⟨areaIndex (0,3,4),true,(14193/40000)⟩, ⟨areaIndex (0,1,4),true,(160247/500000)⟩, ⟨areaIndex (2,5,9),true,(176563/250000)⟩,
   ⟨areaIndex (5,7,9),true,(189223/1000000)⟩, ⟨areaIndex (1,5,8),true,(172439/1000000)⟩, ⟨areaIndex (0,1,8),true,(67247/500000)⟩,
   ⟨areaIndex (5,8,9),true,(36977/200000)⟩, ⟨areaIndex (4,5,8),true,(7559/62500)⟩, ⟨areaIndex (3,5,8),true,(222857/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 37,[16, 384, 375],⟨areaIndex (1,2,3),true,(355011/1000000)⟩⟩, .regular ⟨.polynomial 62,[8, 24, 10],⟨areaIndex (1,5,9),true,(378537/500000)⟩⟩,
   .regular ⟨.polynomial 38,[377, 374, 29],⟨areaIndex (2,3,4),true,(369793/1000000)⟩⟩, .regular ⟨.polynomial 63,[49, 373, 13],⟨areaIndex (2,4,5),true,(3893/10000)⟩⟩,
   .regular ⟨.polynomial 39,[3, 36, 34, 379, 295],⟨areaIndex (1,2,7),true,(16931/100000)⟩⟩, .regular ⟨.polynomial 8,[380, 10, 379, 37, 296],⟨areaIndex (2,7,9),true,(53627/500000)⟩⟩,
   .regular ⟨.polynomial 64,[404, 11, 6, 36, 339],⟨areaIndex (0,2,5),true,(14411/62500)⟩⟩, .regular ⟨.polynomial 41,[0, 367, 8, 377, 35],⟨areaIndex (0,5,8),true,(114157/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[38, 17, 6, 378, 336],⟨areaIndex (1,5,8),true,(43289/250000)⟩⟩, .regular ⟨.polynomial 66,[5, 369, 379, 26, 37],⟨areaIndex (4,5,8),true,(12131/100000)⟩⟩,
   .regular ⟨.polynomial 12,[380, 16, 15, 370, 38],⟨areaIndex (5,8,9),true,(184979/1000000)⟩⟩, .regular ⟨.polynomial 14,[54, 376, 13, 394, 345],⟨areaIndex (0,3,9),true,(51133/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(51133/250000)⟩, ⟨areaIndex (5,8,9),true,(184979/1000000)⟩, ⟨areaIndex (4,5,8),true,(12131/100000)⟩,
   ⟨areaIndex (1,5,8),true,(43289/250000)⟩, ⟨areaIndex (0,5,8),true,(114157/1000000)⟩, ⟨areaIndex (0,2,5),true,(14411/62500)⟩,
   ⟨areaIndex (2,7,9),true,(53627/500000)⟩, ⟨areaIndex (1,2,7),true,(16931/100000)⟩, ⟨areaIndex (2,4,5),true,(3893/10000)⟩,
   ⟨areaIndex (2,3,4),true,(369793/1000000)⟩, ⟨areaIndex (1,5,9),true,(378537/500000)⟩, ⟨areaIndex (1,2,3),true,(355011/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 44,[17, 34, 6, 1, 33],⟨areaIndex (5,7,9),true,(189273/1000000)⟩⟩, .regular ⟨.polynomial 15,[45, 406, 373, 55, 383, 64, 360],⟨areaIndex (2,7,8),true,(77643/500000)⟩⟩,
   .regular ⟨.polynomial 16,[399, 401, 378, 63, 397, 15, 347],⟨areaIndex (0,3,7),true,(43919/200000)⟩⟩, .regular ⟨.polynomial 67,[14, 7, 391, 23, 45, 408, 352],⟨areaIndex (0,2,8),true,(179543/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[394, 9, 403, 46, 59, 48, 344],⟨areaIndex (0,1,7),true,(130579/500000)⟩⟩, .regular ⟨.polynomial 46,[410, 22, 46, 10, 5, 387, 308],⟨areaIndex (0,8,9),true,(65091/500000)⟩⟩,
   .regular ⟨.polynomial 54,[416, 12, 18, 13, 61, 50, 351],⟨areaIndex (0,2,7),true,(247369/1000000)⟩⟩, .regular ⟨.polynomial 55,[18, 9, 395, 400, 49, 31, 356],⟨areaIndex (2,4,8),true,(1769/10000)⟩⟩,
   .regular ⟨.polynomial 20,[406, 407, 23, 398, 24, 383, 64],⟨areaIndex (4,7,9),true,(35391/250000)⟩⟩, .regular ⟨.polynomial 56,[41, 414, 34],⟨areaIndex (0,1,3),false,(85531/125000)⟩⟩,
   .regular ⟨.polynomial 47,[5, 409, 400],⟨areaIndex (0,1,9),true,(223579/500000)⟩⟩, .regular ⟨.polynomial 68,[4, 8, 398],⟨areaIndex (0,2,3),true,(139991/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(139991/250000)⟩, ⟨areaIndex (0,1,9),true,(223579/500000)⟩, ⟨areaIndex (0,1,3),false,(85531/125000)⟩,
   ⟨areaIndex (4,7,9),true,(35391/250000)⟩, ⟨areaIndex (2,4,8),true,(1769/10000)⟩, ⟨areaIndex (0,2,7),true,(247369/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(65091/500000)⟩, ⟨areaIndex (0,1,7),true,(130579/500000)⟩, ⟨areaIndex (0,2,8),true,(179543/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(43919/200000)⟩, ⟨areaIndex (2,7,8),true,(77643/500000)⟩, ⟨areaIndex (5,7,9),true,(189273/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 57,[8, 416, 4],⟨areaIndex (0,2,4),true,(449443/1000000)⟩⟩, .regular ⟨.polynomial 23,[418, 17, 36],⟨areaIndex (0,3,5),true,(215007/500000)⟩⟩,
   .regular ⟨.polynomial 48,[418, 8, 45],⟨areaIndex (0,4,9),true,(416929/1000000)⟩⟩, .regular ⟨.polynomial 49,[19, 45, 387],⟨areaIndex (0,5,7),true,(322909/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[23, 412, 403],⟨areaIndex (1,2,3),true,(35531/100000)⟩⟩, .regular ⟨.polynomial 51,[410, 20, 19],⟨areaIndex (1,4,5),true,(193733/500000)⟩⟩,
   .regular ⟨.polynomial 58,[21, 54, 390],⟨areaIndex (1,5,7),true,(465109/1000000)⟩⟩, .regular ⟨.polynomial 59,[22, 54, 20],⟨areaIndex (1,5,9),true,(151577/200000)⟩⟩,
   .regular ⟨.polynomial 60,[12, 402, 22],⟨areaIndex (2,4,5),true,(39121/100000)⟩⟩, .regular ⟨.polynomial 26,[403, 19, 393],⟨areaIndex (2,5,7),true,(170643/500000)⟩⟩,
   .regular ⟨.polynomial 27,[20, 28, 56],⟨areaIndex (2,8,9),true,(184471/500000)⟩⟩, .regular ⟨.polynomial 29,[6],⟨areaIndex (1,2,5),true,(35531/100000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(35531/100000)⟩, ⟨areaIndex (2,8,9),true,(184471/500000)⟩, ⟨areaIndex (2,5,7),true,(170643/500000)⟩,
   ⟨areaIndex (2,4,5),true,(39121/100000)⟩, ⟨areaIndex (1,5,9),true,(151577/200000)⟩, ⟨areaIndex (1,5,7),true,(465109/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(193733/500000)⟩, ⟨areaIndex (1,2,3),true,(35531/100000)⟩, ⟨areaIndex (0,5,7),true,(322909/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(416929/1000000)⟩, ⟨areaIndex (0,3,5),true,(215007/500000)⟩, ⟨areaIndex (0,2,4),true,(449443/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[391, 417, 428, 44, 24, 419, 401],⟨areaIndex (3,8,9),true,(145107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[390, 415, 424, 20, 30, 1, 365],⟨areaIndex (2,5,7),false,(449597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[387, 32, 425, 19, 41, 35, 403],⟨areaIndex (3,4,7),true,(7361/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[388, 33, 426, 20, 13, 415, 403],⟨areaIndex (3,5,7),true,(307979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,2, false⟩,[388, 52, 432, 433, 16, 15],⟨areaIndex (0,2,8),true,(18081/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[388, 52, 33, 434, 24, 425, 10],⟨areaIndex (1,7,8),true,(50333/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[389, 53, 34, 435, 19, 425, 10],⟨areaIndex (1,8,9),true,(25141/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[390, 54, 35, 436, 430, 406, 30],⟨areaIndex (7,8,9),true,(13307/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[389, 63, 26, 436, 393, 374],⟨areaIndex (2,8,9),false,(501831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,0,1, true⟩,[333, 405, 63, 37, 399, 367],⟨areaIndex (0,1,8),false,(145081/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[334, 406, 64, 38, 19, 407, 25],⟨areaIndex (4,8,9),true,(194983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[389, 422, 431, 42, 55, 6, 440],⟨areaIndex (0,7,8),true,(29049/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(29049/250000)⟩, ⟨areaIndex (4,8,9),true,(194983/1000000)⟩, ⟨areaIndex (0,1,8),false,(145081/500000)⟩,
   ⟨areaIndex (2,8,9),false,(501831/1000000)⟩, ⟨areaIndex (7,8,9),true,(13307/125000)⟩, ⟨areaIndex (1,8,9),true,(25141/62500)⟩,
   ⟨areaIndex (1,7,8),true,(50333/250000)⟩, ⟨areaIndex (0,2,8),true,(18081/100000)⟩, ⟨areaIndex (3,5,7),true,(307979/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(7361/40000)⟩, ⟨areaIndex (2,5,7),false,(449597/1000000)⟩, ⟨areaIndex (3,8,9),true,(145107/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[390, 423, 432, 43, 18, 15, 415],⟨areaIndex (4,5,7),true,(99661/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[340, 9, 15, 424, 20, 13],⟨areaIndex (1,2,7),true,(10633/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[341, 10, 16, 425, 424, 55],⟨areaIndex (2,7,9),true,(10741/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[13, 411, 37, 421, 44, 23],⟨areaIndex (0,5,8),true,(114489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,3, true⟩,[14, 412, 38, 422, 23, 389, 436],⟨areaIndex (1,3,8),false,(242971/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[15, 413, 39, 423, 50, 420, 14],⟨areaIndex (3,4,8),true,(169083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[16, 414, 40, 424, 430, 14],⟨areaIndex (3,5,8),true,(223259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[17, 415, 41, 425, 22, 6],⟨areaIndex (4,5,8),true,(15269/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[18, 416, 42, 426, 61, 43],⟨areaIndex (5,8,9),true,(185241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[385, 0, 22, 427, 458, 455, 34],⟨areaIndex (0,1,8),true,(134967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[386, 1, 23, 428, 22, 26],⟨areaIndex (1,5,8),true,(21709/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[14, 15, 8, 45, 64, 2],⟨areaIndex (5,7,9),true,(189469/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(189469/1000000)⟩, ⟨areaIndex (1,5,8),true,(21709/125000)⟩, ⟨areaIndex (0,1,8),true,(134967/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(185241/1000000)⟩, ⟨areaIndex (4,5,8),true,(15269/125000)⟩, ⟨areaIndex (3,5,8),true,(223259/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(169083/1000000)⟩, ⟨areaIndex (1,3,8),false,(242971/500000)⟩, ⟨areaIndex (0,5,8),true,(114489/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(10741/100000)⟩, ⟨areaIndex (1,2,7),true,(10633/62500)⟩, ⟨areaIndex (4,5,7),true,(99661/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 33,[420, 16],⟨areaIndex (2,5,9),true,(353153/500000)⟩⟩, .regular ⟨.polynomial 34,[3, 453, 442],⟨areaIndex (0,1,4),true,(320967/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[21, 454, 42],⟨areaIndex (0,2,4),true,(45071/100000)⟩⟩, .regular ⟨.polynomial 2,[456, 455, 9],⟨areaIndex (0,3,4),true,(355083/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[456, 46, 17],⟨areaIndex (0,4,9),true,(83633/200000)⟩⟩, .regular ⟨.polynomial 36,[13, 17, 425],⟨areaIndex (0,5,7),true,(64737/200000)⟩⟩,
   .regular ⟨.polynomial 53,[14, 48, 9],⟨areaIndex (0,5,9),true,(53739/125000)⟩⟩, .regular ⟨.polynomial 37,[17, 451, 442],⟨areaIndex (1,2,3),true,(11129/31250)⟩⟩,
   .regular ⟨.polynomial 62,[9, 25, 11],⟨areaIndex (1,5,9),true,(761169/1000000)⟩⟩, .regular ⟨.polynomial 38,[444, 441, 30],⟨areaIndex (2,3,4),true,(14801/40000)⟩⟩,
   .regular ⟨.polynomial 63,[50, 440, 14],⟨areaIndex (2,4,5),true,(98013/250000)⟩⟩, .regular ⟨.polynomial 5,[47, 463, 8, 464, 419],⟨areaIndex (0,2,8),true,(181037/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(181037/1000000)⟩, ⟨areaIndex (2,4,5),true,(98013/250000)⟩, ⟨areaIndex (2,3,4),true,(14801/40000)⟩,
   ⟨areaIndex (1,5,9),true,(761169/1000000)⟩, ⟨areaIndex (1,2,3),true,(11129/31250)⟩, ⟨areaIndex (0,5,9),true,(53739/125000)⟩,
   ⟨areaIndex (0,5,7),true,(64737/200000)⟩, ⟨areaIndex (0,4,9),true,(83633/200000)⟩, ⟨areaIndex (0,3,4),true,(355083/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(45071/100000)⟩, ⟨areaIndex (0,1,4),true,(320967/1000000)⟩, ⟨areaIndex (2,5,9),true,(353153/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 39,[4, 38, 36, 447, 363],⟨areaIndex (1,2,7),true,(34087/200000)⟩⟩, .regular ⟨.polynomial 8,[448, 12, 447, 39, 364],⟨areaIndex (2,7,9),true,(21483/200000)⟩⟩,
   .regular ⟨.polynomial 64,[472, 13, 7, 38, 407],⟨areaIndex (0,2,5),true,(231969/1000000)⟩⟩, .regular ⟨.polynomial 41,[0, 435, 9, 445, 37],⟨areaIndex (0,5,8),true,(57469/500000)⟩⟩,
   .regular ⟨.polynomial 65,[40, 19, 7, 446, 404],⟨areaIndex (1,5,8),true,(174061/1000000)⟩⟩, .regular ⟨.polynomial 66,[6, 437, 447, 28, 39],⟨areaIndex (4,5,8),true,(61163/500000)⟩⟩,
   .regular ⟨.polynomial 12,[448, 18, 17, 438, 40],⟨areaIndex (5,8,9),true,(46323/250000)⟩⟩, .regular ⟨.polynomial 14,[56, 444, 14, 462, 413],⟨areaIndex (0,3,9),true,(205757/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[19, 36, 6, 1, 35],⟨areaIndex (5,7,9),true,(189493/1000000)⟩⟩, .regular ⟨.polynomial 15,[47, 474, 441, 57, 451, 66, 428],⟨areaIndex (2,7,8),true,(78331/500000)⟩⟩,
   .regular ⟨.polynomial 16,[467, 469, 446, 65, 465, 16, 415],⟨areaIndex (0,3,7),true,(110387/500000)⟩⟩, .regular ⟨.polynomial 45,[461, 8, 470, 47, 60, 49, 411],⟨areaIndex (0,1,7),true,(132021/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(132021/500000)⟩, ⟨areaIndex (0,3,7),true,(110387/500000)⟩, ⟨areaIndex (2,7,8),true,(78331/500000)⟩,
   ⟨areaIndex (5,7,9),true,(189493/1000000)⟩, ⟨areaIndex (0,3,9),true,(205757/1000000)⟩, ⟨areaIndex (5,8,9),true,(46323/250000)⟩,
   ⟨areaIndex (4,5,8),true,(61163/500000)⟩, ⟨areaIndex (1,5,8),true,(174061/1000000)⟩, ⟨areaIndex (0,5,8),true,(57469/500000)⟩,
   ⟨areaIndex (0,2,5),true,(231969/1000000)⟩, ⟨areaIndex (2,7,9),true,(21483/200000)⟩, ⟨areaIndex (1,2,7),true,(34087/200000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 46,[477, 23, 47, 9, 4, 454, 375],⟨areaIndex (0,8,9),true,(13063/100000)⟩⟩, .regular ⟨.polynomial 54,[483, 11, 18, 12, 62, 51, 418],⟨areaIndex (0,2,7),true,(250481/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[18, 8, 462, 467, 50, 32, 423],⟨areaIndex (2,4,8),true,(44421/250000)⟩⟩, .regular ⟨.polynomial 20,[473, 474, 23, 465, 25, 450, 65],⟨areaIndex (4,7,9),true,(1137/8000)⟩⟩,
   .regular ⟨.polynomial 56,[42, 481, 35],⟨areaIndex (0,1,3),false,(21347/31250)⟩⟩, .regular ⟨.polynomial 47,[5, 476, 467],⟨areaIndex (0,1,9),true,(225021/500000)⟩⟩,
   .regular ⟨.polynomial 68,[4, 7, 465],⟨areaIndex (0,2,3),true,(112851/200000)⟩⟩, .regular ⟨.polynomial 57,[19, 483, 4],⟨areaIndex (0,2,4),true,(451721/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[485, 16, 37],⟨areaIndex (0,3,5),true,(431197/1000000)⟩⟩, .regular ⟨.polynomial 48,[485, 8, 46],⟨areaIndex (0,4,9),true,(418613/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[18, 46, 454],⟨areaIndex (0,5,7),true,(162067/500000)⟩⟩, .regular ⟨.polynomial 25,[22, 479, 470],⟨areaIndex (1,2,3),true,(71287/200000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(71287/200000)⟩, ⟨areaIndex (0,5,7),true,(162067/500000)⟩, ⟨areaIndex (0,4,9),true,(418613/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(431197/1000000)⟩, ⟨areaIndex (0,2,4),true,(451721/1000000)⟩, ⟨areaIndex (0,2,3),true,(112851/200000)⟩,
   ⟨areaIndex (0,1,9),true,(225021/500000)⟩, ⟨areaIndex (0,1,3),false,(21347/31250)⟩, ⟨areaIndex (4,7,9),true,(1137/8000)⟩,
   ⟨areaIndex (2,4,8),true,(44421/250000)⟩, ⟨areaIndex (0,2,7),true,(250481/1000000)⟩, ⟨areaIndex (0,8,9),true,(13063/100000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 51,[477, 19, 18],⟨areaIndex (1,4,5),true,(389387/1000000)⟩⟩, .regular ⟨.polynomial 58,[20, 55, 457],⟨areaIndex (1,5,7),true,(468393/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[21, 55, 19],⟨areaIndex (1,5,9),true,(761609/1000000)⟩⟩, .regular ⟨.polynomial 60,[12, 469, 21],⟨areaIndex (2,4,5),true,(39301/100000)⟩⟩,
   .regular ⟨.polynomial 26,[470, 18, 460],⟨areaIndex (2,5,7),true,(171331/500000)⟩⟩, .regular ⟨.polynomial 27,[19, 27, 57],⟨areaIndex (2,8,9),true,(370533/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[6],⟨areaIndex (1,2,5),true,(71287/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[458, 484, 495, 45, 23, 486, 468],⟨areaIndex (3,8,9),true,(145321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[457, 482, 491, 20, 29, 1, 432],⟨areaIndex (2,5,7),false,(224603/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[454, 31, 492, 19, 41, 35, 470],⟨areaIndex (3,4,7),true,(184179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[455, 32, 493, 20, 13, 482, 470],⟨areaIndex (3,5,7),true,(154133/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,2, false⟩,[455, 53, 499, 500, 16, 15],⟨areaIndex (0,2,8),true,(181987/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(181987/1000000)⟩, ⟨areaIndex (3,5,7),true,(154133/500000)⟩, ⟨areaIndex (3,4,7),true,(184179/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(224603/500000)⟩, ⟨areaIndex (3,8,9),true,(145321/1000000)⟩, ⟨areaIndex (1,2,5),true,(71287/200000)⟩,
   ⟨areaIndex (2,8,9),true,(370533/1000000)⟩, ⟨areaIndex (2,5,7),true,(171331/500000)⟩, ⟨areaIndex (2,4,5),true,(39301/100000)⟩,
   ⟨areaIndex (1,5,9),true,(761609/1000000)⟩, ⟨areaIndex (1,5,7),true,(468393/1000000)⟩, ⟨areaIndex (1,4,5),true,(389387/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[455, 53, 32, 501, 24, 492, 10],⟨areaIndex (1,7,8),true,(10143/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[456, 54, 33, 502, 19, 492, 10],⟨areaIndex (1,8,9),true,(201923/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[457, 55, 34, 503, 497, 473, 29],⟨areaIndex (7,8,9),true,(53243/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[456, 64, 26, 503, 460, 441],⟨areaIndex (2,8,9),false,(250911/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,0,1, true⟩,[400, 472, 64, 36, 466, 434],⟨areaIndex (0,1,8),false,(36249/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[401, 473, 65, 37, 19, 474, 25],⟨areaIndex (4,8,9),true,(195629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[456, 489, 498, 41, 56, 6, 507],⟨areaIndex (0,7,8),true,(29123/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[457, 490, 499, 42, 18, 15, 482],⟨areaIndex (4,5,7),true,(199989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[407, 9, 15, 491, 20, 13],⟨areaIndex (1,2,7),true,(171207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[408, 10, 16, 492, 491, 56],⟨areaIndex (2,7,9),true,(26889/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[13, 478, 36, 488, 43, 23],⟨areaIndex (0,5,8),true,(115131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,3, true⟩,[14, 479, 37, 489, 23, 456, 503],⟨areaIndex (1,3,8),false,(485273/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(485273/1000000)⟩, ⟨areaIndex (0,5,8),true,(115131/1000000)⟩, ⟨areaIndex (2,7,9),true,(26889/250000)⟩,
   ⟨areaIndex (1,2,7),true,(171207/1000000)⟩, ⟨areaIndex (4,5,7),true,(199989/1000000)⟩, ⟨areaIndex (0,7,8),true,(29123/250000)⟩,
   ⟨areaIndex (4,8,9),true,(195629/1000000)⟩, ⟨areaIndex (0,1,8),false,(36249/125000)⟩, ⟨areaIndex (2,8,9),false,(250911/500000)⟩,
   ⟨areaIndex (7,8,9),true,(53243/500000)⟩, ⟨areaIndex (1,8,9),true,(201923/500000)⟩, ⟨areaIndex (1,7,8),true,(10143/50000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[15, 480, 38, 490, 50, 487, 14],⟨areaIndex (3,4,8),true,(169229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[16, 481, 39, 491, 497, 14],⟨areaIndex (3,5,8),true,(27939/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[17, 482, 40, 492, 22, 6],⟨areaIndex (4,5,8),true,(122769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[18, 483, 41, 493, 62, 42],⟨areaIndex (5,8,9),true,(185459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[452, 0, 22, 494, 525, 522, 34],⟨areaIndex (0,1,8),true,(135309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[453, 1, 23, 495, 22, 26],⟨areaIndex (1,5,8),true,(87239/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[14, 15, 8, 44, 65, 2],⟨areaIndex (5,7,9),true,(94813/500000)⟩⟩, .regular ⟨.polynomial 33,[487, 16],⟨areaIndex (2,5,9),true,(22073/31250)⟩⟩,
   .regular ⟨.polynomial 34,[3, 520, 509],⟨areaIndex (0,1,4),true,(321309/1000000)⟩⟩, .regular ⟨.polynomial 61,[21, 521, 42],⟨areaIndex (0,2,4),true,(452671/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[523, 522, 9],⟨areaIndex (0,3,4),true,(355229/1000000)⟩⟩, .regular ⟨.polynomial 52,[523, 46, 17],⟨areaIndex (0,4,9),true,(419259/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(419259/1000000)⟩, ⟨areaIndex (0,3,4),true,(355229/1000000)⟩, ⟨areaIndex (0,2,4),true,(452671/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(321309/1000000)⟩, ⟨areaIndex (2,5,9),true,(22073/31250)⟩, ⟨areaIndex (5,7,9),true,(94813/500000)⟩,
   ⟨areaIndex (1,5,8),true,(87239/500000)⟩, ⟨areaIndex (0,1,8),true,(135309/1000000)⟩, ⟨areaIndex (5,8,9),true,(185459/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(122769/1000000)⟩, ⟨areaIndex (3,5,8),true,(27939/125000)⟩, ⟨areaIndex (3,4,8),true,(169229/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 36,[13, 17, 492],⟨areaIndex (0,5,7),true,(324623/1000000)⟩⟩, .regular ⟨.polynomial 53,[14, 48, 9],⟨areaIndex (0,5,9),true,(21561/50000)⟩⟩,
   .regular ⟨.polynomial 37,[17, 518, 509],⟨areaIndex (1,2,3),true,(357207/1000000)⟩⟩, .regular ⟨.polynomial 62,[9, 25, 11],⟨areaIndex (1,5,9),true,(763783/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[511, 508, 30],⟨areaIndex (2,3,4),true,(370179/1000000)⟩⟩, .regular ⟨.polynomial 63,[50, 507, 14],⟨areaIndex (2,4,5),true,(393453/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[47, 530, 8, 531, 486],⟨areaIndex (0,2,8),true,(182157/1000000)⟩⟩, .regular ⟨.polynomial 39,[4, 38, 36, 514, 430],⟨areaIndex (1,2,7),true,(171499/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[515, 12, 514, 39, 431],⟨areaIndex (2,7,9),true,(107559/1000000)⟩⟩, .regular ⟨.polynomial 64,[539, 13, 7, 38, 474],⟨areaIndex (0,2,5),true,(232981/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[0, 502, 9, 512, 37],⟨areaIndex (0,5,8),true,(115441/1000000)⟩⟩, .regular ⟨.polynomial 65,[40, 19, 7, 513, 471],⟨areaIndex (1,5,8),true,(34947/200000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(34947/200000)⟩, ⟨areaIndex (0,5,8),true,(115441/1000000)⟩, ⟨areaIndex (0,2,5),true,(232981/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(107559/1000000)⟩, ⟨areaIndex (1,2,7),true,(171499/1000000)⟩, ⟨areaIndex (0,2,8),true,(182157/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(393453/1000000)⟩, ⟨areaIndex (2,3,4),true,(370179/1000000)⟩, ⟨areaIndex (1,5,9),true,(763783/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(357207/1000000)⟩, ⟨areaIndex (0,5,9),true,(21561/50000)⟩, ⟨areaIndex (0,5,7),true,(324623/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 66,[6, 504, 514, 28, 39],⟨areaIndex (4,5,8),true,(122861/1000000)⟩⟩, .regular ⟨.polynomial 12,[515, 18, 17, 505, 40],⟨areaIndex (5,8,9),true,(46373/250000)⟩⟩,
   .regular ⟨.polynomial 14,[56, 511, 14, 529, 480],⟨areaIndex (0,3,9),true,(206503/1000000)⟩⟩, .regular ⟨.polynomial 15,[46, 540, 507, 56, 517, 64, 494],⟨areaIndex (2,7,8),true,(157619/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[533, 535, 512, 64, 531, 15, 481],⟨areaIndex (0,3,7),true,(44311/200000)⟩⟩, .regular ⟨.polynomial 69,[525, 536, 48, 2, 524, 15, 498],⟨areaIndex (3,5,7),true,(308807/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[528, 8, 537, 47, 60, 49, 478],⟨areaIndex (0,1,7),true,(266339/1000000)⟩⟩, .regular ⟨.polynomial 46,[544, 23, 47, 9, 4, 521, 442],⟨areaIndex (0,8,9),true,(130927/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[550, 11, 18, 12, 62, 51, 485],⟨areaIndex (0,2,7),true,(126461/500000)⟩⟩, .regular ⟨.polynomial 55,[18, 8, 529, 534, 50, 32, 490],⟨areaIndex (2,4,8),true,(178257/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[540, 541, 23, 532, 25, 517, 65],⟨areaIndex (4,7,9),true,(142429/1000000)⟩⟩, .regular ⟨.polynomial 56,[42, 548, 35],⟨areaIndex (0,1,3),false,(136453/200000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(136453/200000)⟩, ⟨areaIndex (4,7,9),true,(142429/1000000)⟩, ⟨areaIndex (2,4,8),true,(178257/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(126461/500000)⟩, ⟨areaIndex (0,8,9),true,(130927/1000000)⟩, ⟨areaIndex (0,1,7),true,(266339/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(308807/1000000)⟩, ⟨areaIndex (0,3,7),true,(44311/200000)⟩, ⟨areaIndex (2,7,8),true,(157619/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(206503/1000000)⟩, ⟨areaIndex (5,8,9),true,(46373/250000)⟩, ⟨areaIndex (4,5,8),true,(122861/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 47,[5, 543, 534],⟨areaIndex (0,1,9),true,(452339/1000000)⟩⟩, .regular ⟨.polynomial 68,[4, 8, 532],⟨areaIndex (0,2,3),true,(567477/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[19, 550, 4],⟨areaIndex (0,2,4),true,(226707/500000)⟩⟩, .regular ⟨.polynomial 48,[551, 7, 45],⟨areaIndex (0,4,9),true,(104889/250000)⟩⟩,
   .regular ⟨.polynomial 49,[17, 45, 520],⟨areaIndex (0,5,7),true,(324933/1000000)⟩⟩, .regular ⟨.polynomial 24,[18, 9, 15],⟨areaIndex (0,5,9),true,(21593/50000)⟩⟩,
   .regular ⟨.polynomial 25,[22, 546, 537],⟨areaIndex (1,2,3),true,(357499/1000000)⟩⟩, .regular ⟨.polynomial 51,[544, 19, 18],⟨areaIndex (1,4,5),true,(97649/250000)⟩⟩,
   .regular ⟨.polynomial 58,[20, 55, 524],⟨areaIndex (1,5,7),true,(94119/200000)⟩⟩, .regular ⟨.polynomial 59,[21, 55, 19],⟨areaIndex (1,5,9),true,(764073/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[12, 536, 21],⟨areaIndex (2,4,5),true,(197059/500000)⟩⟩, .regular ⟨.polynomial 26,[537, 19, 527],⟨areaIndex (2,5,7),true,(343619/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(343619/1000000)⟩, ⟨areaIndex (2,4,5),true,(197059/500000)⟩, ⟨areaIndex (1,5,9),true,(764073/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(94119/200000)⟩, ⟨areaIndex (1,4,5),true,(97649/250000)⟩, ⟨areaIndex (1,2,3),true,(357499/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(21593/50000)⟩, ⟨areaIndex (0,5,7),true,(324933/1000000)⟩, ⟨areaIndex (0,4,9),true,(104889/250000)⟩,
   ⟨areaIndex (0,2,4),true,(226707/500000)⟩, ⟨areaIndex (0,2,3),true,(567477/1000000)⟩, ⟨areaIndex (0,1,9),true,(452339/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 27,[20, 27, 57],⟨areaIndex (2,8,9),true,(23229/62500)⟩⟩, .regular ⟨.polynomial 29,[6],⟨areaIndex (1,2,5),true,(357499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[525, 551, 562, 45, 23, 553, 535],⟨areaIndex (3,8,9),true,(36363/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[524, 549, 558, 20, 29, 1, 499],⟨areaIndex (2,5,7),false,(448883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[521, 31, 559, 19, 41, 35, 537],⟨areaIndex (3,4,7),true,(92147/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[522, 32, 560, 20, 11, 45],⟨areaIndex (5,7,9),true,(11853/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,2, false⟩,[522, 53, 566, 567, 16, 15],⟨areaIndex (0,2,8),true,(182867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[522, 53, 32, 568, 24, 559, 10],⟨areaIndex (1,7,8),true,(40801/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[523, 54, 33, 569, 19, 559, 10],⟨areaIndex (1,8,9),true,(405027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[524, 55, 34, 570, 564, 540, 3],⟨areaIndex (7,8,9),true,(26627/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[523, 64, 26, 570, 527, 508],⟨areaIndex (2,8,9),false,(62727/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,0,1, true⟩,[467, 539, 64, 36, 533, 501],⟨areaIndex (0,1,8),false,(289879/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(289879/1000000)⟩, ⟨areaIndex (2,8,9),false,(62727/125000)⟩, ⟨areaIndex (7,8,9),true,(26627/250000)⟩,
   ⟨areaIndex (1,8,9),true,(405027/1000000)⟩, ⟨areaIndex (1,7,8),true,(40801/200000)⟩, ⟨areaIndex (0,2,8),true,(182867/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(11853/62500)⟩, ⟨areaIndex (3,4,7),true,(92147/500000)⟩, ⟨areaIndex (2,5,7),false,(448883/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(36363/250000)⟩, ⟨areaIndex (1,2,5),true,(357499/1000000)⟩, ⟨areaIndex (2,8,9),true,(23229/62500)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[468, 540, 65, 37, 20, 541, 25],⟨areaIndex (4,8,9),true,(39197/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[523, 556, 565, 41, 56, 6, 574],⟨areaIndex (0,7,8),true,(116711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[524, 557, 566, 42, 18, 15, 549],⟨areaIndex (4,5,7),true,(40081/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[474, 33, 15, 558, 20, 13],⟨areaIndex (1,2,7),true,(34419/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[475, 34, 16, 559, 558, 56],⟨areaIndex (2,7,9),true,(53829/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[13, 545, 37, 555, 43, 24],⟨areaIndex (0,5,8),true,(115589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,3, true⟩,[14, 546, 38, 556, 23, 523, 570],⟨areaIndex (1,3,8),false,(484691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[15, 547, 39, 557, 50, 554, 14],⟨areaIndex (3,4,8),true,(8467/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[16, 548, 40, 558, 564, 38],⟨areaIndex (3,5,8),true,(44757/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[17, 549, 41, 559, 22, 6],⟨areaIndex (4,5,8),true,(123173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[18, 550, 42, 560, 62, 16],⟨areaIndex (5,8,9),true,(18563/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[519, 0, 22, 561, 592, 589, 34],⟨areaIndex (0,1,8),true,(135581/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(135581/1000000)⟩, ⟨areaIndex (5,8,9),true,(18563/100000)⟩, ⟨areaIndex (4,5,8),true,(123173/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(44757/200000)⟩, ⟨areaIndex (3,4,8),true,(8467/50000)⟩, ⟨areaIndex (1,3,8),false,(484691/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(115589/1000000)⟩, ⟨areaIndex (2,7,9),true,(53829/500000)⟩, ⟨areaIndex (1,2,7),true,(34419/200000)⟩,
   ⟨areaIndex (4,5,7),true,(40081/200000)⟩, ⟨areaIndex (0,7,8),true,(116711/1000000)⟩, ⟨areaIndex (4,8,9),true,(39197/200000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[520, 1, 23, 562, 22, 26],⟨areaIndex (1,5,8),true,(175099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[14, 15, 8, 45, 65, 2],⟨areaIndex (5,7,9),true,(9487/50000)⟩⟩,
   .regular ⟨.polynomial 33,[554, 16],⟨areaIndex (2,5,9),true,(353179/500000)⟩⟩, .regular ⟨.polynomial 34,[3, 587, 576],⟨areaIndex (0,1,4),true,(321581/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[21, 588, 42],⟨areaIndex (0,2,4),true,(113531/250000)⟩⟩, .regular ⟨.polynomial 2,[590, 589, 9],⟨areaIndex (0,3,4),true,(17767/50000)⟩⟩,
   .regular ⟨.polynomial 52,[590, 46, 17],⟨areaIndex (0,4,9),true,(52489/125000)⟩⟩, .regular ⟨.polynomial 36,[13, 17, 559],⟨areaIndex (0,5,7),true,(3253/10000)⟩⟩,
   .regular ⟨.polynomial 53,[14, 48, 9],⟨areaIndex (0,5,9),true,(216073/500000)⟩⟩, .regular ⟨.polynomial 37,[17, 585, 576],⟨areaIndex (1,2,3),true,(71619/200000)⟩⟩,
   .regular ⟨.polynomial 62,[9, 25, 11],⟨areaIndex (1,5,9),true,(191439/250000)⟩⟩, .regular ⟨.polynomial 38,[578, 575, 30],⟨areaIndex (2,3,4),true,(185147/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(185147/500000)⟩, ⟨areaIndex (1,5,9),true,(191439/250000)⟩, ⟨areaIndex (1,2,3),true,(71619/200000)⟩,
   ⟨areaIndex (0,5,9),true,(216073/500000)⟩, ⟨areaIndex (0,5,7),true,(3253/10000)⟩, ⟨areaIndex (0,4,9),true,(52489/125000)⟩,
   ⟨areaIndex (0,3,4),true,(17767/50000)⟩, ⟨areaIndex (0,2,4),true,(113531/250000)⟩, ⟨areaIndex (0,1,4),true,(321581/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(353179/500000)⟩, ⟨areaIndex (5,7,9),true,(9487/50000)⟩, ⟨areaIndex (1,5,8),true,(175099/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 63,[50, 574, 14],⟨areaIndex (2,4,5),true,(39443/100000)⟩⟩, .regular ⟨.polynomial 5,[47, 597, 8, 598, 553],⟨areaIndex (0,2,8),true,(36599/200000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 38, 36, 581, 497],⟨areaIndex (1,2,7),true,(172321/1000000)⟩⟩, .regular ⟨.polynomial 8,[582, 12, 581, 39, 498],⟨areaIndex (2,7,9),true,(5383/50000)⟩⟩,
   .regular ⟨.polynomial 64,[606, 13, 7, 38, 541],⟨areaIndex (0,2,5),true,(116911/500000)⟩⟩, .regular ⟨.polynomial 41,[0, 569, 9, 579, 37],⟨areaIndex (0,5,8),true,(115839/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[40, 19, 7, 580, 538],⟨areaIndex (1,5,8),true,(175299/1000000)⟩⟩, .regular ⟨.polynomial 66,[6, 571, 581, 28, 39],⟨areaIndex (4,5,8),true,(61619/500000)⟩⟩,
   .regular ⟨.polynomial 12,[582, 18, 17, 572, 40],⟨areaIndex (5,8,9),true,(92827/500000)⟩⟩, .regular ⟨.polynomial 14,[56, 578, 14, 596, 547],⟨areaIndex (0,3,9),true,(103509/500000)⟩⟩,
   .regular ⟨.polynomial 15,[46, 607, 574, 56, 584, 65, 561],⟨areaIndex (2,7,8),true,(19789/125000)⟩⟩, .regular ⟨.polynomial 16,[600, 602, 579, 64, 598, 15, 548],⟨areaIndex (0,3,7),true,(55539/250000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(55539/250000)⟩, ⟨areaIndex (2,7,8),true,(19789/125000)⟩, ⟨areaIndex (0,3,9),true,(103509/500000)⟩,
   ⟨areaIndex (5,8,9),true,(92827/500000)⟩, ⟨areaIndex (4,5,8),true,(61619/500000)⟩, ⟨areaIndex (1,5,8),true,(175299/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(115839/1000000)⟩, ⟨areaIndex (0,2,5),true,(116911/500000)⟩, ⟨areaIndex (2,7,9),true,(5383/50000)⟩,
   ⟨areaIndex (1,2,7),true,(172321/1000000)⟩, ⟨areaIndex (0,2,8),true,(36599/200000)⟩, ⟨areaIndex (2,4,5),true,(39443/100000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 69,[592, 603, 48, 2, 591, 15, 565],⟨areaIndex (3,5,7),true,(154793/500000)⟩⟩, .regular ⟨.polynomial 45,[595, 8, 604, 47, 60, 49, 545],⟨areaIndex (0,1,7),true,(268119/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[611, 23, 47, 9, 4, 588, 509],⟨areaIndex (0,8,9),true,(2623/20000)⟩⟩, .regular ⟨.polynomial 54,[617, 11, 18, 12, 62, 51, 552],⟨areaIndex (0,2,7),true,(254773/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[18, 8, 596, 601, 50, 32, 557],⟨areaIndex (2,4,8),true,(178727/1000000)⟩⟩, .regular ⟨.polynomial 20,[607, 608, 23, 599, 25, 584, 65],⟨areaIndex (4,7,9),true,(142657/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[42, 615, 35],⟨areaIndex (0,1,3),false,(68157/100000)⟩⟩, .regular ⟨.polynomial 47,[5, 610, 601],⟨areaIndex (0,1,9),true,(454119/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[4, 8, 599],⟨areaIndex (0,2,3),true,(569929/1000000)⟩⟩, .regular ⟨.polynomial 57,[19, 617, 4],⟨areaIndex (0,2,4),true,(227361/500000)⟩⟩,
   .regular ⟨.polynomial 70,[575, 613, 18],⟨areaIndex (0,2,7),false,(97661/250000)⟩⟩, .regular ⟨.polynomial 48,[619, 8, 46],⟨areaIndex (0,4,9),true,(84027/200000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(84027/200000)⟩, ⟨areaIndex (0,2,7),false,(97661/250000)⟩, ⟨areaIndex (0,2,4),true,(227361/500000)⟩,
   ⟨areaIndex (0,2,3),true,(569929/1000000)⟩, ⟨areaIndex (0,1,9),true,(454119/1000000)⟩, ⟨areaIndex (0,1,3),false,(68157/100000)⟩,
   ⟨areaIndex (4,7,9),true,(142657/1000000)⟩, ⟨areaIndex (2,4,8),true,(178727/1000000)⟩, ⟨areaIndex (0,2,7),true,(254773/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(2623/20000)⟩, ⟨areaIndex (0,1,7),true,(268119/1000000)⟩, ⟨areaIndex (3,5,7),true,(154793/500000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 49,[18, 46, 588],⟨areaIndex (0,5,7),true,(6511/20000)⟩⟩, .regular ⟨.polynomial 24,[19, 10, 16],⟨areaIndex (0,5,9),true,(432643/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[23, 614, 605],⟨areaIndex (1,2,3),true,(358321/1000000)⟩⟩, .regular ⟨.polynomial 71,[570, 564, 36],⟨areaIndex (1,2,5),false,(568347/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[613, 21, 20],⟨areaIndex (1,4,5),true,(391537/1000000)⟩⟩, .regular ⟨.polynomial 58,[22, 57, 593],⟨areaIndex (1,5,7),true,(29519/62500)⟩⟩,
   .regular ⟨.polynomial 59,[23, 57, 21],⟨areaIndex (1,5,9),true,(38299/50000)⟩⟩, .regular ⟨.polynomial 72,[526, 566, 40],⟨areaIndex (3,5,9),false,(434481/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[15, 606, 24],⟨areaIndex (2,4,5),true,(78993/200000)⟩⟩, .regular ⟨.polynomial 26,[607, 22, 597],⟨areaIndex (2,5,7),true,(43039/125000)⟩⟩,
   .regular ⟨.polynomial 27,[23, 30, 60],⟨areaIndex (2,8,9),true,(1164/3125)⟩⟩, .regular ⟨.polynomial 29,[8],⟨areaIndex (1,2,5),true,(358321/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(358321/1000000)⟩, ⟨areaIndex (2,8,9),true,(1164/3125)⟩, ⟨areaIndex (2,5,7),true,(43039/125000)⟩,
   ⟨areaIndex (2,4,5),true,(78993/200000)⟩, ⟨areaIndex (3,5,9),false,(434481/1000000)⟩, ⟨areaIndex (1,5,9),true,(38299/50000)⟩,
   ⟨areaIndex (1,5,7),true,(29519/62500)⟩, ⟨areaIndex (1,4,5),true,(391537/1000000)⟩, ⟨areaIndex (1,2,5),false,(568347/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(358321/1000000)⟩, ⟨areaIndex (0,5,9),true,(432643/1000000)⟩, ⟨areaIndex (0,5,7),true,(6511/20000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 73,[36],⟨areaIndex (2,4,5),false,(314853/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[596, 622, 633, 49, 27, 624, 606],⟨areaIndex (3,8,9),true,(72771/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[595, 620, 629, 24, 33, 2, 570],⟨areaIndex (2,5,7),false,(28039/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[592, 35, 630, 23, 45, 39, 608],⟨areaIndex (3,4,7),true,(184377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[593, 36, 631, 24, 14, 49],⟨areaIndex (5,7,9),true,(47467/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,2, false⟩,[593, 57, 637, 638, 20, 19],⟨areaIndex (0,2,8),true,(183541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[593, 57, 36, 639, 28, 630, 12],⟨areaIndex (1,7,8),true,(204913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[594, 58, 37, 640, 23, 630, 12],⟨areaIndex (1,8,9),true,(405963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[595, 59, 38, 641, 635, 611, 3],⟨areaIndex (7,8,9),true,(106539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,0,1, true⟩,[537, 609, 67, 39, 603, 571],⟨areaIndex (0,1,8),false,(72449/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[538, 610, 68, 40, 22, 611, 28],⟨areaIndex (4,8,9),true,(49057/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[593, 626, 635, 44, 59, 5, 644],⟨areaIndex (0,7,8),true,(116881/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(116881/1000000)⟩, ⟨areaIndex (4,8,9),true,(49057/250000)⟩, ⟨areaIndex (0,1,8),false,(72449/250000)⟩,
   ⟨areaIndex (7,8,9),true,(106539/1000000)⟩, ⟨areaIndex (1,8,9),true,(405963/1000000)⟩, ⟨areaIndex (1,7,8),true,(204913/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(183541/1000000)⟩, ⟨areaIndex (5,7,9),true,(47467/250000)⟩, ⟨areaIndex (3,4,7),true,(184377/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(28039/62500)⟩, ⟨areaIndex (3,8,9),true,(72771/500000)⟩, ⟨areaIndex (2,4,5),false,(314853/500000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[594, 627, 636, 45, 19, 15, 619],⟨areaIndex (4,5,7),true,(100363/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[595, 628, 637, 46, 634, 32, 65],⟨areaIndex (4,7,8),true,(66877/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[589, 42, 43, 635, 23, 50, 630],⟨areaIndex (2,3,8),true,(104913/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[546, 38, 17, 630, 24, 15],⟨areaIndex (1,2,7),true,(34553/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[547, 39, 18, 631, 630, 61],⟨areaIndex (2,7,9),true,(107731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[548, 40, 19, 632, 548],⟨areaIndex (3,5,7),false,(58711/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[15, 618, 43, 628, 608, 31],⟨areaIndex (0,2,8),false,(179027/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[16, 619, 44, 629, 50, 30],⟨areaIndex (0,5,8),true,(57979/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,3, true⟩,[17, 620, 45, 630, 29, 597, 644],⟨areaIndex (1,3,8),false,(484231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[18, 621, 46, 631, 20, 633],⟨areaIndex (2,4,8),false,(349351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[19, 622, 47, 632, 58, 629, 18],⟨areaIndex (3,4,8),true,(6777/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[20, 623, 48, 633, 639, 46],⟨areaIndex (3,5,8),true,(56019/250000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(56019/250000)⟩, ⟨areaIndex (3,4,8),true,(6777/40000)⟩, ⟨areaIndex (2,4,8),false,(349351/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(484231/1000000)⟩, ⟨areaIndex (0,5,8),true,(57979/500000)⟩, ⟨areaIndex (0,2,8),false,(179027/500000)⟩,
   ⟨areaIndex (3,5,7),false,(58711/125000)⟩, ⟨areaIndex (2,7,9),true,(107731/1000000)⟩, ⟨areaIndex (1,2,7),true,(34553/200000)⟩,
   ⟨areaIndex (2,3,8),true,(104913/250000)⟩, ⟨areaIndex (4,7,8),true,(66877/500000)⟩, ⟨areaIndex (4,5,7),true,(100363/500000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,7, false⟩,[21, 624, 49, 634, 639, 6],⟨areaIndex (3,7,8),false,(63919/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[22, 625, 50, 635, 28, 12],⟨areaIndex (4,5,8),true,(123487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[23, 626, 51, 636, 71, 21],⟨areaIndex (5,8,9),true,(46447/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,9, false⟩,[595, 22, 10, 29, 598, 31],⟨areaIndex (3,7,9),false,(195327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[596, 1, 29, 638, 669, 666, 44],⟨areaIndex (0,1,8),true,(8487/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[597, 2, 30, 639, 29, 34],⟨areaIndex (1,5,8),true,(21949/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[598, 3, 31, 640, 561, 644],⟨areaIndex (2,3,8),false,(57379/100000)⟩⟩, .regular ⟨.polynomial 33,[631, 22],⟨areaIndex (2,5,9),true,(706389/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[3, 664, 653],⟨areaIndex (0,1,4),true,(5028/15625)⟩⟩, .regular ⟨.polynomial 61,[27, 665, 52],⟨areaIndex (0,2,4),true,(113817/250000)⟩⟩,
   .regular ⟨.polynomial 2,[667, 666, 11],⟨areaIndex (0,3,4),true,(14217/40000)⟩⟩, .regular ⟨.polynomial 35,[668, 15, 11],⟨areaIndex (0,3,5),true,(216517/500000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(216517/500000)⟩, ⟨areaIndex (0,3,4),true,(14217/40000)⟩, ⟨areaIndex (0,2,4),true,(113817/250000)⟩,
   ⟨areaIndex (0,1,4),true,(5028/15625)⟩, ⟨areaIndex (2,5,9),true,(706389/1000000)⟩, ⟨areaIndex (2,3,8),false,(57379/100000)⟩,
   ⟨areaIndex (1,5,8),true,(21949/125000)⟩, ⟨areaIndex (0,1,8),true,(8487/62500)⟩, ⟨areaIndex (3,7,9),false,(195327/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(46447/250000)⟩, ⟨areaIndex (4,5,8),true,(123487/1000000)⟩, ⟨areaIndex (3,7,8),false,(63919/250000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 36,[16, 24, 636],⟨areaIndex (0,5,7),true,(325839/1000000)⟩⟩, .regular ⟨.polynomial 36,[565, 25, 637],⟨areaIndex (0,5,8),false,(70837/250000)⟩⟩,
   .regular ⟨.polynomial 53,[18, 59, 11],⟨areaIndex (0,5,9),true,(6764/15625)⟩⟩, .regular ⟨.polynomial 37,[23, 663, 654],⟨areaIndex (1,2,3),true,(71753/200000)⟩⟩,
   .regular ⟨.polynomial 74,[661, 10, 14],⟨areaIndex (1,4,5),true,(392079/1000000)⟩⟩, .regular ⟨.polynomial 62,[11, 33, 14],⟨areaIndex (1,5,9),true,(767343/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[657, 654, 38],⟨areaIndex (2,3,4),true,(370377/1000000)⟩⟩, .regular ⟨.polynomial 63,[62, 653, 17],⟨areaIndex (2,4,5),true,(197607/500000)⟩⟩,
   .regular ⟨.polynomial 5,[59, 676, 10, 677, 632],⟨areaIndex (0,2,8),true,(183639/1000000)⟩⟩, .regular ⟨.polynomial 75,[61, 45, 639, 624, 618],⟨areaIndex (0,1,2),true,(46817/500000)⟩⟩,
   .regular ⟨.polynomial 76,[684, 669, 62, 671, 619],⟨areaIndex (0,1,3),true,(414789/1000000)⟩⟩, .regular ⟨.polynomial 77,[7, 3, 47, 4, 578],⟨areaIndex (1,2,4),true,(302649/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(302649/1000000)⟩, ⟨areaIndex (0,1,3),true,(414789/1000000)⟩, ⟨areaIndex (0,1,2),true,(46817/500000)⟩,
   ⟨areaIndex (0,2,8),true,(183639/1000000)⟩, ⟨areaIndex (2,4,5),true,(197607/500000)⟩, ⟨areaIndex (2,3,4),true,(370377/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(767343/1000000)⟩, ⟨areaIndex (1,4,5),true,(392079/1000000)⟩, ⟨areaIndex (1,2,3),true,(71753/200000)⟩,
   ⟨areaIndex (0,5,9),true,(6764/15625)⟩, ⟨areaIndex (0,5,8),false,(70837/250000)⟩, ⟨areaIndex (0,5,7),true,(325839/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 39,[8, 50, 48, 663, 579],⟨areaIndex (1,2,7),true,(172933/1000000)⟩⟩, .regular ⟨.polynomial 78,[9, 17, 57, 620, 580],⟨areaIndex (1,2,9),true,(33221/250000)⟩⟩,
   .regular ⟨.polynomial 8,[665, 18, 664, 52, 581],⟨areaIndex (2,7,9),true,(53867/500000)⟩⟩, .regular ⟨.polynomial 10,[633, 33, 675, 667, 676],⟨areaIndex (2,3,7),false,(106951/500000)⟩⟩,
   .regular ⟨.polynomial 79,[690, 54, 15, 52, 579],⟨areaIndex (0,2,5),true,(117273/500000)⟩⟩, .regular ⟨.polynomial 80,[17, 12, 647, 619, 630],⟨areaIndex (0,4,5),true,(60567/500000)⟩⟩,
   .regular ⟨.polynomial 41,[1, 654, 17, 664, 51],⟨areaIndex (0,5,8),true,(14521/125000)⟩⟩, .regular ⟨.polynomial 65,[55, 28, 13, 665, 623],⟨areaIndex (1,5,8),true,(175753/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[12, 656, 666, 43, 53],⟨areaIndex (4,5,8),true,(61769/500000)⟩⟩, .regular ⟨.polynomial 12,[667, 52, 25, 657, 54],⟨areaIndex (5,8,9),true,(92897/500000)⟩⟩,
   .regular ⟨.polynomial 81,[39, 617, 691, 77, 43],⟨areaIndex (0,4,8),false,(9787/40000)⟩⟩, .regular ⟨.polynomial 82,[75, 663, 20, 682, 632],⟨areaIndex (0,3,9),true,(103749/500000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(103749/500000)⟩, ⟨areaIndex (0,4,8),false,(9787/40000)⟩, ⟨areaIndex (5,8,9),true,(92897/500000)⟩,
   ⟨areaIndex (4,5,8),true,(61769/500000)⟩, ⟨areaIndex (1,5,8),true,(175753/1000000)⟩, ⟨areaIndex (0,5,8),true,(14521/125000)⟩,
   ⟨areaIndex (0,4,5),true,(60567/500000)⟩, ⟨areaIndex (0,2,5),true,(117273/500000)⟩, ⟨areaIndex (2,3,7),false,(106951/500000)⟩,
   ⟨areaIndex (2,7,9),true,(53867/500000)⟩, ⟨areaIndex (1,2,9),true,(33221/250000)⟩, ⟨areaIndex (1,2,7),true,(172933/1000000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 15,[62, 693, 660, 75, 670, 84, 647],⟨areaIndex (2,7,8),true,(39709/250000)⟩⟩, .regular ⟨.polynomial 16,[686, 688, 665, 83, 684, 24, 634],⟨areaIndex (0,3,7),true,(222627/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[678, 689, 64, 2, 677, 23, 651],⟨areaIndex (3,5,7),true,(155113/500000)⟩⟩, .regular ⟨.polynomial 69,[45, 652, 679, 690, 678, 24, 65],⟨areaIndex (0,3,9),false,(481349/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[682, 11, 691, 64, 80, 66, 632],⟨areaIndex (0,1,7),true,(269483/1000000)⟩⟩, .regular ⟨.polynomial 46,[698, 33, 63, 12, 5, 675, 596],⟨areaIndex (0,8,9),true,(65671/500000)⟩⟩,
   .regular ⟨.polynomial 83,[692, 68, 62, 66, 690, 22, 597],⟨areaIndex (1,4,7),true,(63421/250000)⟩⟩, .regular ⟨.polynomial 54,[705, 16, 28, 18, 83, 69, 640],⟨areaIndex (0,2,7),true,(256183/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[706, 66, 26, 701, 84, 44, 651],⟨areaIndex (1,3,8),true,(17533/62500)⟩⟩, .regular ⟨.polynomial 55,[29, 12, 685, 690, 69, 46, 646],⟨areaIndex (2,4,8),true,(44773/250000)⟩⟩,
   .regular ⟨.polynomial 20,[696, 697, 35, 688, 37, 673, 87],⟨areaIndex (4,7,9),true,(142843/1000000)⟩⟩, .regular ⟨.polynomial 56,[61, 704, 50],⟨areaIndex (0,1,3),false,(681027/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(681027/1000000)⟩, ⟨areaIndex (4,7,9),true,(142843/1000000)⟩, ⟨areaIndex (2,4,8),true,(44773/250000)⟩,
   ⟨areaIndex (1,3,8),true,(17533/62500)⟩, ⟨areaIndex (0,2,7),true,(256183/1000000)⟩, ⟨areaIndex (1,4,7),true,(63421/250000)⟩,
   ⟨areaIndex (0,8,9),true,(65671/500000)⟩, ⟨areaIndex (0,1,7),true,(269483/1000000)⟩, ⟨areaIndex (0,3,9),false,(481349/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(155113/500000)⟩, ⟨areaIndex (0,3,7),true,(222627/1000000)⟩, ⟨areaIndex (2,7,8),true,(39709/250000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 47,[7, 699, 690],⟨areaIndex (0,1,9),true,(455483/1000000)⟩⟩, .regular ⟨.polynomial 68,[5, 11, 688],⟨areaIndex (0,2,3),true,(57181/100000)⟩⟩,
   .regular ⟨.polynomial 57,[29, 706, 4],⟨areaIndex (0,2,4),true,(455731/1000000)⟩⟩, .regular ⟨.polynomial 70,[664, 702, 24],⟨areaIndex (0,2,7),false,(39057/100000)⟩⟩,
   .regular ⟨.polynomial 70,[8, 703, 25],⟨areaIndex (0,2,9),true,(456917/1000000)⟩⟩, .regular ⟨.polynomial 23,[710, 22, 53],⟨areaIndex (0,3,5),true,(108311/250000)⟩⟩,
   .regular ⟨.polynomial 48,[710, 12, 67],⟨areaIndex (0,4,9),true,(42057/100000)⟩⟩, .regular ⟨.polynomial 49,[24, 67, 679],⟨areaIndex (0,5,7),true,(326049/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[25, 14, 22],⟨areaIndex (0,5,9),true,(54163/125000)⟩⟩, .regular ⟨.polynomial 25,[32, 705, 696],⟨areaIndex (1,2,3),true,(358933/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[661, 655, 50],⟨areaIndex (1,2,5),false,(142079/250000)⟩⟩, .regular ⟨.polynomial 51,[704, 27, 26],⟨areaIndex (1,4,5),true,(392291/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(392291/1000000)⟩, ⟨areaIndex (1,2,5),false,(142079/250000)⟩, ⟨areaIndex (1,2,3),true,(358933/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(54163/125000)⟩, ⟨areaIndex (0,5,7),true,(326049/1000000)⟩, ⟨areaIndex (0,4,9),true,(42057/100000)⟩,
   ⟨areaIndex (0,3,5),true,(108311/250000)⟩, ⟨areaIndex (0,2,9),true,(456917/1000000)⟩, ⟨areaIndex (0,2,7),false,(39057/100000)⟩,
   ⟨areaIndex (0,2,4),true,(455731/1000000)⟩, ⟨areaIndex (0,2,3),true,(57181/100000)⟩, ⟨areaIndex (0,1,9),true,(455483/1000000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 85,[17, 702, 13],⟨areaIndex (1,4,9),true,(489527/1000000)⟩⟩, .regular ⟨.polynomial 58,[29, 78, 685],⟨areaIndex (1,5,7),true,(236833/500000)⟩⟩,
   .regular ⟨.polynomial 59,[30, 78, 28],⟨areaIndex (1,5,9),true,(76751/100000)⟩⟩, .regular ⟨.polynomial 72,[618, 658, 55],⟨areaIndex (3,5,9),false,(8689/20000)⟩⟩,
   .regular ⟨.polynomial 60,[18, 698, 31],⟨areaIndex (2,4,5),true,(39563/100000)⟩⟩, .regular ⟨.polynomial 86,[701, 38, 18],⟨areaIndex (2,4,9),true,(343577/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[700, 29, 690],⟨areaIndex (2,5,7),true,(86209/250000)⟩⟩, .regular ⟨.polynomial 87,[0, 659, 40],⟨areaIndex (5,7,9),false,(332249/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[31, 41, 83],⟨areaIndex (2,8,9),true,(373109/1000000)⟩⟩, .support 88 ⟨areaIndex (3,8,9), areaIndex (3,7,9), areaIndex (3,7,8), (1023/1000)⟩ [68, 65] ⟨areaIndex (3,8,9),false,(63203/200000)⟩,
   .regular ⟨.polynomial 29,[12],⟨areaIndex (1,2,5),true,(358933/1000000)⟩⟩, .regular ⟨.polynomial 73,[52],⟨areaIndex (2,4,5),false,(629623/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(629623/1000000)⟩, ⟨areaIndex (1,2,5),true,(358933/1000000)⟩, ⟨areaIndex (3,8,9),false,(63203/200000)⟩,
   ⟨areaIndex (2,8,9),true,(373109/1000000)⟩, ⟨areaIndex (5,7,9),false,(332249/1000000)⟩, ⟨areaIndex (2,5,7),true,(86209/250000)⟩,
   ⟨areaIndex (2,4,9),true,(343577/1000000)⟩, ⟨areaIndex (2,4,5),true,(39563/100000)⟩, ⟨areaIndex (3,5,9),false,(8689/20000)⟩,
   ⟨areaIndex (1,5,9),true,(76751/100000)⟩, ⟨areaIndex (1,5,7),true,(236833/500000)⟩, ⟨areaIndex (1,4,9),true,(489527/1000000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 73,[7],⟨areaIndex (2,3,4),false,(60437/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[692, 718, 729, 68, 37, 720, 702],⟨areaIndex (3,8,9),true,(72813/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,1,4, false⟩,[691, 716, 725, 33, 65, 672],⟨areaIndex (1,4,7),false,(479857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,4, false⟩,[692, 717, 726, 34, 24, 51, 669],⟨areaIndex (2,4,7),false,(280457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[693, 718, 727, 35, 47, 5, 668],⟨areaIndex (2,5,7),false,(14013/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,1,9, true⟩,[690, 50, 728, 33, 694, 51],⟨areaIndex (1,7,9),false,(55991/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[691, 51, 729, 34, 67, 59, 707],⟨areaIndex (3,4,7),true,(92219/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[692, 52, 730, 35, 736, 88, 5],⟨areaIndex (3,7,8),true,(20897/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[693, 53, 731, 36, 23, 72],⟨areaIndex (5,7,9),true,(190047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,2, false⟩,[693, 82, 737, 738, 31, 30],⟨areaIndex (0,2,8),true,(184059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[693, 82, 51, 739, 41, 730, 20],⟨areaIndex (1,7,8),true,(5141/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[694, 83, 52, 740, 34, 730, 20],⟨areaIndex (1,8,9),true,(406713/1000000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(406713/1000000)⟩, ⟨areaIndex (1,7,8),true,(5141/25000)⟩, ⟨areaIndex (0,2,8),true,(184059/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(190047/1000000)⟩, ⟨areaIndex (3,7,8),true,(20897/125000)⟩, ⟨areaIndex (3,4,7),true,(92219/500000)⟩,
   ⟨areaIndex (1,7,9),false,(55991/250000)⟩, ⟨areaIndex (2,5,7),false,(14013/31250)⟩, ⟨areaIndex (2,4,7),false,(280457/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(479857/1000000)⟩, ⟨areaIndex (3,8,9),true,(72813/500000)⟩, ⟨areaIndex (2,3,4),false,(60437/100000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[695, 84, 53, 741, 735, 711, 3],⟨areaIndex (7,8,9),true,(26641/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,4, true⟩,[638, 95, 97, 741, 704, 42],⟨areaIndex (1,4,8),false,(135441/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[695, 99, 44, 742, 699, 680],⟨areaIndex (2,8,9),false,(501807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,0,1, true⟩,[639, 711, 99, 56, 705, 673],⟨areaIndex (0,1,8),false,(289731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[640, 712, 100, 57, 33, 713, 41],⟨areaIndex (4,8,9),true,(196419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[695, 728, 737, 64, 80, 38, 78],⟨areaIndex (0,4,7),true,(357039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[696, 729, 738, 65, 85, 8, 747],⟨areaIndex (0,7,8),true,(117011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[697, 730, 739, 66, 31, 26, 722],⟨areaIndex (4,5,7),true,(10049/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[698, 731, 740, 67, 737, 46, 93],⟨areaIndex (4,7,8),true,(66969/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[692, 60, 61, 738, 35, 74, 733],⟨areaIndex (2,3,8),true,(84009/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,1,5, false⟩,[645, 718, 11, 62, 645],⟨areaIndex (1,5,8),false,(167837/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,5, false⟩,[646, 719, 12, 63, 24, 18],⟨areaIndex (2,5,8),false,(92337/500000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(92337/500000)⟩, ⟨areaIndex (1,5,8),false,(167837/500000)⟩, ⟨areaIndex (2,3,8),true,(84009/200000)⟩,
   ⟨areaIndex (4,7,8),true,(66969/500000)⟩, ⟨areaIndex (4,5,7),true,(10049/50000)⟩, ⟨areaIndex (0,7,8),true,(117011/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(357039/1000000)⟩, ⟨areaIndex (4,8,9),true,(196419/1000000)⟩, ⟨areaIndex (0,1,8),false,(289731/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(501807/1000000)⟩, ⟨areaIndex (1,4,8),false,(135441/500000)⟩, ⟨areaIndex (7,8,9),true,(26641/250000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[651, 57, 29, 735, 712, 42],⟨areaIndex (0,3,7),false,(11843/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,9, false⟩,[652, 58, 30, 736, 710, 61, 40],⟨areaIndex (0,7,9),false,(36509/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[653, 59, 31, 737, 40, 27],⟨areaIndex (1,2,7),true,(173267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,3, false⟩,[654, 60, 32, 738, 705, 748],⟨areaIndex (1,3,7),false,(185827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[655, 61, 33, 739, 738, 92],⟨areaIndex (2,7,9),true,(26947/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[656, 62, 34, 740, 28, 691],⟨areaIndex (3,4,7),false,(335629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[657, 63, 35, 741, 657],⟨areaIndex (3,5,7),false,(117291/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[658, 64, 36, 742, 31, 693],⟨areaIndex (4,5,7),false,(41099/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[659, 104, 738, 10, 46, 33],⟨areaIndex (1,2,8),true,(20303/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[660, 105, 739, 11, 660],⟨areaIndex (3,5,8),false,(78791/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, true⟩,[661, 106, 740, 12, 34, 696],⟨areaIndex (4,5,8),false,(296483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,8, true⟩,[100, 27, 70, 746, 109, 690],⟨areaIndex (4,7,8),false,(57651/200000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (4,7,8),false,(57651/200000)⟩, ⟨areaIndex (4,5,8),false,(296483/1000000)⟩, ⟨areaIndex (3,5,8),false,(78791/200000)⟩,
   ⟨areaIndex (1,2,8),true,(20303/100000)⟩, ⟨areaIndex (4,5,7),false,(41099/100000)⟩, ⟨areaIndex (3,5,7),false,(117291/250000)⟩,
   ⟨areaIndex (3,4,7),false,(335629/1000000)⟩, ⟨areaIndex (2,7,9),true,(26947/250000)⟩, ⟨areaIndex (1,3,7),false,(185827/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(173267/1000000)⟩, ⟨areaIndex (0,7,9),false,(36509/200000)⟩, ⟨areaIndex (0,3,7),false,(11843/31250)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[31, 732, 71, 742, 722, 56],⟨areaIndex (0,2,8),false,(71597/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,3, true⟩,[32, 733, 72, 743, 59, 720, 71],⟨areaIndex (0,3,8),false,(28077/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[33, 734, 73, 744, 81, 54],⟨areaIndex (0,5,8),true,(23253/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,7, true⟩,[34, 735, 74, 745, 67, 663],⟨areaIndex (0,7,8),false,(23551/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,9, true⟩,[35, 736, 75, 746, 59, 719, 763],⟨areaIndex (0,8,9),false,(275329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[36, 737, 76, 747, 54, 717],⟨areaIndex (1,2,8),false,(195753/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,3, true⟩,[37, 738, 77, 748, 56, 715, 762],⟨areaIndex (1,3,8),false,(483871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,7, true⟩,[38, 739, 78, 749, 16, 666],⟨areaIndex (1,7,8),false,(33527/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,9, true⟩,[39, 740, 79, 750, 90, 713, 38],⟨areaIndex (1,8,9),false,(569961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[40, 741, 80, 751, 45, 753],⟨areaIndex (2,4,8),false,(87293/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,7, true⟩,[41, 742, 81, 752, 41],⟨areaIndex (2,7,8),false,(16401/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[42, 743, 82, 753, 100, 750, 40],⟨areaIndex (3,4,8),true,(169491/1000000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(169491/1000000)⟩, ⟨areaIndex (2,7,8),false,(16401/62500)⟩, ⟨areaIndex (2,4,8),false,(87293/250000)⟩,
   ⟨areaIndex (1,8,9),false,(569961/1000000)⟩, ⟨areaIndex (1,7,8),false,(33527/100000)⟩, ⟨areaIndex (1,3,8),false,(483871/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(195753/500000)⟩, ⟨areaIndex (0,8,9),false,(275329/1000000)⟩, ⟨areaIndex (0,7,8),false,(23551/100000)⟩,
   ⟨areaIndex (0,5,8),true,(23253/200000)⟩, ⟨areaIndex (0,3,8),false,(28077/125000)⟩, ⟨areaIndex (0,2,8),false,(71597/200000)⟩] ++ state57

theorem steps58_checked : replay facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[43, 744, 83, 754, 760, 81],⟨areaIndex (3,5,8),true,(224313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,7, false⟩,[44, 745, 84, 755, 760, 18],⟨areaIndex (3,7,8),false,(25527/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[45, 746, 85, 756, 57, 30],⟨areaIndex (4,5,8),true,(61867/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[46, 747, 86, 757, 115, 42],⟨areaIndex (5,8,9),true,(185917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,7,9, true⟩,[47, 748, 87, 758, 23, 56],⟨areaIndex (7,8,9),false,(2151/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,9, false⟩,[717, 44, 24, 58, 720, 61],⟨areaIndex (3,7,9),false,(97491/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,9, false⟩,[718, 45, 25, 59, 720, 714],⟨areaIndex (4,7,9),false,(152427/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,5,9, false⟩,[719, 46, 26, 60, 719],⟨areaIndex (5,7,9),false,(66439/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[720, 4, 59, 762, 106, 790, 79],⟨areaIndex (0,1,8),true,(136103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[721, 5, 60, 763, 58, 66],⟨areaIndex (1,5,8),true,(175977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[722, 6, 61, 764, 685, 768],⟨areaIndex (2,3,8),false,(573641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,5,7, false⟩,[723, 7, 62, 765, 54, 50],⟨areaIndex (5,7,8),false,(159579/1000000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (5,7,8),false,(159579/1000000)⟩, ⟨areaIndex (2,3,8),false,(573641/1000000)⟩, ⟨areaIndex (1,5,8),true,(175977/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(136103/1000000)⟩, ⟨areaIndex (5,7,9),false,(66439/200000)⟩, ⟨areaIndex (4,7,9),false,(152427/500000)⟩,
   ⟨areaIndex (3,7,9),false,(97491/500000)⟩, ⟨areaIndex (7,8,9),false,(2151/12500)⟩, ⟨areaIndex (5,8,9),true,(185917/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(61867/500000)⟩, ⟨areaIndex (3,7,8),false,(25527/100000)⟩, ⟨areaIndex (3,5,8),true,(224313/1000000)⟩] ++ state58

theorem steps59_checked : replay facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,5,9, false⟩,[724, 8, 63, 766, 724],⟨areaIndex (5,8,9),false,(31871/100000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(31871/100000)⟩] ++ state59

theorem steps60_checked : replay facts clauses state59 steps60 = some state60 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(46817/500000)⟩, ⟨areaIndex (0,1,2),false,(6864498543/20000000000)⟩, ⟨areaIndex (0,1,3),true,(414789/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(681027/1000000)⟩, ⟨areaIndex (0,1,4),true,(5028/15625)⟩, ⟨areaIndex (0,1,4),false,(26551391079/50000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(223842115707/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(269483/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(103001/250000)⟩, ⟨areaIndex (0,1,8),true,(136103/1000000)⟩, ⟨areaIndex (0,1,8),false,(289731/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(455483/1000000)⟩, ⟨areaIndex (0,1,9),false,(598003302383/1000000000000)⟩, ⟨areaIndex (0,2,3),true,(57181/100000)⟩,
   ⟨areaIndex (0,2,3),false,(163704914641/200000000000)⟩, ⟨areaIndex (0,2,4),true,(455731/1000000)⟩, ⟨areaIndex (0,2,4),false,(17358211541/25000000000)⟩,
   ⟨areaIndex (0,2,5),true,(117273/500000)⟩, ⟨areaIndex (0,2,5),false,(473305672511/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(256183/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(39057/100000)⟩, ⟨areaIndex (0,2,8),true,(184059/1000000)⟩, ⟨areaIndex (0,2,8),false,(71597/200000)⟩,
   ⟨areaIndex (0,2,9),true,(456917/1000000)⟩, ⟨areaIndex (0,2,9),false,(591303167049/1000000000000)⟩, ⟨areaIndex (0,3,4),true,(14217/40000)⟩,
   ⟨areaIndex (0,3,4),false,(519188034639/1000000000000)⟩, ⟨areaIndex (0,3,5),true,(108311/250000)⟩, ⟨areaIndex (0,3,5),false,(665371/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(222627/1000000)⟩, ⟨areaIndex (0,3,7),false,(11843/31250)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),false,(28077/125000)⟩, ⟨areaIndex (0,3,9),true,(103749/500000)⟩, ⟨areaIndex (0,3,9),false,(481349/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(60567/500000)⟩, ⟨areaIndex (0,4,5),false,(439478210871/1000000000000)⟩, ⟨areaIndex (0,4,7),true,(357039/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(519113/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),false,(9787/40000)⟩,
   ⟨areaIndex (0,4,9),true,(42057/100000)⟩, ⟨areaIndex (0,4,9),false,(633600078691/1000000000000)⟩, ⟨areaIndex (0,5,7),true,(326049/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(493229/1000000)⟩, ⟨areaIndex (0,5,8),true,(23253/200000)⟩, ⟨areaIndex (0,5,8),false,(70837/250000)⟩,
   ⟨areaIndex (0,5,9),true,(54163/125000)⟩, ⟨areaIndex (0,5,9),false,(665371/1000000)⟩, ⟨areaIndex (0,7,8),true,(117011/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(23551/100000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),false,(36509/200000)⟩,
   ⟨areaIndex (0,8,9),true,(65671/500000)⟩, ⟨areaIndex (0,8,9),false,(275329/1000000)⟩, ⟨areaIndex (1,2,3),true,(358933/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(51841399/100000000)⟩, ⟨areaIndex (1,2,4),true,(302649/1000000)⟩, ⟨areaIndex (1,2,4),false,(57157/100000)⟩,
   ⟨areaIndex (1,2,5),true,(358933/1000000)⟩, ⟨areaIndex (1,2,5),false,(142079/250000)⟩, ⟨areaIndex (1,2,7),true,(173267/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(28410972833/100000000000)⟩, ⟨areaIndex (1,2,8),true,(20303/100000)⟩, ⟨areaIndex (1,2,8),false,(195753/500000)⟩,
   ⟨areaIndex (1,2,9),true,(33221/250000)⟩, ⟨areaIndex (1,2,9),false,(8325888719/25000000000)⟩, ⟨areaIndex (1,3,4),true,(92409703/250000000)⟩,
   ⟨areaIndex (1,3,4),false,(1749556287/2500000000)⟩, ⟨areaIndex (1,3,5),true,(802977778621/1000000000000)⟩, ⟨areaIndex (1,3,5),false,(987001297/1000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),false,(185827/1000000)⟩, ⟨areaIndex (1,3,8),true,(17533/62500)⟩,
   ⟨areaIndex (1,3,8),false,(483871/1000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,9),false,(6488707347/15625000000)⟩,
   ⟨areaIndex (1,4,5),true,(392291/1000000)⟩, ⟨areaIndex (1,4,5),false,(660501/1000000)⟩, ⟨areaIndex (1,4,7),true,(63421/250000)⟩,
   ⟨areaIndex (1,4,7),false,(479857/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),false,(135441/500000)⟩,
   ⟨areaIndex (1,4,9),true,(489527/1000000)⟩, ⟨areaIndex (1,4,9),false,(4807037403/6250000000)⟩, ⟨areaIndex (1,5,7),true,(236833/500000)⟩,
   ⟨areaIndex (1,5,7),false,(317157/500000)⟩, ⟨areaIndex (1,5,8),true,(175977/1000000)⟩, ⟨areaIndex (1,5,8),false,(167837/500000)⟩,
   ⟨areaIndex (1,5,9),true,(76751/100000)⟩, ⟨areaIndex (1,5,9),false,(235417272257/250000000000)⟩, ⟨areaIndex (1,7,8),true,(5141/25000)⟩,
   ⟨areaIndex (1,7,8),false,(33527/100000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,9),false,(55991/250000)⟩,
   ⟨areaIndex (1,8,9),true,(406713/1000000)⟩, ⟨areaIndex (1,8,9),false,(569961/1000000)⟩, ⟨areaIndex (2,3,4),true,(370377/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(60437/100000)⟩, ⟨areaIndex (2,3,5),true,(771339067033/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,7),false,(106951/500000)⟩, ⟨areaIndex (2,3,8),true,(84009/200000)⟩,
   ⟨areaIndex (2,3,8),false,(573641/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(3653731141/15625000000)⟩,
   ⟨areaIndex (2,4,5),true,(39563/100000)⟩, ⟨areaIndex (2,4,5),false,(629623/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),false,(280457/1000000)⟩, ⟨areaIndex (2,4,8),true,(44773/250000)⟩, ⟨areaIndex (2,4,8),false,(87293/250000)⟩,
   ⟨areaIndex (2,4,9),true,(343577/1000000)⟩, ⟨areaIndex (2,4,9),false,(72281997517/125000000000)⟩, ⟨areaIndex (2,5,7),true,(86209/250000)⟩,
   ⟨areaIndex (2,5,7),false,(14013/31250)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),false,(92337/500000)⟩,
   ⟨areaIndex (2,5,9),true,(706389/1000000)⟩, ⟨areaIndex (2,5,9),false,(196204548871/250000000000)⟩, ⟨areaIndex (2,7,8),true,(39709/250000)⟩,
   ⟨areaIndex (2,7,8),false,(16401/62500)⟩, ⟨areaIndex (2,7,9),true,(26947/250000)⟩, ⟨areaIndex (2,7,9),false,(217173462431/1000000000000)⟩,
   ⟨areaIndex (2,8,9),true,(373109/1000000)⟩, ⟨areaIndex (2,8,9),false,(501807/1000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(224370697887/1000000000000)⟩, ⟨areaIndex (3,4,7),true,(92219/500000)⟩, ⟨areaIndex (3,4,7),false,(335629/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(169491/1000000)⟩, ⟨areaIndex (3,4,8),false,(333189/1000000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),false,(9975241179/31250000000)⟩, ⟨areaIndex (3,5,7),true,(155113/500000)⟩, ⟨areaIndex (3,5,7),false,(117291/250000)⟩,
   ⟨areaIndex (3,5,8),true,(224313/1000000)⟩, ⟨areaIndex (3,5,8),false,(78791/200000)⟩, ⟨areaIndex (3,5,9),true,(20539/125000)⟩,
   ⟨areaIndex (3,5,9),false,(8689/20000)⟩, ⟨areaIndex (3,7,8),true,(20897/125000)⟩, ⟨areaIndex (3,7,8),false,(25527/100000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),false,(97491/500000)⟩, ⟨areaIndex (3,8,9),true,(72813/500000)⟩,
   ⟨areaIndex (3,8,9),false,(63203/200000)⟩, ⟨areaIndex (4,5,7),true,(10049/50000)⟩, ⟨areaIndex (4,5,7),false,(41099/100000)⟩,
   ⟨areaIndex (4,5,8),true,(61867/500000)⟩, ⟨areaIndex (4,5,8),false,(296483/1000000)⟩, ⟨areaIndex (4,5,9),true,(36987196163/250000000000)⟩,
   ⟨areaIndex (4,5,9),false,(437535506619/1000000000000)⟩, ⟨areaIndex (4,7,8),true,(66969/500000)⟩, ⟨areaIndex (4,7,8),false,(57651/200000)⟩,
   ⟨areaIndex (4,7,9),true,(142843/1000000)⟩, ⟨areaIndex (4,7,9),false,(152427/500000)⟩, ⟨areaIndex (4,8,9),true,(196419/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(194977/500000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),false,(159579/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(190047/1000000)⟩, ⟨areaIndex (5,7,9),false,(66439/200000)⟩, ⟨areaIndex (5,8,9),true,(185917/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(31871/100000)⟩, ⟨areaIndex (7,8,9),true,(26641/250000)⟩, ⟨areaIndex (7,8,9),false,(2151/12500)⟩]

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
  have hsub : exported.all (state60.contains) = true := by decide +kernel
  intro e he
  exact hb61 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmpppmStage2
