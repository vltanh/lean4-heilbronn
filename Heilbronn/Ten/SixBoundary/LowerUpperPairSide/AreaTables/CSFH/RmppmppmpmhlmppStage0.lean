module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmHLmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhlmppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((385703/1000000),(595199/1000000)), ((151389/1000000),(201211/500000)), ((347/500),(880691/1000000)), ((127739/200000),(907/1000)), ((347/500),(880691/1000000)), ((98813/125000),(1)), ((44223/200000),(236059/500000)), ((6533/50000),(85041/250000)), ((259837/500000),(787691/1000000)), ((266759/1000000),(570493/1000000)), ((32201/200000),(70551/200000)), ((649823/1000000),(892027/1000000)), ((167911/200000),(1)), ((15939/125000),(444453/1000000))]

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
   Bracket.fact (0,2,6) false, Bracket.fact (1,4,6) true, Bracket.fact (1,6,8) true,
   Bracket.fact (1,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true,
   Bracket.fact (0,3,6) false, Bracket.fact (0,6,7) true, Bracket.fact (0,6,8) true,
   Bracket.fact (0,6,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,6,7) false,
   Bracket.fact (2,6,8) false, Bracket.fact (3,5,6) true, Bracket.fact (3,6,8) false,
   Bracket.fact (4,6,8) false, Bracket.fact (4,6,9) true, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,8) true, Bracket.fact (5,6,9) true, Bracket.fact (6,8,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (6,7,9) false, Bracket.fact (1,5,6) false,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (4,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(49586692967/62500000000)⟩, ⟨areaIndex (4,5,7),false,(645758749531/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(158881877/200000000)⟩,
   ⟨areaIndex (2,4,5),false,(880691/1000000)⟩, ⟨areaIndex (2,3,5),false,(467729/500000)⟩, ⟨areaIndex (1,8,9),false,(151151553821/200000000000)⟩,
   ⟨areaIndex (1,6,9),false,(283856962863/1000000000000)⟩, ⟨areaIndex (1,5,9),false,(915896295217/1000000000000)⟩, ⟨areaIndex (1,5,8),false,(336409075503/1000000000000)⟩,
   ⟨areaIndex (1,4,9),false,(97427698271/125000000000)⟩, ⟨areaIndex (1,4,8),false,(668045861263/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(880691/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(20671315349/31250000000)⟩, ⟨areaIndex (1,3,5),false,(985920823/1000000000)⟩, ⟨areaIndex (1,2,8),false,(325278537577/500000000000)⟩,
   ⟨areaIndex (1,2,5),false,(364651/500000)⟩, ⟨areaIndex (1,2,3),false,(330738457/500000000)⟩, ⟨areaIndex (0,8,9),false,(119480433241/200000000000)⟩,
   ⟨areaIndex (0,5,9),false,(614297/1000000)⟩, ⟨areaIndex (0,4,5),false,(541005839227/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(24359/31250)⟩,
   ⟨areaIndex (0,3,5),false,(614297/1000000)⟩, ⟨areaIndex (0,2,4),false,(880691/1000000)⟩, ⟨areaIndex (0,2,3),false,(869799334491/1000000000000)⟩,
   ⟨areaIndex (0,1,9),false,(286188856903/500000000000)⟩, ⟨areaIndex (0,1,7),false,(3720741431/8000000000)⟩, ⟨areaIndex (0,1,5),false,(123603313667/500000000000)⟩,
   ⟨areaIndex (0,1,4),false,(687087230531/1000000000000)⟩, ⟨areaIndex (0,1,2),false,(217039910549/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,9),true,(279/1000)⟩, ⟨areaIndex (4,8,9),true,(20529364603/100000000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,6),true,(29180415581/250000000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,6),true,(279/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(119309/1000000)⟩, ⟨areaIndex (1,8,9),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(279/1000)⟩, ⟨areaIndex (1,6,8),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,8),true,(368807983853/1000000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(364706359301/500000000000)⟩,
   ⟨areaIndex (1,3,4),true,(163788017/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(10149493057/100000000000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(88894085511/200000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(130200665509/1000000000000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(70159931/125000000)⟩, ⟨areaIndex (0,1,8),true,(20416994839/200000000000)⟩,
   ⟨areaIndex (0,1,7),true,(279/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(1656262523/3906250000)⟩, ⟨areaIndex (0,1,2),true,(279/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (49586692967/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (645758749531/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (158881877/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (880691/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (467729/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (151151553821/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,6,9) false false
      [((-1),[6, 13]), ((1),[1, 13]), ((1),[7, 12]), ((-1),[1, 7])] (283856962863/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (915896295217/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (336409075503/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (97427698271/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,8) true false
      [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1])] (668045861263/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (880691/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (20671315349/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (985920823/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (325278537577/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (364651/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (330738457/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (119480433241/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (614297/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (541005839227/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (24359/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (614297/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (880691/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (869799334491/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (286188856903/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (3720741431/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (123603313667/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (687087230531/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (217039910549/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,8,9) true true
      [((-1),[10, 13]), ((1),[10]), ((1),[4, 13]), ((1),[11, 12]), ((-1),[4, 11]), ((-1),[12])] (20529364603/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,6) true true
      [((-1),[4, 7]), ((1),[3, 4]), ((1),[7]), ((1),[6]), ((-1),[]), ((-1),[3, 6])] (29180415581/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (119309/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (368807983853/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (364706359301/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (163788017/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (10149493057/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (88894085511/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (130200665509/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (347/500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (70159931/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (20416994839/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (1656262523/3906250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (1,8,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (3,5,9) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (4,5,9) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,0,2,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨1,0,5,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨1,3,4,5,6⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨1,3,4,5,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨1,4,5,6,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨1,4,6,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨7,0,1,8,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨8,0,1,2,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨8,1,3,5,7⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨8,1,4,5,9⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨9,0,1,2,8⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨9,0,1,7,8⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨9,0,3,5,7⟩

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 0 2 1 3 6 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 0 2 1 4 6 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 0 6 1 2 8 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 0 7 1 2 8 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 0 9 1 6 7 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 1 2 0 7 8 9

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 1 3 0 5 7 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 1 3 5 6 7 9

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 1 5 0 2 4 6

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 1 6 0 7 8 9

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 1 6 2 3 4 5

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 1 6 2 4 5 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 1 7 0 2 3 4

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 1 9 0 2 5 6

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 1 9 2 5 7 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 2 5 0 3 4 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 2 5 3 4 6 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 5 8 0 1 3 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 6 7 1 2 8 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (0,1,4,6)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (0,1,6,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (0,3,5,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (0,3,7,9)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (0,5,7,9)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (0,7,8,9)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (1,2,3,7)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (1,2,4,7)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (1,2,5,6)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (1,3,6,8)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (1,3,7,9)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (1,4,5,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (1,4,6,8)

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (1,5,6,7)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (1,6,7,8)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (1,7,8,9)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (2,3,6,7)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (2,5,7,9)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (3,5,7,8)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (3,5,8,9)

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .affine (3,6,7,9)

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (4,5,8,9)

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (4,6,7,9)

def clause66 : Clause := [(relation66.index facts false).getD []]

def terms67 : SignedPoly := [((1),[(0,1,4),(0,1,7)]), ((-1023/1000),[(0,1,4)]), ((-1023/1000),[(0,4,7)])]

def clause67 : Clause := [(terms67.index facts).getD []]

theorem clause67_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause67).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms67 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 4) (c := 3) (d := 7) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms67,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms68 : SignedPoly := [((1),[(1,7,8),(0,1,7)]), ((-1023/1000),[(1,7,8)]), ((1023/1000),[(0,7,8)])]

def clause68 : Clause := [(terms68.index facts).getD []]

theorem clause68_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause68).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms68 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 8) (c := 5) (d := 0) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms68,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms69 : SignedPoly := [((1),[(0,1,7),(1,7,8)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,1,8)])]

def clause69 : Clause := [(terms69.index facts).getD []]

theorem clause69_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause69).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms69 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 8) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms69,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms70 : SignedPoly := [((1),[(1,4,8),(1,7,8)]), ((-1023/1000),[(1,4,8)]), ((-1023/1000),[(4,7,8)])]

def clause70 : Clause := [(terms70.index facts).getD []]

theorem clause70_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause70).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms70 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 3) (d := 7) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms70,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms71 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause71 : Clause := [(terms71.index facts).getD []]

theorem clause71_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause71).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms71 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms71,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms72 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause72 : Clause := [(terms72.index facts).getD []]

theorem clause72_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause72).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms72 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms72,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms73 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((-1),[(1,6,8)]), ((-1),[(5,6,8)])]

def clause73 : Clause := [(terms73.index facts).getD []]

theorem clause73_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause73).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms73 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 1 6 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms73,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms74 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((1),[(1,6,7)]), ((1),[(6,7,9)])]

def clause74 : Clause := [(terms74.index facts).getD []]

theorem clause74_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause74).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms74 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 9 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms74,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms75 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,8,9)]), ((1),[(1,6,7)]), ((1),[(6,7,9)])]

def clause75 : Clause := [(terms75.index facts).getD []]

theorem clause75_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause75).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms75 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 8 1 9 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms75,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation76 : Relation := .fan (0,1,4) 6

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .fan (0,1,7) 6

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .fan (0,1,9) 6

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .fan (0,8,9) 7

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .fan (1,3,8) 6

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .fan (1,4,8) 6

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .fan (1,4,9) 7

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .fan (1,5,7) 6

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .fan (1,7,8) 6

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .fan (2,4,6) 7

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .fan (3,5,7) 8

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .fan (3,6,9) 7

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .fan (4,5,7) 8

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨1,0,4,6,8⟩

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .plucker ⟨6,0,2,8,9⟩

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .plucker ⟨6,1,2,4,8⟩

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .plucker ⟨7,4,5,6,9⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .plucker ⟨9,1,6,7,8⟩

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .plucker ⟨9,3,5,6,7⟩

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .six 0 9 3 5 6 7

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .six 1 4 3 5 7 8

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .six 1 7 2 3 4 5

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .six 1 8 0 2 6 9

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .six 1 8 0 5 7 9

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .six 2 5 3 4 6 8

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .six 2 6 0 1 7 9

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .six 2 6 0 1 8 9

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .six 2 7 1 5 8 9

def clause104 : Clause := [(relation104.index facts false).getD []]

def relation105 : Relation := .six 3 5 1 4 8 9

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .six 4 6 1 3 7 8

def clause106 : Clause := [(relation106.index facts false).getD []]

def relation107 : Relation := .six 5 9 0 1 3 7

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .six 6 9 2 3 4 7

def clause108 : Clause := [(relation108.index facts false).getD []]

def relation109 : Relation := .six 7 8 0 1 5 9

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .affine (0,1,6,7)

def clause110 : Clause := [(relation110.index facts false).getD []]

def relation111 : Relation := .affine (1,2,6,8)

def clause111 : Clause := [(relation111.index facts false).getD []]

def relation112 : Relation := .affine (1,4,7,9)

def clause112 : Clause := [(relation112.index facts true).getD []]

def relation113 : Relation := .affine (1,5,6,9)

def clause113 : Clause := [(relation113.index facts true).getD []]

def relation114 : Relation := .affine (4,5,6,8)

def clause114 : Clause := [(relation114.index facts true).getD []]

def terms115 : SignedPoly := [((1),[(1,7,8),(1,4,8)]), ((-1023/1000),[(1,7,8)]), ((-1023/1000),[(1,4,7)])]

def clause115 : Clause := [(terms115.index facts).getD []]

theorem clause115_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause115).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms115 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 7) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms115,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation116 : Relation := .fan (1,2,8) 6

def clause116 : Clause := [(relation116.index facts true).getD []]

def relation117 : Relation := .fan (1,4,5) 8

def clause117 : Clause := [(relation117.index facts true).getD []]

def relation118 : Relation := .fan (2,8,9) 7

def clause118 : Clause := [(relation118.index facts false).getD []]

def relation119 : Relation := .fan (3,5,6) 8

def clause119 : Clause := [(relation119.index facts true).getD []]

def relation120 : Relation := .plucker ⟨1,3,4,6,8⟩

def clause120 : Clause := [(relation120.index facts false).getD []]

def relation121 : Relation := .plucker ⟨5,1,4,7,8⟩

def clause121 : Clause := [(relation121.index facts false).getD []]

def relation122 : Relation := .plucker ⟨6,1,3,8,9⟩

def clause122 : Clause := [(relation122.index facts true).getD []]

def relation123 : Relation := .plucker ⟨7,3,5,6,9⟩

def clause123 : Clause := [(relation123.index facts false).getD []]

def relation124 : Relation := .plucker ⟨8,1,2,5,7⟩

def clause124 : Clause := [(relation124.index facts false).getD []]

def relation125 : Relation := .plucker ⟨8,1,3,4,5⟩

def clause125 : Clause := [(relation125.index facts true).getD []]

def relation126 : Relation := .plucker ⟨8,1,4,5,7⟩

def clause126 : Clause := [(relation126.index facts false).getD []]

def relation127 : Relation := .plucker ⟨9,1,5,7,8⟩

def clause127 : Clause := [(relation127.index facts true).getD []]

def relation128 : Relation := .plucker ⟨9,2,6,7,8⟩

def clause128 : Clause := [(relation128.index facts false).getD []]

def relation129 : Relation := .six 1 6 3 4 5 7

def clause129 : Clause := [(relation129.index facts true).getD []]

def relation130 : Relation := .six 3 7 0 5 6 9

def clause130 : Clause := [(relation130.index facts true).getD []]

def relation131 : Relation := .six 4 7 0 5 6 9

def clause131 : Clause := [(relation131.index facts true).getD []]

def relation132 : Relation := .six 4 8 1 3 5 7

def clause132 : Clause := [(relation132.index facts true).getD []]

def relation133 : Relation := .six 5 7 0 3 4 8

def clause133 : Clause := [(relation133.index facts false).getD []]

def relation134 : Relation := .six 6 9 2 5 7 8

def clause134 : Clause := [(relation134.index facts false).getD []]

def relation135 : Relation := .affine (0,4,7,9)

def clause135 : Clause := [(relation135.index facts true).getD []]

def relation136 : Relation := .affine (2,3,5,7)

def clause136 : Clause := [(relation136.index facts true).getD []]

def relation137 : Relation := .affine (2,3,5,8)

def clause137 : Clause := [(relation137.index facts true).getD []]

def relation138 : Relation := .affine (2,7,8,9)

def clause138 : Clause := [(relation138.index facts false).getD []]

def relation139 : Relation := .affine (4,5,7,8)

def clause139 : Clause := [(relation139.index facts true).getD []]

def relation140 : Relation := .fan (1,5,9) 7

def clause140 : Clause := [(relation140.index facts false).getD []]

def relation141 : Relation := .fan (1,8,9) 6

def clause141 : Clause := [(relation141.index facts false).getD []]

def relation142 : Relation := .fan (2,4,8) 7

def clause142 : Clause := [(relation142.index facts true).getD []]

def relation143 : Relation := .fan (2,5,9) 7

def clause143 : Clause := [(relation143.index facts false).getD []]

def relation144 : Relation := .fan (4,5,6) 8

def clause144 : Clause := [(relation144.index facts true).getD []]

def relation145 : Relation := .fan (4,6,9) 7

def clause145 : Clause := [(relation145.index facts true).getD []]

def relation146 : Relation := .plucker ⟨0,2,5,6,9⟩

def clause146 : Clause := [(relation146.index facts true).getD []]

def relation147 : Relation := .plucker ⟨1,0,4,6,7⟩

def clause147 : Clause := [(relation147.index facts true).getD []]

def relation148 : Relation := .plucker ⟨1,3,6,7,8⟩

def clause148 : Clause := [(relation148.index facts false).getD []]

def relation149 : Relation := .plucker ⟨1,4,6,7,8⟩

def clause149 : Clause := [(relation149.index facts false).getD []]

def relation150 : Relation := .plucker ⟨2,3,4,8,9⟩

def clause150 : Clause := [(relation150.index facts true).getD []]

def relation151 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause151 : Clause := [(relation151.index facts true).getD []]

def relation152 : Relation := .plucker ⟨4,1,5,7,8⟩

def clause152 : Clause := [(relation152.index facts true).getD []]

def relation153 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause153 : Clause := [(relation153.index facts false).getD []]

def relation154 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause154 : Clause := [(relation154.index facts false).getD []]

def relation155 : Relation := .plucker ⟨5,4,6,7,8⟩

def clause155 : Clause := [(relation155.index facts true).getD []]

def relation156 : Relation := .plucker ⟨6,0,1,7,8⟩

def clause156 : Clause := [(relation156.index facts true).getD []]

def relation157 : Relation := .plucker ⟨6,0,2,5,9⟩

def clause157 : Clause := [(relation157.index facts false).getD []]

def relation158 : Relation := .plucker ⟨6,1,2,7,8⟩

def clause158 : Clause := [(relation158.index facts true).getD []]

def relation159 : Relation := .plucker ⟨6,1,4,5,8⟩

def clause159 : Clause := [(relation159.index facts true).getD []]

def relation160 : Relation := .plucker ⟨6,1,4,8,9⟩

def clause160 : Clause := [(relation160.index facts true).getD []]

def relation161 : Relation := .plucker ⟨6,1,7,8,9⟩

def clause161 : Clause := [(relation161.index facts true).getD []]

def relation162 : Relation := .plucker ⟨6,3,4,7,8⟩

def clause162 : Clause := [(relation162.index facts false).getD []]

def relation163 : Relation := .plucker ⟨6,4,7,8,9⟩

def clause163 : Clause := [(relation163.index facts false).getD []]

def relation164 : Relation := .plucker ⟨7,1,3,4,8⟩

def clause164 : Clause := [(relation164.index facts true).getD []]

def relation165 : Relation := .plucker ⟨7,5,6,8,9⟩

def clause165 : Clause := [(relation165.index facts false).getD []]

def relation166 : Relation := .plucker ⟨8,0,2,6,7⟩

def clause166 : Clause := [(relation166.index facts true).getD []]

def relation167 : Relation := .plucker ⟨8,1,5,6,9⟩

def clause167 : Clause := [(relation167.index facts true).getD []]

def relation168 : Relation := .plucker ⟨8,2,4,6,7⟩

def clause168 : Clause := [(relation168.index facts true).getD []]

def relation169 : Relation := .plucker ⟨8,2,5,6,7⟩

def clause169 : Clause := [(relation169.index facts false).getD []]

def relation170 : Relation := .plucker ⟨8,2,6,7,9⟩

def clause170 : Clause := [(relation170.index facts true).getD []]

def relation171 : Relation := .plucker ⟨8,3,4,5,6⟩

def clause171 : Clause := [(relation171.index facts false).getD []]

def relation172 : Relation := .plucker ⟨9,0,1,5,7⟩

def clause172 : Clause := [(relation172.index facts false).getD []]

def relation173 : Relation := .plucker ⟨9,0,1,6,8⟩

def clause173 : Clause := [(relation173.index facts false).getD []]

def relation174 : Relation := .plucker ⟨9,0,2,6,8⟩

def clause174 : Clause := [(relation174.index facts false).getD []]

def relation175 : Relation := .plucker ⟨9,1,2,6,8⟩

def clause175 : Clause := [(relation175.index facts true).getD []]

def relation176 : Relation := .six 0 1 2 4 5 8

def clause176 : Clause := [(relation176.index facts true).getD []]

def relation177 : Relation := .six 0 5 1 6 8 9

def clause177 : Clause := [(relation177.index facts true).getD []]

def relation178 : Relation := .six 0 9 4 5 6 7

def clause178 : Clause := [(relation178.index facts false).getD []]

def relation179 : Relation := .six 1 5 0 2 6 7

def clause179 : Clause := [(relation179.index facts false).getD []]

def relation180 : Relation := .six 1 5 0 2 6 9

def clause180 : Clause := [(relation180.index facts false).getD []]

def relation181 : Relation := .six 1 5 0 2 8 9

def clause181 : Clause := [(relation181.index facts false).getD []]

def relation182 : Relation := .six 1 5 0 6 8 9

def clause182 : Clause := [(relation182.index facts false).getD []]

def relation183 : Relation := .six 1 6 3 4 5 9

def clause183 : Clause := [(relation183.index facts true).getD []]

def relation184 : Relation := .six 1 6 3 4 7 8

def clause184 : Clause := [(relation184.index facts false).getD []]

def relation185 : Relation := .six 1 8 0 4 6 9

def clause185 : Clause := [(relation185.index facts true).getD []]

def relation186 : Relation := .six 1 8 2 4 5 9

def clause186 : Clause := [(relation186.index facts false).getD []]

def relation187 : Relation := .six 1 8 4 5 6 9

def clause187 : Clause := [(relation187.index facts false).getD []]

def relation188 : Relation := .six 1 9 0 2 6 7

def clause188 : Clause := [(relation188.index facts true).getD []]

def relation189 : Relation := .six 1 9 0 2 6 8

def clause189 : Clause := [(relation189.index facts true).getD []]

def relation190 : Relation := .six 2 5 1 3 4 7

def clause190 : Clause := [(relation190.index facts true).getD []]

def relation191 : Relation := .six 2 5 1 4 7 8

def clause191 : Clause := [(relation191.index facts false).getD []]

def relation192 : Relation := .six 2 6 1 4 7 8

def clause192 : Clause := [(relation192.index facts false).getD []]

def relation193 : Relation := .six 4 6 0 5 7 9

def clause193 : Clause := [(relation193.index facts false).getD []]

def relation194 : Relation := .six 4 6 0 7 8 9

def clause194 : Clause := [(relation194.index facts true).getD []]

def relation195 : Relation := .six 5 7 0 2 4 6

def clause195 : Clause := [(relation195.index facts false).getD []]

def relation196 : Relation := .six 7 8 0 2 4 6

def clause196 : Clause := [(relation196.index facts true).getD []]

def relation197 : Relation := .affine (0,2,4,6)

def clause197 : Clause := [(relation197.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130, clause131, clause132, clause133, clause134, clause135, clause136, clause137, clause138, clause139, clause140, clause141, clause142, clause143, clause144, clause145, clause146, clause147, clause148, clause149, clause150, clause151, clause152, clause153, clause154, clause155, clause156, clause157, clause158, clause159, clause160, clause161, clause162, clause163, clause164, clause165, clause166, clause167, clause168, clause169, clause170, clause171, clause172, clause173, clause174, clause175, clause176, clause177, clause178, clause179, clause180, clause181, clause182, clause183, clause184, clause185, clause186, clause187, clause188, clause189, clause190, clause191, clause192, clause193, clause194, clause195, clause196, clause197]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   clause67_holds S hs,
   clause68_holds S hs,
   clause69_holds S hs,
   clause70_holds S hs,
   clause71_holds S hs,
   clause72_holds S hs,
   clause73_holds S hs,
   clause74_holds S hs,
   clause75_holds S hs,
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 true (by decide) (by decide +kernel),
   clause115_holds S hs,
   UpperPairSidePair.equation_clause hs relation116 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation124 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation125 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation126 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation127 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation128 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation129 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation130 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation131 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation132 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation133 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation134 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation135 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation136 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation137 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation138 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation139 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation140 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation141 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation142 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation143 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation144 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation145 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation146 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation147 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation148 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation149 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation150 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation151 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation152 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation153 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation154 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation155 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation156 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation157 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation158 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation159 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation160 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation161 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation162 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation163 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation164 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation165 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation166 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation167 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation168 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation169 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation170 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation171 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation172 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation173 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation174 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation175 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation176 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation177 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation178 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation179 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation180 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation181 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation182 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation183 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation184 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation185 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation186 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation187 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation188 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation189 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation190 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation191 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation192 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation193 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation194 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation195 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation196 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation197 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[76, 73, 32],⟨areaIndex (0,5,9),true,(143747/500000)⟩⟩, .regular ⟨.polynomial 1,[6, 58, 30],⟨areaIndex (1,7,9),false,(191879/500000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 50, 38],⟨areaIndex (2,4,8),false,(694691/1000000)⟩⟩, .regular ⟨.polynomial 3,[5, 41, 34],⟨areaIndex (3,8,9),false,(60841/100000)⟩⟩,
   .regular ⟨.polynomial 4,[40, 39, 35],⟨areaIndex (4,5,9),true,(391293/1000000)⟩⟩, .regular ⟨.polynomial 4,[5, 41, 36],⟨areaIndex (4,8,9),false,(151847/250000)⟩⟩,
   .regular ⟨.polynomial 5,[97, 86, 95, 90, 33],⟨areaIndex (0,2,5),true,(103613/500000)⟩⟩, .regular ⟨.polynomial 6,[98, 63, 93, 77, 21],⟨areaIndex (0,1,9),true,(9757/31250)⟩⟩,
   .regular ⟨.polynomial 6,[99, 64, 94, 78, 32],⟨areaIndex (1,2,8),true,(35487/100000)⟩⟩, .regular ⟨.polynomial 7,[98, 65, 1, 70, 16],⟨areaIndex (0,1,8),true,(102171/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[79, 72, 78, 73, 21],⟨areaIndex (1,3,6),true,(94321/1000000)⟩⟩, .regular ⟨.polynomial 9,[80, 71, 76, 75, 24],⟨areaIndex (1,4,9),true,(311683/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(311683/1000000)⟩, ⟨areaIndex (1,3,6),true,(94321/1000000)⟩, ⟨areaIndex (0,1,8),true,(102171/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(35487/100000)⟩, ⟨areaIndex (0,1,9),true,(9757/31250)⟩, ⟨areaIndex (0,2,5),true,(103613/500000)⟩,
   ⟨areaIndex (4,8,9),false,(151847/250000)⟩, ⟨areaIndex (4,5,9),true,(391293/1000000)⟩, ⟨areaIndex (3,8,9),false,(60841/100000)⟩,
   ⟨areaIndex (2,4,8),false,(694691/1000000)⟩, ⟨areaIndex (1,7,9),false,(191879/500000)⟩, ⟨areaIndex (0,5,9),true,(143747/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[76, 70, 75, 73, 22],⟨areaIndex (1,5,6),true,(109559/1000000)⟩⟩, .regular ⟨.polynomial 11,[76, 69, 1, 71, 19],⟨areaIndex (1,4,8),true,(329491/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[77, 70, 2, 72, 24],⟨areaIndex (1,6,9),true,(140003/1000000)⟩⟩, .regular ⟨.polynomial 12,[70, 62, 67, 66, 19],⟨areaIndex (2,4,9),true,(52289/500000)⟩⟩,
   .regular ⟨.polynomial 13,[67, 62, 65, 64, 13],⟨areaIndex (2,5,7),true,(105357/1000000)⟩⟩, .regular ⟨.polynomial 14,[85, 48, 77, 55, 19],⟨areaIndex (1,5,8),true,(41659/250000)⟩⟩,
   .regular ⟨.polynomial 14,[86, 49, 78, 56, 26],⟨areaIndex (3,5,9),true,(393501/1000000)⟩⟩, .regular ⟨.polynomial 15,[70, 52, 2, 55, 20],⟨areaIndex (2,5,8),true,(1439/12500)⟩⟩,
   .regular ⟨.polynomial 16,[107, 49, 93, 77, 18],⟨areaIndex (0,7,8),true,(5409/40000)⟩⟩, .regular ⟨.polynomial 17,[11, 65, 93, 12, 26],⟨areaIndex (0,2,8),true,(168723/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[88, 55, 79, 60, 30],⟨areaIndex (3,7,8),true,(35817/200000)⟩⟩, .regular ⟨.polynomial 19,[89, 54, 79, 61, 31],⟨areaIndex (3,8,9),true,(73453/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(73453/250000)⟩, ⟨areaIndex (3,7,8),true,(35817/200000)⟩, ⟨areaIndex (0,2,8),true,(168723/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(5409/40000)⟩, ⟨areaIndex (2,5,8),true,(1439/12500)⟩, ⟨areaIndex (3,5,9),true,(393501/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(41659/250000)⟩, ⟨areaIndex (2,5,7),true,(105357/1000000)⟩, ⟨areaIndex (2,4,9),true,(52289/500000)⟩,
   ⟨areaIndex (1,6,9),true,(140003/1000000)⟩, ⟨areaIndex (1,4,8),true,(329491/1000000)⟩, ⟨areaIndex (1,5,6),true,(109559/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 19,[32, 20, 90, 55, 80],⟨areaIndex (3,5,8),false,(122749/500000)⟩⟩, .regular ⟨.polynomial 20,[11, 56, 81, 61, 33],⟨areaIndex (4,8,9),true,(282943/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[34, 20, 12, 57, 82],⟨areaIndex (4,5,8),false,(7821/31250)⟩⟩, .regular ⟨.polynomial 21,[19, 71, 99, 97, 32],⟨areaIndex (0,2,9),true,(74797/500000)⟩⟩,
   .regular ⟨.polynomial 22,[20, 57, 101, 84, 45],⟨areaIndex (1,7,9),true,(78321/500000)⟩⟩, .regular ⟨.polynomial 23,[110, 61, 102, 10, 47],⟨areaIndex (3,7,9),true,(101811/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[108, 62, 103, 25, 48],⟨areaIndex (4,7,9),true,(1977/15625)⟩⟩, .regular ⟨.polynomial 25,[20, 9, 89, 116, 97, 114, 59],⟨areaIndex (3,6,8),true,(235929/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[95, 10, 90, 116, 18, 115, 60],⟨areaIndex (4,6,8),true,(255427/1000000)⟩⟩, .regular ⟨.polynomial 27,[77, 121, 89, 116, 103, 107, 47],⟨areaIndex (0,6,9),true,(152389/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[25, 107, 78, 121, 104, 13, 39],⟨areaIndex (0,2,7),true,(81653/500000)⟩⟩, .regular ⟨.polynomial 29,[94, 107, 92, 1, 93, 108, 59],⟨areaIndex (6,7,8),true,(134723/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(134723/1000000)⟩, ⟨areaIndex (0,2,7),true,(81653/500000)⟩, ⟨areaIndex (0,6,9),true,(152389/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(255427/1000000)⟩, ⟨areaIndex (3,6,8),true,(235929/1000000)⟩, ⟨areaIndex (4,7,9),true,(1977/15625)⟩,
   ⟨areaIndex (3,7,9),true,(101811/1000000)⟩, ⟨areaIndex (1,7,9),true,(78321/500000)⟩, ⟨areaIndex (0,2,9),true,(74797/500000)⟩,
   ⟨areaIndex (4,5,8),false,(7821/31250)⟩, ⟨areaIndex (4,8,9),true,(282943/1000000)⟩, ⟨areaIndex (3,5,8),false,(122749/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 30,[15, 106, 65, 127, 109, 27, 53],⟨areaIndex (1,2,7),true,(7483/62500)⟩⟩, .regular ⟨.polynomial 31,[69, 127, 110, 105, 36, 104, 49],⟨areaIndex (0,5,7),true,(101291/500000)⟩⟩,
   .regular ⟨.polynomial 32,[68, 106, 70, 27, 72, 105, 50],⟨areaIndex (5,6,7),true,(155037/1000000)⟩⟩, .regular ⟨.polynomial 33,[123, 26, 89, 128, 122, 103, 54],⟨areaIndex (0,4,6),true,(228331/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[69, 128, 112, 99, 113, 98, 46],⟨areaIndex (0,7,8),true,(152347/1000000)⟩⟩, .regular ⟨.polynomial 35,[96, 28, 84, 112, 95, 104, 44],⟨areaIndex (1,3,6),true,(24487/250000)⟩⟩,
   .regular ⟨.polynomial 36,[93, 100, 78, 113, 22, 105, 39],⟨areaIndex (1,5,6),true,(120769/1000000)⟩⟩, .regular ⟨.polynomial 37,[98, 130, 125, 6, 127, 110, 66],⟨areaIndex (1,4,7),true,(26079/200000)⟩⟩,
   .regular ⟨.polynomial 38,[37, 29, 121, 114, 127, 104, 68],⟨areaIndex (2,5,6),true,(178559/1000000)⟩⟩, .regular ⟨.polynomial 39,[78, 115, 91, 105, 25, 16, 50],⟨areaIndex (2,5,7),true,(1886/15625)⟩⟩,
   .regular ⟨.polynomial 40,[128, 26, 86, 39, 125, 100, 49],⟨areaIndex (0,3,8),true,(112187/1000000)⟩⟩, .regular ⟨.polynomial 41,[89, 1, 84, 98, 88, 2, 51],⟨areaIndex (4,6,7),true,(101807/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(101807/1000000)⟩, ⟨areaIndex (0,3,8),true,(112187/1000000)⟩, ⟨areaIndex (2,5,7),true,(1886/15625)⟩,
   ⟨areaIndex (2,5,6),true,(178559/1000000)⟩, ⟨areaIndex (1,4,7),true,(26079/200000)⟩, ⟨areaIndex (1,5,6),true,(120769/1000000)⟩,
   ⟨areaIndex (1,3,6),true,(24487/250000)⟩, ⟨areaIndex (0,7,8),true,(152347/1000000)⟩, ⟨areaIndex (0,4,6),true,(228331/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(155037/1000000)⟩, ⟨areaIndex (0,5,7),true,(101291/500000)⟩, ⟨areaIndex (1,2,7),true,(7483/62500)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 42,[138, 81, 115, 123, 135, 86, 56],⟨areaIndex (0,3,7),true,(110027/500000)⟩⟩, .regular ⟨.polynomial 43,[40, 79, 93, 108, 119, 13, 54],⟨areaIndex (2,6,7),true,(94579/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[138, 10, 113],⟨areaIndex (0,1,4),true,(414331/1000000)⟩⟩, .regular ⟨.polynomial 45,[139, 17, 36],⟨areaIndex (0,1,9),true,(24087/62500)⟩⟩,
   .regular ⟨.polynomial 46,[5, 127, 90],⟨areaIndex (0,3,5),true,(298187/1000000)⟩⟩, .regular ⟨.polynomial 47,[4, 126, 23],⟨areaIndex (0,3,9),true,(82973/200000)⟩⟩,
   .regular ⟨.polynomial 48,[16, 127, 86],⟨areaIndex (0,5,9),true,(194291/500000)⟩⟩, .regular ⟨.polynomial 49,[14, 128, 84],⟨areaIndex (0,8,9),true,(338347/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[19, 123, 109],⟨areaIndex (1,2,3),true,(4777/15625)⟩⟩, .regular ⟨.polynomial 51,[20, 13, 106],⟨areaIndex (1,2,4),true,(343123/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[129, 15, 13],⟨areaIndex (1,2,5),true,(49041/125000)⟩⟩, .regular ⟨.polynomial 53,[17, 117, 27],⟨areaIndex (1,3,8),true,(426877/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(426877/1000000)⟩, ⟨areaIndex (1,2,5),true,(49041/125000)⟩, ⟨areaIndex (1,2,4),true,(343123/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(4777/15625)⟩, ⟨areaIndex (0,8,9),true,(338347/1000000)⟩, ⟨areaIndex (0,5,9),true,(194291/500000)⟩,
   ⟨areaIndex (0,3,9),true,(82973/200000)⟩, ⟨areaIndex (0,3,5),true,(298187/1000000)⟩, ⟨areaIndex (0,1,9),true,(24087/62500)⟩,
   ⟨areaIndex (0,1,4),true,(414331/1000000)⟩, ⟨areaIndex (2,6,7),true,(94579/1000000)⟩, ⟨areaIndex (0,3,7),true,(110027/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 54,[127, 31, 30],⟨areaIndex (1,3,9),true,(351453/1000000)⟩⟩, .regular ⟨.polynomial 55,[72, 43, 97],⟨areaIndex (1,4,8),false,(124211/200000)⟩⟩,
   .regular ⟨.polynomial 56,[125, 120, 29],⟨areaIndex (1,4,8),true,(441427/1000000)⟩⟩, .regular ⟨.polynomial 57,[20, 122, 24],⟨areaIndex (1,5,7),true,(184403/500000)⟩⟩,
   .regular ⟨.polynomial 58,[123, 122, 28],⟨areaIndex (1,7,8),true,(320723/1000000)⟩⟩, .regular ⟨.polynomial 59,[36, 70, 94],⟨areaIndex (1,7,8),false,(126529/250000)⟩⟩,
   .regular ⟨.polynomial 60,[119, 16, 103],⟨areaIndex (2,3,6),true,(280579/1000000)⟩⟩, .regular ⟨.polynomial 61,[21, 112, 99],⟨areaIndex (2,5,9),true,(19169/62500)⟩⟩,
   .regular ⟨.polynomial 62,[106, 45, 101],⟨areaIndex (3,5,7),true,(73017/200000)⟩⟩, .regular ⟨.polynomial 63,[107, 45, 100],⟨areaIndex (3,5,9),true,(119953/250000)⟩⟩,
   .regular ⟨.polynomial 64,[107, 40, 100],⟨areaIndex (3,6,9),true,(287811/1000000)⟩⟩, .regular ⟨.polynomial 65,[107, 45, 102],⟨areaIndex (4,5,9),true,(468943/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(468943/1000000)⟩, ⟨areaIndex (3,6,9),true,(287811/1000000)⟩, ⟨areaIndex (3,5,9),true,(119953/250000)⟩,
   ⟨areaIndex (3,5,7),true,(73017/200000)⟩, ⟨areaIndex (2,5,9),true,(19169/62500)⟩, ⟨areaIndex (2,3,6),true,(280579/1000000)⟩,
   ⟨areaIndex (1,7,8),false,(126529/250000)⟩, ⟨areaIndex (1,7,8),true,(320723/1000000)⟩, ⟨areaIndex (1,5,7),true,(184403/500000)⟩,
   ⟨areaIndex (1,4,8),true,(441427/1000000)⟩, ⟨areaIndex (1,4,8),false,(124211/200000)⟩, ⟨areaIndex (1,3,9),true,(351453/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 66,[24, 41, 102],⟨areaIndex (4,6,9),true,(64267/200000)⟩⟩, .support 67 ⟨areaIndex (0,1,4), areaIndex (0,1,7), areaIndex (0,4,7), (1023/1000)⟩ [22, 98] ⟨areaIndex (0,4,7),true,(225961/1000000)⟩,
   .support 68 ⟨areaIndex (1,7,8), areaIndex (0,1,7), areaIndex (0,7,8), (1023/1000)⟩ [9, 99] ⟨areaIndex (0,7,8),true,(17491/100000)⟩, .support 69 ⟨areaIndex (0,1,7), areaIndex (1,7,8), areaIndex (0,1,8), (1023/1000)⟩ [162, 9] ⟨areaIndex (0,1,8),true,(17621/125000)⟩,
   .support 70 ⟨areaIndex (1,4,8), areaIndex (1,7,8), areaIndex (4,7,8), (1023/1000)⟩ [13, 10] ⟨areaIndex (4,7,8),true,(55759/250000)⟩, .regular ⟨.polynomial 71,[157],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 72,[121],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,0,4, true⟩,[107, 150, 162, 167, 28, 163],⟨areaIndex (0,4,6),true,(47491/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,0,7, true⟩,[108, 151, 163, 168, 167, 45],⟨areaIndex (0,6,7),true,(47381/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,3,4, false⟩,[109, 152, 164, 169, 163, 150, 136],⟨areaIndex (3,4,6),true,(131171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,3,5, false⟩,[110, 153, 165, 170, 29, 150, 136],⟨areaIndex (3,5,6),true,(29711/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,4,5, false⟩,[111, 154, 166, 171, 163, 147, 134],⟨areaIndex (4,5,6),true,(57103/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(57103/125000)⟩, ⟨areaIndex (3,5,6),true,(29711/62500)⟩, ⟨areaIndex (3,4,6),true,(131171/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(47381/500000)⟩, ⟨areaIndex (0,4,6),true,(47491/200000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(55759/250000)⟩, ⟨areaIndex (0,1,8),true,(17621/125000)⟩,
   ⟨areaIndex (0,7,8),true,(17491/100000)⟩, ⟨areaIndex (0,4,7),true,(225961/1000000)⟩, ⟨areaIndex (4,6,9),true,(64267/200000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[112, 155, 167, 172, 46, 20, 38],⟨areaIndex (5,6,7),true,(957/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,8, true⟩,[113, 156, 168, 173, 160, 67, 65],⟨areaIndex (5,6,8),true,(22703/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,9, true⟩,[114, 157, 169, 174, 31, 146, 18],⟨areaIndex (5,6,9),true,(203611/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,7,8, false⟩,[115, 158, 170, 175, 12, 22, 133],⟨areaIndex (6,7,8),true,(159337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[116, 159, 171, 176, 161, 59, 133],⟨areaIndex (6,7,9),true,(21327/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,8,9, true⟩,[117, 160, 172, 177, 33, 145, 133],⟨areaIndex (6,8,9),true,(380627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[115, 149, 9, 178, 62, 160, 135],⟨areaIndex (2,6,9),true,(26079/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[113, 140, 17, 56, 37, 143, 130],⟨areaIndex (3,7,9),true,(31747/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,2,6, true⟩,[112, 0, 165, 43, 175, 25, 1],⟨areaIndex (2,6,7),true,(59287/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,0,1, true⟩,[111, 125, 166, 55, 119, 117],⟨areaIndex (0,1,7),false,(27281/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[112, 126, 167, 56, 185, 35, 164],⟨areaIndex (1,2,7),true,(6659/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,8, false⟩,[113, 127, 168, 57, 19, 77, 100],⟨areaIndex (1,7,8),false,(480357/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,7,8),false,(480357/1000000)⟩, ⟨areaIndex (1,2,7),true,(6659/40000)⟩, ⟨areaIndex (0,1,7),false,(27281/62500)⟩,
   ⟨areaIndex (2,6,7),true,(59287/500000)⟩, ⟨areaIndex (3,7,9),true,(31747/250000)⟩, ⟨areaIndex (2,6,9),true,(26079/250000)⟩,
   ⟨areaIndex (6,8,9),true,(380627/1000000)⟩, ⟨areaIndex (6,7,9),true,(21327/200000)⟩, ⟨areaIndex (6,7,8),true,(159337/1000000)⟩,
   ⟨areaIndex (5,6,9),true,(203611/500000)⟩, ⟨areaIndex (5,6,8),true,(22703/200000)⟩, ⟨areaIndex (5,6,7),true,(957/5000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,3,5, true⟩,[114, 128, 169, 58, 117, 98],⟨areaIndex (3,5,7),false,(207/320)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,9, true⟩,[115, 129, 170, 59, 43, 27],⟨areaIndex (3,7,9),true,(135447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,5, true⟩,[116, 130, 171, 60, 117, 98],⟨areaIndex (4,5,7),false,(317533/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,9, false⟩,[116, 128, 172, 24, 47, 155],⟨areaIndex (1,7,9),true,(168033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[117, 129, 173, 25, 182, 140, 139],⟨areaIndex (3,4,7),true,(98791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[113, 3, 1, 168, 164, 19, 28],⟨areaIndex (4,6,7),true,(67399/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,1,3, false⟩,[113, 18, 59, 165, 171, 170],⟨areaIndex (1,3,6),true,(19897/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[114, 19, 60, 166, 170, 2, 34],⟨areaIndex (3,6,7),true,(4901/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[115, 140, 86, 41, 47, 159, 158],⟨areaIndex (2,3,8),true,(85409/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,4, false⟩,[116, 141, 87, 42, 47, 156],⟨areaIndex (2,4,8),true,(76817/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[117, 142, 88, 43, 173, 5, 37],⟨areaIndex (3,7,8),true,(28809/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[118, 143, 89, 44, 46, 146, 37],⟨areaIndex (3,8,9),true,(314173/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(314173/1000000)⟩, ⟨areaIndex (3,7,8),true,(28809/125000)⟩, ⟨areaIndex (2,4,8),true,(76817/200000)⟩,
   ⟨areaIndex (2,3,8),true,(85409/200000)⟩, ⟨areaIndex (3,6,7),true,(4901/40000)⟩, ⟨areaIndex (1,3,6),true,(19897/200000)⟩,
   ⟨areaIndex (4,6,7),true,(67399/500000)⟩, ⟨areaIndex (3,4,7),true,(98791/1000000)⟩, ⟨areaIndex (1,7,9),true,(168033/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(317533/500000)⟩, ⟨areaIndex (3,7,9),true,(135447/1000000)⟩, ⟨areaIndex (3,5,7),false,(207/320)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,8), 6,1,5, true⟩,[46, 75, 166, 171, 172, 90],⟨areaIndex (1,5,6),true,(32219/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 6,3,5, true⟩,[47, 76, 167, 172, 122, 152, 84],⟨areaIndex (3,5,6),false,(713483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 6,4,5, true⟩,[48, 77, 168, 173, 121, 83],⟨areaIndex (4,5,6),false,(65441/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 6,4,9, false⟩,[49, 78, 169, 174, 120, 105],⟨areaIndex (4,6,9),false,(318473/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 6,5,9, false⟩,[50, 79, 170, 175, 119, 40, 143],⟨areaIndex (5,6,9),false,(278723/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 6,8,9, false⟩,[51, 80, 171, 176, 118, 87],⟨areaIndex (6,8,9),false,(487047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,8), 6,0,9, false⟩,[18, 26, 172, 173, 138, 187, 58],⟨areaIndex (0,6,9),false,(53447/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,8), 6,1,9, false⟩,[19, 27, 173, 174, 15, 171],⟨areaIndex (1,6,9),true,(83447/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,8), 6,2,9, false⟩,[20, 28, 174, 175, 186, 161, 160],⟨areaIndex (2,6,9),true,(12901/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 6,0,5, true⟩,[122, 27, 1, 175, 206, 192, 62],⟨areaIndex (0,5,6),true,(32343/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 6,3,8, false⟩,[123, 28, 2, 176, 58, 10],⟨areaIndex (3,6,8),true,(253651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 6,3,9, false⟩,[124, 29, 3, 177, 131, 115],⟨areaIndex (3,6,9),false,(142091/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,6,9),false,(142091/250000)⟩, ⟨areaIndex (3,6,8),true,(253651/1000000)⟩, ⟨areaIndex (0,5,6),true,(32343/250000)⟩,
   ⟨areaIndex (2,6,9),true,(12901/100000)⟩, ⟨areaIndex (1,6,9),true,(83447/500000)⟩, ⟨areaIndex (0,6,9),false,(53447/200000)⟩,
   ⟨areaIndex (6,8,9),false,(487047/1000000)⟩, ⟨areaIndex (5,6,9),false,(278723/500000)⟩, ⟨areaIndex (4,6,9),false,(318473/500000)⟩,
   ⟨areaIndex (4,5,6),false,(65441/100000)⟩, ⟨areaIndex (3,5,6),false,(713483/1000000)⟩, ⟨areaIndex (1,5,6),true,(32219/250000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 6,4,8, false⟩,[125, 30, 4, 178, 57, 94],⟨areaIndex (4,6,8),true,(16071/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[126, 150, 21, 56, 210, 196, 66],⟨areaIndex (0,5,7),true,(54609/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[127, 151, 22, 57, 191, 162, 161],⟨areaIndex (3,4,7),true,(10171/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[44, 161, 103, 18, 139, 138],⟨areaIndex (1,2,8),false,(322957/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[45, 162, 104, 19, 179, 127],⟨areaIndex (2,4,8),false,(132693/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,6, false⟩,[128, 161, 105, 19, 208, 45, 7],⟨areaIndex (0,6,8),true,(1996/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,6, false⟩,[1, 49, 172, 175, 209, 46, 0],⟨areaIndex (0,6,7),true,(59059/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[30, 160, 20, 165, 217, 216, 214],⟨areaIndex (0,1,8),true,(5229/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, true⟩,[31, 161, 21, 166, 141, 195],⟨areaIndex (1,3,8),false,(689063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, true⟩,[32, 162, 22, 167, 198, 140, 85],⟨areaIndex (1,4,8),false,(585167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[132, 161, 22, 168, 185, 133, 114],⟨areaIndex (2,4,8),false,(16207/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,9, false⟩,[133, 162, 23, 169, 170, 131],⟨areaIndex (4,8,9),false,(29837/50000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(29837/50000)⟩, ⟨areaIndex (2,4,8),false,(16207/25000)⟩, ⟨areaIndex (1,4,8),false,(585167/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(689063/1000000)⟩, ⟨areaIndex (0,1,8),true,(5229/31250)⟩, ⟨areaIndex (0,6,7),true,(59059/500000)⟩,
   ⟨areaIndex (0,6,8),true,(1996/15625)⟩, ⟨areaIndex (2,4,8),false,(132693/200000)⟩, ⟨areaIndex (1,2,8),false,(322957/500000)⟩,
   ⟨areaIndex (3,4,7),true,(10171/100000)⟩, ⟨areaIndex (0,5,7),true,(54609/250000)⟩, ⟨areaIndex (4,6,8),true,(16071/62500)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,6,9), 7,3,5, true⟩,[12, 43, 34, 28, 22, 134],⟨areaIndex (3,5,7),false,(626079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[34, 166, 56, 169, 217, 55, 98],⟨areaIndex (0,2,8),true,(281653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,6, false⟩,[134, 165, 108, 170, 54, 16, 100],⟨areaIndex (0,6,8),true,(144739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,3,9, true⟩,[22, 46, 167, 50, 65, 64],⟨areaIndex (3,7,9),true,(699/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,4,5, true⟩,[23, 47, 168, 51, 25, 136],⟨areaIndex (4,5,7),false,(618433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,4,9, true⟩,[24, 48, 169, 52, 65, 64],⟨areaIndex (4,7,9),true,(71657/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,5,6, true⟩,[25, 49, 170, 53, 25],⟨areaIndex (5,6,7),false,(357811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(6,9,8), 7,1,9, false⟩,[25, 168, 50, 51, 23, 195],⟨areaIndex (1,7,9),true,(183813/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[198, 54],⟨areaIndex (1,4,5),true,(142673/200000)⟩⟩, .regular ⟨.polynomial 74,[200, 52],⟨areaIndex (1,5,9),true,(141297/200000)⟩⟩,
   .regular ⟨.polynomial 75,[201, 53],⟨areaIndex (1,8,9),true,(141297/200000)⟩⟩, .regular ⟨.polynomial 76,[231, 63, 206],⟨areaIndex (0,1,4),true,(84691/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(84691/200000)⟩, ⟨areaIndex (1,8,9),true,(141297/200000)⟩, ⟨areaIndex (1,5,9),true,(141297/200000)⟩,
   ⟨areaIndex (1,4,5),true,(142673/200000)⟩, ⟨areaIndex (1,7,9),true,(183813/1000000)⟩, ⟨areaIndex (5,6,7),false,(357811/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(71657/500000)⟩, ⟨areaIndex (4,5,7),false,(618433/1000000)⟩, ⟨areaIndex (3,7,9),true,(699/5000)⟩,
   ⟨areaIndex (0,6,8),true,(144739/1000000)⟩, ⟨areaIndex (0,2,8),true,(281653/1000000)⟩, ⟨areaIndex (3,5,7),false,(626079/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 77,[232, 17, 203],⟨areaIndex (0,1,7),true,(152059/500000)⟩⟩, .regular ⟨.polynomial 78,[233, 111, 29],⟨areaIndex (0,1,9),true,(412283/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[24, 219, 178],⟨areaIndex (0,5,9),true,(101109/250000)⟩⟩, .regular ⟨.polynomial 79,[72, 220, 176],⟨areaIndex (0,8,9),true,(36091/100000)⟩⟩,
   .regular ⟨.polynomial 80,[45, 206, 29],⟨areaIndex (1,3,8),true,(55767/125000)⟩⟩, .regular ⟨.polynomial 81,[212, 207, 28],⟨areaIndex (1,4,8),true,(6924/15625)⟩⟩,
   .regular ⟨.polynomial 81,[20, 213, 208],⟨areaIndex (4,6,8),false,(399167/1000000)⟩⟩, .regular ⟨.polynomial 82,[107, 11, 13],⟨areaIndex (1,4,9),true,(228761/500000)⟩⟩,
   .regular ⟨.polynomial 83,[43, 211, 67],⟨areaIndex (1,5,7),true,(103319/250000)⟩⟩, .regular ⟨.polynomial 84,[212, 211, 65],⟨areaIndex (1,7,8),true,(345337/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[203, 61, 52],⟨areaIndex (2,4,6),true,(86593/250000)⟩⟩, .regular ⟨.polynomial 86,[193, 48, 188],⟨areaIndex (3,5,7),true,(52059/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(52059/125000)⟩, ⟨areaIndex (2,4,6),true,(86593/250000)⟩, ⟨areaIndex (1,7,8),true,(345337/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(103319/250000)⟩, ⟨areaIndex (1,4,9),true,(228761/500000)⟩, ⟨areaIndex (4,6,8),false,(399167/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(6924/15625)⟩, ⟨areaIndex (1,3,8),true,(55767/125000)⟩, ⟨areaIndex (0,8,9),true,(36091/100000)⟩,
   ⟨areaIndex (0,5,9),true,(101109/250000)⟩, ⟨areaIndex (0,1,9),true,(412283/1000000)⟩, ⟨areaIndex (0,1,7),true,(152059/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 3,[194, 48, 187],⟨areaIndex (3,5,9),true,(500173/1000000)⟩⟩, .regular ⟨.polynomial 87,[53, 21, 68],⟨areaIndex (3,6,9),true,(1153/3125)⟩⟩,
   .regular ⟨.polynomial 88,[194, 81, 191],⟨areaIndex (4,5,7),true,(102259/250000)⟩⟩, .regular ⟨.polynomial 89,[15, 217, 31, 222, 29],⟨areaIndex (0,1,6),true,(23473/250000)⟩⟩,
   .regular ⟨.polynomial 90,[229, 6, 227, 10, 31],⟨areaIndex (1,4,7),true,(141893/1000000)⟩⟩, .regular ⟨.polynomial 10,[20, 219, 224, 143, 31],⟨areaIndex (1,5,6),true,(139857/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[225, 19, 10, 220, 32],⟨areaIndex (1,6,9),true,(92497/500000)⟩⟩, .regular ⟨.polynomial 15,[214, 196, 117, 199, 26],⟨areaIndex (2,5,8),true,(24503/200000)⟩⟩,
   .regular ⟨.polynomial 91,[247, 74, 29, 47, 49],⟨areaIndex (2,6,8),true,(40467/200000)⟩⟩, .regular ⟨.polynomial 92,[228, 0, 223, 10, 14],⟨areaIndex (1,2,6),true,(799/6250)⟩⟩,
   .regular ⟨.polynomial 93,[7, 77, 64, 198, 27],⟨areaIndex (4,7,9),true,(19617/125000)⟩⟩, .regular ⟨.polynomial 19,[18, 198, 24, 205, 175],⟨areaIndex (3,8,9),true,(318641/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(318641/1000000)⟩, ⟨areaIndex (4,7,9),true,(19617/125000)⟩, ⟨areaIndex (1,2,6),true,(799/6250)⟩,
   ⟨areaIndex (2,6,8),true,(40467/200000)⟩, ⟨areaIndex (2,5,8),true,(24503/200000)⟩, ⟨areaIndex (1,6,9),true,(92497/500000)⟩,
   ⟨areaIndex (1,5,6),true,(139857/1000000)⟩, ⟨areaIndex (1,4,7),true,(141893/1000000)⟩, ⟨areaIndex (0,1,6),true,(23473/250000)⟩,
   ⟨areaIndex (4,5,7),true,(102259/250000)⟩, ⟨areaIndex (3,6,9),true,(1153/3125)⟩, ⟨areaIndex (3,5,9),true,(500173/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 20,[18, 199, 25, 204, 36],⟨areaIndex (1,5,8),true,(44791/250000)⟩⟩, .regular ⟨.polynomial 21,[23, 213, 21, 239, 174],⟨areaIndex (0,2,9),true,(49153/250000)⟩⟩,
   .regular ⟨.polynomial 94,[7, 199, 27, 81, 56],⟨areaIndex (1,7,9),true,(190003/1000000)⟩⟩, .regular ⟨.polynomial 95,[14, 82, 13, 203, 58],⟨areaIndex (3,7,9),true,(157233/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[235, 38, 230, 256, 22, 255, 200],⟨areaIndex (4,6,8),true,(30397/100000)⟩⟩, .regular ⟨.polynomial 26,[22, 201, 236, 39, 23, 256, 257],⟨areaIndex (1,6,8),false,(4767/31250)⟩⟩,
   .regular ⟨.polynomial 27,[218, 14, 31, 257, 244, 39, 50],⟨areaIndex (0,6,9),true,(163117/1000000)⟩⟩, .regular ⟨.polynomial 29,[234, 27, 21, 0, 233, 248, 199],⟨areaIndex (6,7,8),true,(34433/200000)⟩⟩,
   .regular ⟨.polynomial 96,[93, 249, 72, 29, 20, 1, 196],⟨areaIndex (5,6,7),true,(2593/12500)⟩⟩, .regular ⟨.polynomial 97,[21, 27, 210, 246, 215, 16, 188],⟨areaIndex (3,7,8),true,(48367/200000)⟩⟩,
   .regular ⟨.polynomial 33,[262, 16, 23, 267, 261, 37, 193],⟨areaIndex (0,4,6),true,(268223/1000000)⟩⟩, .regular ⟨.polynomial 35,[234, 17, 222, 13, 233, 242, 182],⟨areaIndex (1,3,6),true,(26433/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,6),true,(26433/250000)⟩, ⟨areaIndex (0,4,6),true,(268223/1000000)⟩, ⟨areaIndex (3,7,8),true,(48367/200000)⟩,
   ⟨areaIndex (5,6,7),true,(2593/12500)⟩, ⟨areaIndex (6,7,8),true,(34433/200000)⟩, ⟨areaIndex (0,6,9),true,(163117/1000000)⟩,
   ⟨areaIndex (1,6,8),false,(4767/31250)⟩, ⟨areaIndex (4,6,8),true,(30397/100000)⟩, ⟨areaIndex (3,7,9),true,(157233/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(190003/1000000)⟩, ⟨areaIndex (0,2,9),true,(49153/250000)⟩, ⟨areaIndex (1,5,8),true,(44791/250000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 98,[235, 27, 223, 85, 231, 247, 101],⟨areaIndex (1,4,7),true,(2228/15625)⟩⟩, .regular ⟨.polynomial 99,[264, 38, 64, 53, 11, 239, 57],⟨areaIndex (0,6,9),true,(3269/20000)⟩⟩,
   .regular ⟨.polynomial 100,[214, 54, 255, 13, 35, 28, 187],⟨areaIndex (0,5,7),true,(227441/1000000)⟩⟩, .regular ⟨.polynomial 38,[105, 20, 65, 253, 266, 41, 207],⟨areaIndex (2,5,6),true,(225983/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[102, 20, 11, 238, 224, 0, 187],⟨areaIndex (3,6,8),true,(70411/250000)⟩⟩, .regular ⟨.polynomial 102,[40, 68, 14, 268, 258, 19, 209],⟨areaIndex (2,6,7),true,(120189/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[58, 69, 43, 269, 38, 20, 210],⟨areaIndex (2,6,8),true,(233113/1000000)⟩⟩, .regular ⟨.polynomial 104,[18, 232, 218, 92, 45, 233, 192],⟨areaIndex (2,5,7),true,(129469/1000000)⟩⟩,
   .regular ⟨.polynomial 105,[38, 31, 45, 231, 36, 226, 201],⟨areaIndex (4,8,9),true,(20913/62500)⟩⟩, .regular ⟨.polynomial 106,[256, 16, 11, 252, 35, 107, 60],⟨areaIndex (4,6,7),true,(139403/1000000)⟩⟩,
   .regular ⟨.polynomial 107,[280, 222, 257, 43, 45, 33, 197],⟨areaIndex (0,3,7),true,(250199/1000000)⟩⟩, .regular ⟨.polynomial 108,[246, 102, 68, 74, 240, 33, 79],⟨areaIndex (2,3,7),true,(47223/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(47223/500000)⟩, ⟨areaIndex (0,3,7),true,(250199/1000000)⟩, ⟨areaIndex (4,6,7),true,(139403/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(20913/62500)⟩, ⟨areaIndex (2,5,7),true,(129469/1000000)⟩, ⟨areaIndex (2,6,8),true,(233113/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(120189/1000000)⟩, ⟨areaIndex (3,6,8),true,(70411/250000)⟩, ⟨areaIndex (2,5,6),true,(225983/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(227441/1000000)⟩, ⟨areaIndex (0,6,9),true,(3269/20000)⟩, ⟨areaIndex (1,4,7),true,(2228/15625)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 109,[281, 221, 45, 38, 46, 225, 199],⟨areaIndex (0,7,8),true,(101899/500000)⟩⟩, .regular ⟨.polynomial 44,[33, 14, 256],⟨areaIndex (0,1,4),true,(91023/200000)⟩⟩,
   .regular ⟨.polynomial 110,[34, 67, 253],⟨areaIndex (0,1,7),true,(30501/100000)⟩⟩, .regular ⟨.polynomial 48,[12, 268, 227],⟨areaIndex (0,5,9),true,(413441/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[3, 269, 225],⟨areaIndex (0,8,9),true,(194899/500000)⟩⟩, .regular ⟨.polynomial 50,[102, 264, 5],⟨areaIndex (1,2,3),true,(353921/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[103, 17, 247],⟨areaIndex (1,2,4),true,(402067/1000000)⟩⟩, .regular ⟨.polynomial 111,[33, 257, 12],⟨areaIndex (1,2,8),true,(453953/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[20, 258, 15],⟨areaIndex (1,3,8),true,(60047/125000)⟩⟩, .regular ⟨.polynomial 54,[268, 30, 29],⟨areaIndex (1,3,9),true,(110059/250000)⟩⟩,
   .regular ⟨.polynomial 55,[52, 33, 238],⟨areaIndex (1,4,5),true,(7153/10000)⟩⟩, .regular ⟨.polynomial 56,[266, 261, 30],⟨areaIndex (1,4,8),true,(48997/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(48997/100000)⟩, ⟨areaIndex (1,4,5),true,(7153/10000)⟩, ⟨areaIndex (1,3,9),true,(110059/250000)⟩,
   ⟨areaIndex (1,3,8),true,(60047/125000)⟩, ⟨areaIndex (1,2,8),true,(453953/1000000)⟩, ⟨areaIndex (1,2,4),true,(402067/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(353921/1000000)⟩, ⟨areaIndex (0,8,9),true,(194899/500000)⟩, ⟨areaIndex (0,5,9),true,(413441/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(30501/100000)⟩, ⟨areaIndex (0,1,4),true,(91023/200000)⟩, ⟨areaIndex (0,7,8),true,(101899/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 112,[23, 33, 37],⟨areaIndex (1,4,9),true,(489531/1000000)⟩⟩, .regular ⟨.polynomial 57,[43, 264, 28],⟨areaIndex (1,5,7),true,(440297/1000000)⟩⟩,
   .regular ⟨.polynomial 113,[44, 43, 119],⟨areaIndex (1,5,9),true,(732073/1000000)⟩⟩, .regular ⟨.polynomial 58,[266, 265, 31],⟨areaIndex (1,7,8),true,(71633/200000)⟩⟩,
   .regular ⟨.polynomial 59,[37, 213, 237],⟨areaIndex (1,7,8),false,(94551/200000)⟩⟩, .regular ⟨.polynomial 60,[17, 23, 105],⟨areaIndex (2,3,6),true,(8429/25000)⟩⟩,
   .regular ⟨.polynomial 61,[22, 255, 242],⟨areaIndex (2,5,9),true,(315469/1000000)⟩⟩, .regular ⟨.polynomial 62,[249, 33, 244],⟨areaIndex (3,5,7),true,(85567/200000)⟩⟩,
   .regular ⟨.polynomial 63,[250, 44, 243],⟨areaIndex (3,5,9),true,(504641/1000000)⟩⟩, .regular ⟨.polynomial 64,[109, 41, 124],⟨areaIndex (3,6,9),true,(386393/1000000)⟩⟩,
   .regular ⟨.polynomial 114,[250, 41, 128],⟨areaIndex (4,5,6),true,(102097/200000)⟩⟩, .regular ⟨.polynomial 65,[251, 26, 246],⟨areaIndex (4,5,9),true,(16269/31250)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(16269/31250)⟩, ⟨areaIndex (4,5,6),true,(102097/200000)⟩, ⟨areaIndex (3,6,9),true,(386393/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(504641/1000000)⟩, ⟨areaIndex (3,5,7),true,(85567/200000)⟩, ⟨areaIndex (2,5,9),true,(315469/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(8429/25000)⟩, ⟨areaIndex (1,7,8),false,(94551/200000)⟩, ⟨areaIndex (1,7,8),true,(71633/200000)⟩,
   ⟨areaIndex (1,5,9),true,(732073/1000000)⟩, ⟨areaIndex (1,5,7),true,(440297/1000000)⟩, ⟨areaIndex (1,4,9),true,(489531/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 66,[26, 49, 127],⟨areaIndex (4,6,9),true,(201487/500000)⟩⟩, .support 68 ⟨areaIndex (1,7,8), areaIndex (0,1,7), areaIndex (0,7,8), (1023/1000)⟩ [9, 123] ⟨areaIndex (0,7,8),true,(102671/500000)⟩,
   .support 115 ⟨areaIndex (1,7,8), areaIndex (1,4,8), areaIndex (1,4,7), (1023/1000)⟩ [10, 88] ⟨areaIndex (1,4,7),true,(15329/100000)⟩, .support 70 ⟨areaIndex (1,4,8), areaIndex (1,7,8), areaIndex (4,7,8), (1023/1000)⟩ [15, 10] ⟨areaIndex (4,7,8),true,(131771/500000)⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,3,4, false⟩,[248, 54, 303, 60, 302, 289, 275],⟨areaIndex (3,4,6),true,(66023/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[249, 55, 304, 61, 38, 15, 33],⟨areaIndex (5,6,7),true,(56229/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,8, true⟩,[250, 56, 305, 62, 297, 53, 58],⟨areaIndex (5,6,8),true,(29461/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,9, true⟩,[251, 57, 306, 63, 27, 16, 12],⟨areaIndex (5,6,9),true,(216789/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,7,8, false⟩,[252, 58, 307, 64, 6, 16, 270],⟨areaIndex (6,7,8),true,(11431/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[253, 59, 308, 65, 298, 54, 270],⟨areaIndex (6,7,9),true,(56891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,8,9, true⟩,[254, 60, 309, 66, 29, 83, 270],⟨areaIndex (6,8,9),true,(403217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,2,6, true⟩,[247, 55, 300, 36, 310, 17, 110],⟨areaIndex (2,6,7),true,(16711/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(16711/125000)⟩, ⟨areaIndex (6,8,9),true,(403217/1000000)⟩, ⟨areaIndex (6,7,9),true,(56891/500000)⟩,
   ⟨areaIndex (6,7,8),true,(11431/62500)⟩, ⟨areaIndex (5,6,9),true,(216789/500000)⟩, ⟨areaIndex (5,6,8),true,(29461/250000)⟩,
   ⟨areaIndex (5,6,7),true,(56229/250000)⟩, ⟨areaIndex (3,4,6),true,(66023/500000)⟩, ⟨areaIndex (4,7,8),true,(131771/500000)⟩,
   ⟨areaIndex (1,4,7),true,(15329/100000)⟩, ⟨areaIndex (0,7,8),true,(102671/500000)⟩, ⟨areaIndex (4,6,9),true,(201487/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 6,3,9, false⟩,[99, 43, 286, 48, 240, 224],⟨areaIndex (3,6,9),false,(282031/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[241, 57, 58, 296, 292, 8, 12],⟨areaIndex (4,6,7),true,(29559/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[241, 15, 68, 293, 297, 107, 18],⟨areaIndex (3,6,7),true,(129741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,1,5, false⟩,[242, 267, 62, 27, 242],⟨areaIndex (1,5,8),false,(297721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[243, 268, 63, 28, 34, 287, 286],⟨areaIndex (2,3,8),true,(463811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,5, true⟩,[244, 269, 64, 29, 246, 276],⟨areaIndex (3,5,8),false,(54479/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[245, 270, 65, 30, 301, 111, 22],⟨areaIndex (3,7,8),true,(8783/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[246, 271, 66, 31, 33, 274, 22],⟨areaIndex (3,8,9),true,(358683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,4,5, true⟩,[247, 272, 67, 32, 247],⟨areaIndex (4,5,8),false,(211557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,4,9, true⟩,[248, 273, 68, 33, 32, 21],⟨areaIndex (4,8,9),true,(85333/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 6,0,1, false⟩,[108, 65, 296, 301, 44, 110],⟨areaIndex (0,1,6),true,(24731/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 6,1,2, false⟩,[109, 66, 297, 302, 40, 39],⟨areaIndex (1,2,6),true,(68023/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(68023/500000)⟩, ⟨areaIndex (0,1,6),true,(24731/250000)⟩, ⟨areaIndex (4,8,9),true,(85333/250000)⟩,
   ⟨areaIndex (4,5,8),false,(211557/1000000)⟩, ⟨areaIndex (3,8,9),true,(358683/1000000)⟩, ⟨areaIndex (3,7,8),true,(8783/31250)⟩,
   ⟨areaIndex (3,5,8),false,(54479/250000)⟩, ⟨areaIndex (2,3,8),true,(463811/1000000)⟩, ⟨areaIndex (1,5,8),false,(297721/1000000)⟩,
   ⟨areaIndex (3,6,7),true,(129741/1000000)⟩, ⟨areaIndex (4,6,7),true,(29559/200000)⟩, ⟨areaIndex (3,6,9),false,(282031/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,8), 6,1,5, true⟩,[110, 67, 298, 303, 37, 71],⟨areaIndex (1,5,6),true,(35539/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 6,1,9, false⟩,[111, 68, 299, 304, 36, 98],⟨areaIndex (1,6,9),true,(190081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 6,3,5, true⟩,[112, 69, 300, 305, 255, 285, 8],⟨areaIndex (3,5,6),false,(692391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 6,4,5, true⟩,[113, 70, 301, 306, 254, 6],⟨areaIndex (4,5,6),false,(634379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 6,4,9, false⟩,[114, 71, 302, 307, 253, 112],⟨areaIndex (4,6,9),false,(156629/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 6,5,9, false⟩,[115, 72, 303, 308, 252, 29, 276],⟨areaIndex (5,6,9),false,(131813/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 6,8,9, false⟩,[116, 73, 304, 309, 251, 8],⟨areaIndex (6,8,9),false,(461287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,8), 6,2,9, false⟩,[38, 22, 305, 306, 317, 292, 291],⟨areaIndex (2,6,9),true,(129589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 6,0,5, true⟩,[253, 21, 6, 306, 337, 323, 52],⟨areaIndex (0,5,6),true,(132431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 6,1,9, true⟩,[254, 22, 7, 307, 254],⟨areaIndex (1,6,9),false,(259541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 6,3,8, false⟩,[255, 23, 8, 308, 49, 14],⟨areaIndex (3,6,8),true,(300431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[256, 280, 80, 43, 340, 326, 55],⟨areaIndex (0,5,7),true,(244861/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(244861/1000000)⟩, ⟨areaIndex (3,6,8),true,(300431/1000000)⟩, ⟨areaIndex (1,6,9),false,(259541/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(132431/1000000)⟩, ⟨areaIndex (2,6,9),true,(129589/1000000)⟩, ⟨areaIndex (6,8,9),false,(461287/1000000)⟩,
   ⟨areaIndex (5,6,9),false,(131813/250000)⟩, ⟨areaIndex (4,6,9),false,(156629/250000)⟩, ⟨areaIndex (4,5,6),false,(634379/1000000)⟩,
   ⟨areaIndex (3,5,6),false,(692391/1000000)⟩, ⟨areaIndex (1,6,9),true,(190081/1000000)⟩, ⟨areaIndex (1,5,6),true,(35539/250000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,3,9, false⟩,[257, 281, 81, 44, 264, 248],⟨areaIndex (3,7,9),false,(167327/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[174, 291, 89, 20, 269, 268],⟨areaIndex (1,2,8),false,(645361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,6, false⟩,[123, 34, 300, 303, 337, 75, 119],⟨areaIndex (0,6,7),true,(125559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, true⟩,[122, 288, 20, 293, 268, 322],⟨areaIndex (1,3,8),false,(339601/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, true⟩,[123, 289, 21, 294, 325, 267, 37],⟨areaIndex (1,4,8),false,(11439/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,9, false⟩,[124, 290, 22, 295, 259, 4],⟨areaIndex (3,8,9),false,(38007/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,4,9, false⟩,[29, 32, 86, 27, 297, 13],⟨areaIndex (4,7,9),false,(33727/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[122, 292, 39, 295, 65, 348, 64],⟨areaIndex (0,1,8),true,(22417/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,6, false⟩,[260, 291, 22, 296, 81, 11, 78],⟨areaIndex (0,6,8),true,(9499/62500)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,1,8, false⟩,[15, 35, 293, 39, 92, 87, 266],⟨areaIndex (1,7,8),false,(223801/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,3,5, true⟩,[16, 36, 294, 40, 19, 264],⟨areaIndex (3,5,7),false,(30249/50000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,3,9, true⟩,[17, 37, 295, 41, 50, 49],⟨areaIndex (3,7,9),true,(5533/31250)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(5533/31250)⟩, ⟨areaIndex (3,5,7),false,(30249/50000)⟩, ⟨areaIndex (1,7,8),false,(223801/500000)⟩,
   ⟨areaIndex (0,6,8),true,(9499/62500)⟩, ⟨areaIndex (0,1,8),true,(22417/125000)⟩, ⟨areaIndex (4,7,9),false,(33727/100000)⟩,
   ⟨areaIndex (3,8,9),false,(38007/62500)⟩, ⟨areaIndex (1,4,8),false,(11439/20000)⟩, ⟨areaIndex (1,3,8),false,(339601/500000)⟩,
   ⟨areaIndex (0,6,7),true,(125559/1000000)⟩, ⟨areaIndex (1,2,8),false,(645361/1000000)⟩, ⟨areaIndex (3,7,9),false,(167327/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(5,6,9), 7,4,5, true⟩,[18, 38, 296, 42, 20, 264],⟨areaIndex (4,5,7),false,(297063/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,4,9, true⟩,[19, 39, 297, 43, 49, 48],⟨areaIndex (4,7,9),true,(183427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,5,6, true⟩,[20, 40, 298, 44, 20],⟨areaIndex (5,6,7),false,(32047/100000)⟩⟩, .regular ⟨.barycentric ⟨(6,9,8), 7,1,2, false⟩,[20, 296, 41, 42, 27, 67, 337],⟨areaIndex (1,2,7),true,(190711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(6,9,8), 7,1,9, false⟩,[21, 297, 42, 43, 26, 125],⟨areaIndex (1,7,9),true,(42517/200000)⟩⟩, .regular ⟨.barycentric ⟨(6,9,8), 7,2,9, false⟩,[22, 298, 43, 44, 21, 313],⟨areaIndex (2,7,9),true,(18989/200000)⟩⟩,
   .regular ⟨.polynomial 75,[329, 44],⟨areaIndex (1,8,9),true,(22301/31250)⟩⟩, .regular ⟨.polynomial 76,[32, 92, 334],⟨areaIndex (0,1,4),true,(460147/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[33, 90, 30],⟨areaIndex (0,1,9),true,(90491/200000)⟩⟩, .regular ⟨.polynomial 0,[21, 346, 305],⟨areaIndex (0,5,9),true,(430861/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[56, 347, 303],⟨areaIndex (0,8,9),true,(195671/500000)⟩⟩, .regular ⟨.polynomial 116,[35, 333, 88],⟨areaIndex (1,2,8),true,(462159/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(462159/1000000)⟩, ⟨areaIndex (0,8,9),true,(195671/500000)⟩, ⟨areaIndex (0,5,9),true,(430861/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(90491/200000)⟩, ⟨areaIndex (0,1,4),true,(460147/1000000)⟩, ⟨areaIndex (1,8,9),true,(22301/31250)⟩,
   ⟨areaIndex (2,7,9),true,(18989/200000)⟩, ⟨areaIndex (1,7,9),true,(42517/200000)⟩, ⟨areaIndex (1,2,7),true,(190711/1000000)⟩,
   ⟨areaIndex (5,6,7),false,(32047/100000)⟩, ⟨areaIndex (4,7,9),true,(183427/1000000)⟩, ⟨areaIndex (4,5,7),false,(297063/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 80,[96, 334, 25],⟨areaIndex (1,3,8),true,(499163/1000000)⟩⟩, .regular ⟨.polynomial 117,[73, 108, 313],⟨areaIndex (1,4,5),true,(381067/500000)⟩⟩,
   .regular ⟨.polynomial 81,[21, 341, 336],⟨areaIndex (4,6,8),false,(7719/20000)⟩⟩, .regular ⟨.polynomial 82,[60, 10, 13],⟨areaIndex (1,4,9),true,(274651/500000)⟩⟩,
   .regular ⟨.polynomial 83,[39, 339, 58],⟨areaIndex (1,5,7),true,(57509/125000)⟩⟩, .regular ⟨.polynomial 84,[340, 339, 56],⟨areaIndex (1,7,8),true,(5764/15625)⟩⟩,
   .regular ⟨.polynomial 85,[331, 54, 52],⟨areaIndex (2,4,6),true,(374483/1000000)⟩⟩, .regular ⟨.polynomial 118,[329, 13, 312],⟨areaIndex (2,8,9),true,(56189/200000)⟩⟩,
   .regular ⟨.polynomial 119,[322, 33, 61],⟨areaIndex (3,5,6),true,(20451/40000)⟩⟩, .regular ⟨.polynomial 86,[323, 50, 318],⟨areaIndex (3,5,7),true,(29191/62500)⟩⟩,
   .regular ⟨.polynomial 3,[324, 50, 317],⟨areaIndex (3,5,9),true,(544683/1000000)⟩⟩, .regular ⟨.polynomial 87,[56, 23, 61],⟨areaIndex (3,6,9),true,(420579/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(420579/1000000)⟩, ⟨areaIndex (3,5,9),true,(544683/1000000)⟩, ⟨areaIndex (3,5,7),true,(29191/62500)⟩,
   ⟨areaIndex (3,5,6),true,(20451/40000)⟩, ⟨areaIndex (2,8,9),true,(56189/200000)⟩, ⟨areaIndex (2,4,6),true,(374483/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(5764/15625)⟩, ⟨areaIndex (1,5,7),true,(57509/125000)⟩, ⟨areaIndex (1,4,9),true,(274651/500000)⟩,
   ⟨areaIndex (4,6,8),false,(7719/20000)⟩, ⟨areaIndex (1,4,5),true,(381067/500000)⟩, ⟨areaIndex (1,3,8),true,(499163/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 88,[324, 68, 321],⟨areaIndex (4,5,7),true,(224771/500000)⟩⟩, .regular ⟨.polynomial 88,[24, 325, 322],⟨areaIndex (4,7,8),false,(204063/500000)⟩⟩,
   .regular ⟨.polynomial 89,[18, 348, 30, 353, 33],⟨areaIndex (0,1,6),true,(5199/50000)⟩⟩, .regular ⟨.polynomial 120,[360, 349, 14, 354, 34],⟨areaIndex (1,3,6),true,(26949/250000)⟩⟩,
   .regular ⟨.polynomial 90,[361, 10, 359, 88, 36],⟨areaIndex (1,4,7),true,(156047/1000000)⟩⟩, .regular ⟨.polynomial 10,[15, 351, 356, 124, 36],⟨areaIndex (1,5,6),true,(4783/31250)⟩⟩,
   .regular ⟨.polynomial 11,[357, 23, 14, 352, 37],⟨areaIndex (1,6,9),true,(41071/200000)⟩⟩, .regular ⟨.polynomial 121,[17, 328, 14, 331, 30],⟨areaIndex (1,5,8),true,(95657/500000)⟩⟩,
   .regular ⟨.polynomial 92,[359, 109, 354, 13, 17],⟨areaIndex (1,2,6),true,(18301/125000)⟩⟩, .regular ⟨.polynomial 122,[5, 70, 355, 9, 47],⟨areaIndex (3,6,8),true,(318173/1000000)⟩⟩,
   .regular ⟨.polynomial 123,[12, 72, 67, 330, 31],⟨areaIndex (3,7,9),true,(203477/1000000)⟩⟩, .regular ⟨.polynomial 93,[10, 73, 69, 331, 32],⟨areaIndex (4,7,9),true,(101249/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(101249/500000)⟩, ⟨areaIndex (3,7,9),true,(203477/1000000)⟩, ⟨areaIndex (3,6,8),true,(318173/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(18301/125000)⟩, ⟨areaIndex (1,5,8),true,(95657/500000)⟩, ⟨areaIndex (1,6,9),true,(41071/200000)⟩,
   ⟨areaIndex (1,5,6),true,(4783/31250)⟩, ⟨areaIndex (1,4,7),true,(156047/1000000)⟩, ⟨areaIndex (1,3,6),true,(26949/250000)⟩,
   ⟨areaIndex (0,1,6),true,(5199/50000)⟩, ⟨areaIndex (4,7,8),false,(204063/500000)⟩, ⟨areaIndex (4,5,7),true,(224771/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 17,[40, 16, 25, 24, 305],⟨areaIndex (0,2,8),true,(152989/500000)⟩⟩, .regular ⟨.polynomial 124,[25, 334, 5, 347, 39],⟨areaIndex (2,5,8),true,(67887/500000)⟩⟩,
   .regular ⟨.polynomial 125,[98, 340, 6, 342, 46],⟨areaIndex (4,5,8),true,(18657/200000)⟩⟩, .regular ⟨.polynomial 19,[26, 334, 32, 341, 71],⟨areaIndex (3,8,9),true,(94711/250000)⟩⟩,
   .regular ⟨.polynomial 126,[100, 337, 22, 1, 14],⟨areaIndex (1,5,8),true,(3062/15625)⟩⟩, .regular ⟨.polynomial 21,[32, 21, 30, 375, 310],⟨areaIndex (0,2,9),true,(6761/31250)⟩⟩,
   .regular ⟨.polynomial 127,[37, 337, 35, 338, 313],⟨areaIndex (7,8,9),true,(94047/1000000)⟩⟩, .regular ⟨.polynomial 94,[12, 0, 36, 81, 60],⟨areaIndex (1,7,9),true,(217893/1000000)⟩⟩,
   .regular ⟨.polynomial 128,[60, 1, 24, 82, 61],⟨areaIndex (2,7,9),true,(95719/1000000)⟩⟩, .regular ⟨.polynomial 26,[372, 8, 367, 393, 105, 392, 337],⟨areaIndex (4,6,8),true,(63843/200000)⟩⟩,
   .regular ⟨.polynomial 26,[373, 9, 368, 394, 106, 393, 31],⟨areaIndex (0,1,2),true,(359023/1000000)⟩⟩, .regular ⟨.polynomial 27,[27, 20, 40, 394, 381, 50, 57],⟨areaIndex (0,6,9),true,(34001/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(34001/200000)⟩, ⟨areaIndex (0,1,2),true,(359023/1000000)⟩, ⟨areaIndex (4,6,8),true,(63843/200000)⟩,
   ⟨areaIndex (2,7,9),true,(95719/1000000)⟩, ⟨areaIndex (1,7,9),true,(217893/1000000)⟩, ⟨areaIndex (7,8,9),true,(94047/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(6761/31250)⟩, ⟨areaIndex (1,5,8),true,(3062/15625)⟩, ⟨areaIndex (3,8,9),true,(94711/250000)⟩,
   ⟨areaIndex (4,5,8),true,(18657/200000)⟩, ⟨areaIndex (2,5,8),true,(67887/500000)⟩, ⟨areaIndex (0,2,8),true,(152989/500000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 29,[371, 37, 30, 0, 370, 385, 336],⟨areaIndex (6,7,8),true,(188263/1000000)⟩⟩, .regular ⟨.polynomial 96,[28, 386, 82, 39, 27, 1, 333],⟨areaIndex (5,6,7),true,(117289/500000)⟩⟩,
   .regular ⟨.polynomial 97,[28, 110, 347, 383, 352, 21, 325],⟨areaIndex (3,7,8),true,(293619/1000000)⟩⟩, .regular ⟨.polynomial 33,[399, 21, 32, 404, 398, 37, 330],⟨areaIndex (0,4,6),true,(290587/1000000)⟩⟩,
   .regular ⟨.polynomial 129,[359, 375, 30, 379, 193, 22, 51],⟨areaIndex (1,3,6),true,(113869/1000000)⟩⟩, .regular ⟨.polynomial 99,[400, 46, 69, 57, 11, 375, 63],⟨areaIndex (0,6,9),true,(85013/500000)⟩⟩,
   .regular ⟨.polynomial 100,[350, 58, 391, 13, 44, 36, 323],⟨areaIndex (0,5,7),true,(64123/250000)⟩⟩, .regular ⟨.polynomial 105,[115, 32, 48, 362, 39, 357, 332],⟨areaIndex (4,8,9),true,(389819/1000000)⟩⟩,
   .regular ⟨.polynomial 130,[71, 21, 2, 34, 46, 89, 74],⟨areaIndex (0,3,7),true,(9617/31250)⟩⟩, .regular ⟨.polynomial 106,[388, 11, 6, 384, 39, 100, 65],⟨areaIndex (4,6,7),true,(15563/100000)⟩⟩,
   .regular ⟨.polynomial 131,[73, 22, 4, 33, 48, 0, 76],⟨areaIndex (0,4,7),true,(161503/500000)⟩⟩, .regular ⟨.polynomial 132,[37, 119, 42, 363, 390, 20, 336],⟨areaIndex (4,7,8),true,(71077/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(71077/250000)⟩, ⟨areaIndex (0,4,7),true,(161503/500000)⟩, ⟨areaIndex (4,6,7),true,(15563/100000)⟩,
   ⟨areaIndex (0,3,7),true,(9617/31250)⟩, ⟨areaIndex (4,8,9),true,(389819/1000000)⟩, ⟨areaIndex (0,5,7),true,(64123/250000)⟩,
   ⟨areaIndex (0,6,9),true,(85013/500000)⟩, ⟨areaIndex (1,3,6),true,(113869/1000000)⟩, ⟨areaIndex (0,4,6),true,(290587/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(293619/1000000)⟩, ⟨areaIndex (5,6,7),true,(117289/500000)⟩, ⟨areaIndex (6,7,8),true,(188263/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 133,[406, 357, 364, 5, 403, 38, 59],⟨areaIndex (0,3,8),true,(133639/1000000)⟩⟩, .regular ⟨.polynomial 108,[380, 99, 202, 77, 374, 37, 80],⟨areaIndex (2,3,7),true,(6571/62500)⟩⟩,
   .regular ⟨.polynomial 134,[359, 78, 372, 102, 24, 100, 79],⟨areaIndex (2,5,7),true,(14703/100000)⟩⟩, .regular ⟨.polynomial 109,[416, 20, 53, 45, 54, 360, 334],⟨areaIndex (0,7,8),true,(229029/1000000)⟩⟩,
   .regular ⟨.polynomial 110,[37, 73, 387],⟨areaIndex (0,1,7),true,(322539/1000000)⟩⟩, .regular ⟨.polynomial 45,[38, 11, 34],⟨areaIndex (0,1,9),true,(479361/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[5, 405, 368],⟨areaIndex (0,3,5),true,(319639/1000000)⟩⟩, .regular ⟨.polynomial 135,[8, 404, 31],⟨areaIndex (0,4,9),true,(77313/125000)⟩⟩,
   .regular ⟨.polynomial 48,[13, 405, 364],⟨areaIndex (0,5,9),true,(110623/250000)⟩⟩, .regular ⟨.polynomial 49,[5, 406, 26],⟨areaIndex (0,8,9),true,(104019/250000)⟩⟩,
   .regular ⟨.polynomial 50,[66, 401, 8],⟨areaIndex (1,2,3),true,(388847/1000000)⟩⟩, .regular ⟨.polynomial 54,[402, 27, 36],⟨areaIndex (1,3,9),true,(51437/100000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(51437/100000)⟩, ⟨areaIndex (1,2,3),true,(388847/1000000)⟩, ⟨areaIndex (0,8,9),true,(104019/250000)⟩,
   ⟨areaIndex (0,5,9),true,(110623/250000)⟩, ⟨areaIndex (0,4,9),true,(77313/125000)⟩, ⟨areaIndex (0,3,5),true,(319639/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(479361/1000000)⟩, ⟨areaIndex (0,1,7),true,(322539/1000000)⟩, ⟨areaIndex (0,7,8),true,(229029/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(14703/100000)⟩, ⟨areaIndex (2,3,7),true,(6571/62500)⟩, ⟨areaIndex (0,3,8),true,(133639/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 55,[132, 31, 33],⟨areaIndex (1,4,5),true,(779223/1000000)⟩⟩, .regular ⟨.polynomial 56,[400, 395, 27],⟨areaIndex (1,4,8),true,(101043/200000)⟩⟩,
   .regular ⟨.polynomial 112,[45, 30, 38],⟨areaIndex (1,4,9),true,(288219/500000)⟩⟩, .regular ⟨.polynomial 57,[45, 398, 25],⟨areaIndex (1,5,7),true,(240317/500000)⟩⟩,
   .regular ⟨.polynomial 113,[46, 45, 116],⟨areaIndex (1,5,9),true,(791989/1000000)⟩⟩, .regular ⟨.polynomial 58,[400, 399, 28],⟨areaIndex (1,7,8),true,(374263/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[34, 347, 35],⟨areaIndex (1,7,8),false,(221909/500000)⟩⟩, .regular ⟨.polynomial 136,[17, 16, 57],⟨areaIndex (2,3,5),true,(359611/500000)⟩⟩,
   .regular ⟨.polynomial 137,[265, 42, 382],⟨areaIndex (2,3,8),false,(339113/500000)⟩⟩, .regular ⟨.polynomial 60,[19, 117, 114],⟨areaIndex (2,3,6),true,(73713/200000)⟩⟩,
   .regular ⟨.polynomial 61,[19, 37, 378],⟨areaIndex (2,5,9),true,(335749/1000000)⟩⟩, .regular ⟨.polynomial 138,[393, 38, 40],⟨areaIndex (2,8,9),true,(141383/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(141383/500000)⟩, ⟨areaIndex (2,5,9),true,(335749/1000000)⟩, ⟨areaIndex (2,3,6),true,(73713/200000)⟩,
   ⟨areaIndex (2,3,8),false,(339113/500000)⟩, ⟨areaIndex (2,3,5),true,(359611/500000)⟩, ⟨areaIndex (1,7,8),false,(221909/500000)⟩,
   ⟨areaIndex (1,7,8),true,(374263/1000000)⟩, ⟨areaIndex (1,5,9),true,(791989/1000000)⟩, ⟨areaIndex (1,5,7),true,(240317/500000)⟩,
   ⟨areaIndex (1,4,9),true,(288219/500000)⟩, ⟨areaIndex (1,4,8),true,(101043/200000)⟩, ⟨areaIndex (1,4,5),true,(779223/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 62,[386, 33, 381],⟨areaIndex (3,5,7),true,(479619/1000000)⟩⟩, .regular ⟨.polynomial 63,[387, 45, 380],⟨areaIndex (3,5,9),true,(141211/250000)⟩⟩,
   .regular ⟨.polynomial 114,[47, 40, 127],⟨areaIndex (4,5,6),true,(66293/125000)⟩⟩, .regular ⟨.polynomial 139,[48, 27, 384],⟨areaIndex (4,5,7),true,(470593/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[49, 32, 383],⟨areaIndex (4,5,9),true,(72013/125000)⟩⟩, .regular ⟨.polynomial 66,[31, 53, 127],⟨areaIndex (4,6,9),true,(47191/100000)⟩⟩,
   .support 69 ⟨areaIndex (0,1,7), areaIndex (1,7,8), areaIndex (0,1,8), (1023/1000)⟩ [25, 11] ⟨areaIndex (0,1,8),true,(11413/62500)⟩, .support 115 ⟨areaIndex (1,7,8), areaIndex (1,4,8), areaIndex (1,4,7), (1023/1000)⟩ [13, 98] ⟨areaIndex (1,4,7),true,(33003/200000)⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,3,4, false⟩,[384, 59, 439, 65, 438, 425, 411],⟨areaIndex (3,4,6),true,(4141/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[385, 60, 440, 66, 38, 17, 30],⟨areaIndex (5,6,7),true,(255423/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,8, true⟩,[386, 61, 441, 67, 433, 53, 56],⟨areaIndex (5,6,8),true,(62653/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,9, true⟩,[387, 62, 442, 68, 26, 18, 12],⟨areaIndex (5,6,9),true,(469499/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(469499/1000000)⟩, ⟨areaIndex (5,6,8),true,(62653/500000)⟩, ⟨areaIndex (5,6,7),true,(255423/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(4141/31250)⟩, ⟨areaIndex (1,4,7),true,(33003/200000)⟩, ⟨areaIndex (0,1,8),true,(11413/62500)⟩,
   ⟨areaIndex (4,6,9),true,(47191/100000)⟩, ⟨areaIndex (4,5,9),true,(72013/125000)⟩, ⟨areaIndex (4,5,7),true,(470593/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(66293/125000)⟩, ⟨areaIndex (3,5,9),true,(141211/250000)⟩, ⟨areaIndex (3,5,7),true,(479619/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,2), 6,7,8, false⟩,[388, 63, 443, 69, 32, 18, 406],⟨areaIndex (6,7,8),true,(199139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[389, 64, 444, 70, 434, 53, 52],⟨areaIndex (6,7,9),true,(120409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,8,9, true⟩,[390, 65, 445, 71, 28, 91, 14],⟨areaIndex (6,8,9),true,(10501/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,2,6, true⟩,[383, 64, 436, 42, 446, 17, 115],⟨areaIndex (2,6,7),true,(70161/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 6,3,9, false⟩,[108, 66, 422, 47, 376, 106],⟨areaIndex (3,6,9),false,(561961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[377, 66, 57, 432, 428, 8, 11],⟨areaIndex (4,6,7),true,(159287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[377, 15, 72, 429, 433, 243, 17],⟨areaIndex (3,6,7),true,(6767/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,1,5, false⟩,[378, 64, 62, 29, 378],⟨areaIndex (1,5,8),false,(282191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[379, 65, 63, 30, 33, 423, 24],⟨areaIndex (2,3,8),true,(492003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,5, true⟩,[380, 66, 64, 31, 382, 412],⟨areaIndex (3,5,8),false,(180263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[381, 67, 65, 32, 437, 247, 21],⟨areaIndex (3,7,8),true,(12669/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[382, 68, 66, 33, 35, 410, 21],⟨areaIndex (3,8,9),true,(408309/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(408309/1000000)⟩, ⟨areaIndex (3,7,8),true,(12669/40000)⟩, ⟨areaIndex (3,5,8),false,(180263/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(492003/1000000)⟩, ⟨areaIndex (1,5,8),false,(282191/1000000)⟩, ⟨areaIndex (3,6,7),true,(6767/50000)⟩,
   ⟨areaIndex (4,6,7),true,(159287/1000000)⟩, ⟨areaIndex (3,6,9),false,(561961/1000000)⟩, ⟨areaIndex (2,6,7),true,(70161/500000)⟩,
   ⟨areaIndex (6,8,9),true,(10501/25000)⟩, ⟨areaIndex (6,7,9),true,(120409/1000000)⟩, ⟨areaIndex (6,7,8),true,(199139/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,4,5, true⟩,[383, 69, 67, 34, 383],⟨areaIndex (4,5,8),false,(44877/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,4,7, true⟩,[384, 70, 68, 35, 17, 21],⟨areaIndex (4,7,8),true,(143719/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,4,9, true⟩,[385, 71, 69, 36, 35, 21],⟨areaIndex (4,8,9),true,(48943/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 6,0,9, false⟩,[118, 65, 433, 438, 399, 43, 41],⟨areaIndex (0,6,9),false,(43603/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 6,1,5, true⟩,[119, 66, 434, 439, 39, 71],⟨areaIndex (1,5,6),true,(158567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 6,1,9, false⟩,[120, 67, 435, 440, 38, 106],⟨areaIndex (1,6,9),true,(209767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 6,2,5, true⟩,[121, 68, 436, 441, 393, 429, 76],⟨areaIndex (2,5,6),false,(357209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 6,3,5, true⟩,[122, 69, 437, 442, 392, 422, 9],⟨areaIndex (3,5,6),false,(339743/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 6,3,8, true⟩,[123, 70, 438, 443, 124, 420],⟨areaIndex (3,6,8),false,(221601/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 6,4,5, true⟩,[124, 71, 439, 444, 392, 8],⟨areaIndex (4,5,6),false,(155869/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 6,5,9, false⟩,[125, 72, 440, 445, 389, 29, 413],⟨areaIndex (5,6,9),false,(509247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 6,8,9, false⟩,[126, 73, 441, 446, 388, 8],⟨areaIndex (6,8,9),false,(223159/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (6,8,9),false,(223159/500000)⟩, ⟨areaIndex (5,6,9),false,(509247/1000000)⟩, ⟨areaIndex (4,5,6),false,(155869/250000)⟩,
   ⟨areaIndex (3,6,8),false,(221601/500000)⟩, ⟨areaIndex (3,5,6),false,(339743/500000)⟩, ⟨areaIndex (2,5,6),false,(357209/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(209767/1000000)⟩, ⟨areaIndex (1,5,6),true,(158567/1000000)⟩, ⟨areaIndex (0,6,9),false,(43603/200000)⟩,
   ⟨areaIndex (4,8,9),true,(48943/125000)⟩, ⟨areaIndex (4,7,8),true,(143719/500000)⟩, ⟨areaIndex (4,5,8),false,(44877/250000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,8,9, true⟩,[391, 416, 76, 44, 113, 415],⟨areaIndex (7,8,9),true,(47293/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,8), 6,2,9, false⟩,[42, 24, 443, 444, 455, 76, 37],⟨areaIndex (2,6,9),true,(66667/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 6,0,1, false⟩,[391, 23, 8, 444, 31, 56],⟨areaIndex (0,1,6),true,(13709/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 6,0,5, true⟩,[392, 24, 9, 445, 476, 462, 54],⟨areaIndex (0,5,6),true,(68003/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 6,1,8, false⟩,[393, 25, 10, 446, 393],⟨areaIndex (1,6,8),false,(125951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 6,1,9, true⟩,[394, 26, 11, 447, 394],⟨areaIndex (1,6,9),false,(121359/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 6,4,8, false⟩,[395, 27, 12, 448, 52, 15],⟨areaIndex (4,6,8),true,(328973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[396, 6, 83, 49, 480, 466, 58],⟨areaIndex (0,5,7),true,(266073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[397, 7, 84, 50, 461, 432, 431],⟨areaIndex (3,4,7),true,(101859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[314, 431, 91, 24, 409, 408],⟨areaIndex (1,2,8),false,(64437/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,3, true⟩,[49, 23, 440, 68, 49],⟨areaIndex (2,3,7),false,(268501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,6, false⟩,[398, 43, 68, 444, 478, 79, 7],⟨areaIndex (0,6,7),true,(4079/31250)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(4079/31250)⟩, ⟨areaIndex (2,3,7),false,(268501/1000000)⟩, ⟨areaIndex (1,2,8),false,(64437/100000)⟩,
   ⟨areaIndex (3,4,7),true,(101859/1000000)⟩, ⟨areaIndex (0,5,7),true,(266073/1000000)⟩, ⟨areaIndex (4,6,8),true,(328973/1000000)⟩,
   ⟨areaIndex (1,6,9),false,(121359/500000)⟩, ⟨areaIndex (1,6,8),false,(125951/1000000)⟩, ⟨areaIndex (0,5,6),true,(68003/500000)⟩,
   ⟨areaIndex (0,1,6),true,(13709/125000)⟩, ⟨areaIndex (2,6,9),true,(66667/500000)⟩, ⟨areaIndex (7,8,9),true,(47293/500000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,3, true⟩,[133, 429, 25, 434, 409, 463],⟨areaIndex (1,3,8),false,(133701/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, true⟩,[134, 430, 26, 435, 466, 408, 41],⟨areaIndex (1,4,8),false,(27969/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, true⟩,[135, 431, 27, 436, 319, 3],⟨areaIndex (2,3,8),false,(33471/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,4,9, false⟩,[136, 432, 28, 437, 438, 399, 140],⟨areaIndex (4,8,9),false,(146753/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,3,5, true⟩,[35, 38, 101, 33, 20, 402],⟨areaIndex (3,5,7),false,(582583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,6, false⟩,[136, 434, 27, 98, 85, 13, 5],⟨areaIndex (0,6,8),true,(19779/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, true⟩,[137, 435, 28, 99, 65, 62],⟨areaIndex (1,5,8),true,(197439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,4,5, true⟩,[20, 41, 435, 45, 21, 403],⟨areaIndex (4,5,7),false,(114953/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,4,9, true⟩,[21, 42, 436, 46, 51, 50],⟨areaIndex (4,7,9),true,(111199/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,5,6, true⟩,[22, 43, 437, 47, 22],⟨areaIndex (5,6,7),false,(147919/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,8,9, true⟩,[23, 44, 438, 48, 437, 43],⟨areaIndex (7,8,9),true,(49349/500000)⟩⟩, .regular ⟨.barycentric ⟨(6,9,8), 7,1,6, false⟩,[23, 0, 45, 46, 465, 17],⟨areaIndex (1,6,7),false,(98473/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,6,7),false,(98473/1000000)⟩, ⟨areaIndex (7,8,9),true,(49349/500000)⟩, ⟨areaIndex (5,6,7),false,(147919/500000)⟩,
   ⟨areaIndex (4,7,9),true,(111199/500000)⟩, ⟨areaIndex (4,5,7),false,(114953/200000)⟩, ⟨areaIndex (1,5,8),true,(197439/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(19779/125000)⟩, ⟨areaIndex (3,5,7),false,(582583/1000000)⟩, ⟨areaIndex (4,8,9),false,(146753/250000)⟩,
   ⟨areaIndex (2,3,8),false,(33471/50000)⟩, ⟨areaIndex (1,4,8),false,(27969/50000)⟩, ⟨areaIndex (1,3,8),false,(133701/200000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(6,9,8), 7,1,8, false⟩,[24, 1, 46, 47, 19, 413],⟨areaIndex (1,7,8),false,(412593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(6,9,8), 7,1,9, false⟩,[25, 2, 47, 48, 31, 138],⟨areaIndex (1,7,9),true,(238913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(6,9,8), 7,2,9, false⟩,[26, 3, 48, 49, 24, 62],⟨areaIndex (2,7,9),true,(10577/100000)⟩⟩, .regular ⟨.barycentric ⟨(6,9,8), 7,4,8, true⟩,[27, 4, 49, 50, 132, 11],⟨areaIndex (4,7,8),false,(48023/125000)⟩⟩,
   .regular ⟨.polynomial 77,[25, 16, 471],⟨areaIndex (0,1,7),true,(833/2500)⟩⟩, .regular ⟨.polynomial 78,[26, 95, 35],⟨areaIndex (0,1,9),true,(97893/200000)⟩⟩,
   .regular ⟨.polynomial 0,[22, 487, 446],⟨areaIndex (0,5,9),true,(452073/1000000)⟩⟩, .regular ⟨.polynomial 79,[87, 488, 8],⟨areaIndex (0,8,9),true,(420727/1000000)⟩⟩,
   .regular ⟨.polynomial 117,[78, 13, 113],⟨areaIndex (1,4,5),true,(795939/1000000)⟩⟩, .regular ⟨.polynomial 81,[480, 475, 26],⟨areaIndex (1,4,8),true,(514973/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[20, 481, 476],⟨areaIndex (4,6,8),false,(18669/50000)⟩⟩, .regular ⟨.polynomial 82,[63, 9, 14],⟨areaIndex (1,4,9),true,(313163/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(313163/500000)⟩, ⟨areaIndex (4,6,8),false,(18669/50000)⟩, ⟨areaIndex (1,4,8),true,(514973/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(795939/1000000)⟩, ⟨areaIndex (0,8,9),true,(420727/1000000)⟩, ⟨areaIndex (0,5,9),true,(452073/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(97893/200000)⟩, ⟨areaIndex (0,1,7),true,(833/2500)⟩, ⟨areaIndex (4,7,8),false,(48023/125000)⟩,
   ⟨areaIndex (2,7,9),true,(10577/100000)⟩, ⟨areaIndex (1,7,9),true,(238913/1000000)⟩, ⟨areaIndex (1,7,8),false,(412593/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 83,[43, 479, 62],⟨areaIndex (1,5,7),true,(50699/100000)⟩⟩, .regular ⟨.polynomial 140,[0, 11, 453],⟨areaIndex (1,5,9),true,(838903/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[481, 480, 61],⟨areaIndex (1,7,8),true,(385139/1000000)⟩⟩, .regular ⟨.polynomial 84,[14, 482, 481],⟨areaIndex (6,7,8),false,(226593/1000000)⟩⟩,
   .regular ⟨.polynomial 141,[482, 46, 61],⟨areaIndex (1,8,9),true,(722807/1000000)⟩⟩, .regular ⟨.polynomial 1,[430, 2, 18],⟨areaIndex (1,7,9),false,(271921/1000000)⟩⟩,
   .regular ⟨.polynomial 142,[475, 472, 52],⟨areaIndex (2,4,8),true,(236719/500000)⟩⟩, .regular ⟨.polynomial 143,[100, 16, 459],⟨areaIndex (2,5,9),true,(1729/5000)⟩⟩,
   .regular ⟨.polynomial 118,[474, 17, 21],⟨areaIndex (2,8,9),true,(74367/250000)⟩⟩, .regular ⟨.polynomial 86,[467, 58, 462],⟨areaIndex (3,5,7),true,(20109/40000)⟩⟩,
   .regular ⟨.polynomial 86,[29, 468, 463],⟨areaIndex (3,7,8),false,(396583/1000000)⟩⟩, .regular ⟨.polynomial 3,[469, 59, 462],⟨areaIndex (3,5,9),true,(594309/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(594309/1000000)⟩, ⟨areaIndex (3,7,8),false,(396583/1000000)⟩, ⟨areaIndex (3,5,7),true,(20109/40000)⟩,
   ⟨areaIndex (2,8,9),true,(74367/250000)⟩, ⟨areaIndex (2,5,9),true,(1729/5000)⟩, ⟨areaIndex (2,4,8),true,(236719/500000)⟩,
   ⟨areaIndex (1,7,9),false,(271921/1000000)⟩, ⟨areaIndex (1,8,9),true,(722807/1000000)⟩, ⟨areaIndex (6,7,8),false,(226593/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(385139/1000000)⟩, ⟨areaIndex (1,5,9),true,(838903/1000000)⟩, ⟨areaIndex (1,5,7),true,(50699/100000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 144,[129, 41, 73],⟨areaIndex (4,5,6),true,(136891/250000)⟩⟩, .regular ⟨.polynomial 88,[130, 59, 466],⟨areaIndex (4,5,7),true,(473723/1000000)⟩⟩,
   .regular ⟨.polynomial 145,[68, 29, 72],⟨areaIndex (4,6,9),true,(251047/500000)⟩⟩, .regular ⟨.polynomial 146,[518, 20, 129, 47, 59],⟨areaIndex (0,2,5),true,(81953/250000)⟩⟩,
   .regular ⟨.polynomial 147,[49, 80, 23, 499, 28],⟨areaIndex (0,1,4),true,(249231/500000)⟩⟩, .regular ⟨.polynomial 90,[506, 14, 504, 19, 40],⟨areaIndex (1,4,7),true,(83001/500000)⟩⟩,
   .regular ⟨.polynomial 148,[41, 30, 505, 496, 15],⟨areaIndex (1,3,6),false,(37117/250000)⟩⟩, .regular ⟨.polynomial 149,[502, 16, 1, 497, 31],⟨areaIndex (1,4,8),true,(520509/1000000)⟩⟩,
   .regular ⟨.polynomial 150,[495, 11, 492, 13, 41],⟨areaIndex (2,4,9),true,(118789/1000000)⟩⟩, .regular ⟨.polynomial 151,[1, 480, 21, 481, 41],⟨areaIndex (1,3,4),true,(45423/250000)⟩⟩,
   .regular ⟨.polynomial 152,[4, 139, 2, 8, 453],⟨areaIndex (4,7,8),true,(74391/250000)⟩⟩, .regular ⟨.polynomial 153,[112, 476, 51, 481, 42],⟨areaIndex (0,5,8),true,(93499/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(93499/1000000)⟩, ⟨areaIndex (4,7,8),true,(74391/250000)⟩, ⟨areaIndex (1,3,4),true,(45423/250000)⟩,
   ⟨areaIndex (2,4,9),true,(118789/1000000)⟩, ⟨areaIndex (1,4,8),true,(520509/1000000)⟩, ⟨areaIndex (1,3,6),false,(37117/250000)⟩,
   ⟨areaIndex (1,4,7),true,(83001/500000)⟩, ⟨areaIndex (0,1,4),true,(249231/500000)⟩, ⟨areaIndex (0,2,5),true,(81953/250000)⟩,
   ⟨areaIndex (4,6,9),true,(251047/500000)⟩, ⟨areaIndex (4,5,7),true,(473723/1000000)⟩, ⟨areaIndex (4,5,6),true,(136891/250000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 154,[27, 482, 41, 487, 457],⟨areaIndex (4,5,8),true,(93703/1000000)⟩⟩, .regular ⟨.polynomial 121,[28, 478, 24, 0, 41],⟨areaIndex (1,5,8),true,(2643/12500)⟩⟩,
   .regular ⟨.polynomial 155,[13, 479, 1, 88, 42],⟨areaIndex (5,6,8),true,(130239/1000000)⟩⟩, .regular ⟨.polynomial 156,[51, 505, 45, 506, 23],⟨areaIndex (0,1,6),true,(23703/200000)⟩⟩,
   .regular ⟨.polynomial 157,[531, 88, 60, 62, 69],⟨areaIndex (0,6,9),true,(173001/1000000)⟩⟩, .regular ⟨.polynomial 91,[532, 86, 47, 63, 73],⟨areaIndex (2,6,8),true,(5519/20000)⟩⟩,
   .regular ⟨.polynomial 158,[509, 0, 508, 86, 26],⟨areaIndex (1,2,6),true,(170849/1000000)⟩⟩, .regular ⟨.polynomial 159,[514, 4, 509, 18, 32],⟨areaIndex (1,5,6),true,(21103/125000)⟩⟩,
   .regular ⟨.polynomial 160,[515, 89, 510, 17, 33],⟨areaIndex (1,6,9),true,(229681/1000000)⟩⟩, .regular ⟨.polynomial 160,[516, 90, 511, 18, 63],⟨areaIndex (4,6,8),true,(14133/40000)⟩⟩,
   .regular ⟨.polynomial 160,[64, 35, 517, 91, 512],⟨areaIndex (4,6,9),false,(277217/500000)⟩⟩, .regular ⟨.polynomial 161,[514, 92, 513, 93, 65],⟨areaIndex (6,7,8),true,(103539/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(103539/500000)⟩, ⟨areaIndex (4,6,9),false,(277217/500000)⟩, ⟨areaIndex (4,6,8),true,(14133/40000)⟩,
   ⟨areaIndex (1,6,9),true,(229681/1000000)⟩, ⟨areaIndex (1,5,6),true,(21103/125000)⟩, ⟨areaIndex (1,2,6),true,(170849/1000000)⟩,
   ⟨areaIndex (2,6,8),true,(5519/20000)⟩, ⟨areaIndex (0,6,9),true,(173001/1000000)⟩, ⟨areaIndex (0,1,6),true,(23703/200000)⟩,
   ⟨areaIndex (5,6,8),true,(130239/1000000)⟩, ⟨areaIndex (1,5,8),true,(2643/12500)⟩, ⟨areaIndex (4,5,8),true,(93703/1000000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 162,[99, 0, 89, 2, 75],⟨areaIndex (4,6,7),true,(10613/62500)⟩⟩, .regular ⟨.polynomial 163,[0, 94, 3, 95, 33],⟨areaIndex (4,6,9),true,(502529/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[45, 51, 531, 35, 32],⟨areaIndex (0,7,8),true,(252661/1000000)⟩⟩, .regular ⟨.polynomial 164,[526, 16, 36, 66, 28],⟨areaIndex (1,4,7),true,(168699/1000000)⟩⟩,
   .regular ⟨.polynomial 165,[493, 98, 492, 4, 54],⟨areaIndex (7,8,9),true,(102949/1000000)⟩⟩, .regular ⟨.polynomial 166,[59, 507, 2, 11, 37],⟨areaIndex (0,2,8),true,(186319/500000)⟩⟩,
   .regular ⟨.polynomial 125,[22, 500, 16, 502, 65],⟨areaIndex (4,5,8),true,(50913/500000)⟩⟩, .regular ⟨.polynomial 126,[23, 496, 40, 0, 51],⟨areaIndex (1,5,8),true,(228079/1000000)⟩⟩,
   .regular ⟨.polynomial 126,[24, 497, 41, 1, 96],⟨areaIndex (4,7,8),true,(155257/500000)⟩⟩, .regular ⟨.polynomial 167,[1, 102, 523, 496, 470],⟨areaIndex (5,6,8),true,(138207/1000000)⟩⟩,
   .regular ⟨.polynomial 168,[16, 1, 512, 12, 42],⟨areaIndex (2,4,8),true,(104633/200000)⟩⟩, .regular ⟨.polynomial 169,[17, 500, 513, 1, 43],⟨areaIndex (2,5,8),true,(169981/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(169981/1000000)⟩, ⟨areaIndex (2,4,8),true,(104633/200000)⟩, ⟨areaIndex (5,6,8),true,(138207/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(155257/500000)⟩, ⟨areaIndex (1,5,8),true,(228079/1000000)⟩, ⟨areaIndex (4,5,8),true,(50913/500000)⟩,
   ⟨areaIndex (0,2,8),true,(186319/500000)⟩, ⟨areaIndex (7,8,9),true,(102949/1000000)⟩, ⟨areaIndex (1,4,7),true,(168699/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(252661/1000000)⟩, ⟨areaIndex (4,6,9),true,(502529/1000000)⟩, ⟨areaIndex (4,6,7),true,(10613/62500)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 170,[18, 7, 514, 105, 44],⟨areaIndex (2,8,9),true,(297769/1000000)⟩⟩, .regular ⟨.polynomial 171,[509, 3, 507, 15, 88],⟨areaIndex (4,5,8),true,(103141/1000000)⟩⟩,
   .regular ⟨.polynomial 172,[56, 502, 543, 48, 44],⟨areaIndex (0,5,9),true,(113579/250000)⟩⟩, .regular ⟨.polynomial 173,[22, 46, 55, 18, 87],⟨areaIndex (0,1,9),true,(124171/250000)⟩⟩,
   .regular ⟨.polynomial 22,[0, 11, 545, 47, 46],⟨areaIndex (0,8,9),true,(108813/250000)⟩⟩, .regular ⟨.polynomial 174,[24, 4, 0, 87, 89],⟨areaIndex (0,2,9),true,(30681/125000)⟩⟩,
   .regular ⟨.polynomial 175,[544, 111, 21, 5, 479],⟨areaIndex (2,6,9),true,(71091/500000)⟩⟩, .regular ⟨.polynomial 94,[22, 14, 50, 113, 91],⟨areaIndex (1,7,9),true,(247979/1000000)⟩⟩,
   .regular ⟨.polynomial 176,[6, 165, 8, 39, 9, 565, 479],⟨areaIndex (0,1,8),true,(193499/1000000)⟩⟩, .regular ⟨.polynomial 26,[58, 505, 540, 15, 37, 560, 535],⟨areaIndex (0,2,4),false,(424807/500000)⟩⟩,
   .regular ⟨.polynomial 177,[536, 7, 115, 567, 25, 34, 483],⟨areaIndex (0,5,6),true,(136009/1000000)⟩⟩, .regular ⟨.polynomial 27,[10, 31, 54, 562, 549, 77, 103],⟨areaIndex (1,2,8),true,(5377/10000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(5377/10000)⟩, ⟨areaIndex (0,5,6),true,(136009/1000000)⟩, ⟨areaIndex (0,2,4),false,(424807/500000)⟩,
   ⟨areaIndex (0,1,8),true,(193499/1000000)⟩, ⟨areaIndex (1,7,9),true,(247979/1000000)⟩, ⟨areaIndex (2,6,9),true,(71091/500000)⟩,
   ⟨areaIndex (0,2,9),true,(30681/125000)⟩, ⟨areaIndex (0,8,9),true,(108813/250000)⟩, ⟨areaIndex (0,1,9),true,(124171/250000)⟩,
   ⟨areaIndex (0,5,9),true,(113579/250000)⟩, ⟨areaIndex (4,5,8),true,(103141/1000000)⟩, ⟨areaIndex (2,8,9),true,(297769/1000000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 27,[11, 32, 55, 563, 550, 78, 86],⟨areaIndex (0,6,9),true,(45481/250000)⟩⟩, .regular ⟨.polynomial 28,[1, 554, 12, 68, 551, 22, 486],⟨areaIndex (0,2,7),true,(228539/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[58, 506, 541, 9, 540, 555, 59],⟨areaIndex (0,6,9),false,(52299/250000)⟩⟩, .regular ⟨.polynomial 178,[50, 556, 26, 12, 49, 2, 77],⟨areaIndex (0,4,9),true,(724219/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[54, 44, 517, 42, 522, 24, 495],⟨areaIndex (3,7,8),true,(334123/1000000)⟩⟩, .regular ⟨.polynomial 179,[568, 64, 121, 574, 3, 33, 500],⟨areaIndex (0,6,7),true,(16931/125000)⟩⟩,
   .regular ⟨.polynomial 180,[569, 64, 11, 575, 12, 34, 501],⟨areaIndex (0,6,9),true,(7277/40000)⟩⟩, .regular ⟨.polynomial 180,[570, 65, 12, 576, 13, 35, 4],⟨areaIndex (1,2,5),true,(63423/100000)⟩⟩,
   .regular ⟨.polynomial 181,[19, 577, 15, 0, 14, 24, 495],⟨areaIndex (0,2,8),true,(98189/250000)⟩⟩, .regular ⟨.polynomial 182,[126, 578, 16, 37, 2, 25, 496],⟨areaIndex (0,6,8),true,(84091/500000)⟩⟩,
   .regular ⟨.polynomial 129,[533, 549, 60, 553, 97, 38, 51],⟨areaIndex (4,5,7),true,(97797/200000)⟩⟩, .regular ⟨.polynomial 183,[534, 38, 59, 554, 530, 39, 52],⟨areaIndex (4,5,9),true,(77737/125000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(77737/125000)⟩, ⟨areaIndex (4,5,7),true,(97797/200000)⟩, ⟨areaIndex (0,6,8),true,(84091/500000)⟩,
   ⟨areaIndex (0,2,8),true,(98189/250000)⟩, ⟨areaIndex (1,2,5),true,(63423/100000)⟩, ⟨areaIndex (0,6,9),true,(7277/40000)⟩,
   ⟨areaIndex (0,6,7),true,(16931/125000)⟩, ⟨areaIndex (3,7,8),true,(334123/1000000)⟩, ⟨areaIndex (0,4,9),true,(724219/1000000)⟩,
   ⟨areaIndex (0,6,9),false,(52299/250000)⟩, ⟨areaIndex (0,2,7),true,(228539/1000000)⟩, ⟨areaIndex (0,6,9),true,(45481/250000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 184,[99, 550, 7, 555, 532, 551, 53],⟨areaIndex (4,7,8),true,(331353/1000000)⟩⟩, .regular ⟨.polynomial 99,[576, 68, 18, 16, 19, 551, 99],⟨areaIndex (0,6,9),true,(182441/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[577, 69, 19, 17, 20, 552, 11],⟨areaIndex (1,2,8),true,(14049/25000)⟩⟩, .regular ⟨.polynomial 185,[37, 18, 1, 55, 11, 553, 500],⟨areaIndex (0,4,6),true,(171717/500000)⟩⟩,
   .regular ⟨.polynomial 186,[4, 1, 68, 56, 55, 32, 501],⟨areaIndex (2,4,5),true,(368217/500000)⟩⟩, .regular ⟨.polynomial 187,[137, 57, 39, 33, 5, 555, 502],⟨areaIndex (4,5,6),true,(27577/50000)⟩⟩,
   .regular ⟨.polynomial 38,[62, 45, 19, 568, 581, 76, 522],⟨areaIndex (2,5,6),true,(144973/500000)⟩⟩, .regular ⟨.polynomial 188,[582, 23, 13, 569, 17, 46, 523],⟨areaIndex (2,6,7),true,(77003/500000)⟩⟩,
   .regular ⟨.polynomial 189,[583, 75, 10, 570, 11, 47, 524],⟨areaIndex (2,6,8),true,(302371/1000000)⟩⟩, .regular ⟨.polynomial 39,[534, 571, 547, 79, 33, 25, 506],⟨areaIndex (2,5,7),true,(170449/1000000)⟩⟩,
   .regular ⟨.polynomial 190,[60, 0, 109, 14, 569, 5, 423],⟨areaIndex (1,4,7),true,(180881/1000000)⟩⟩, .regular ⟨.polynomial 191,[0, 35, 10, 15, 63, 1, 94],⟨areaIndex (2,4,5),true,(7989/10000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(7989/10000)⟩, ⟨areaIndex (1,4,7),true,(180881/1000000)⟩, ⟨areaIndex (2,5,7),true,(170449/1000000)⟩,
   ⟨areaIndex (2,6,8),true,(302371/1000000)⟩, ⟨areaIndex (2,6,7),true,(77003/500000)⟩, ⟨areaIndex (2,5,6),true,(144973/500000)⟩,
   ⟨areaIndex (4,5,6),true,(27577/50000)⟩, ⟨areaIndex (2,4,5),true,(368217/500000)⟩, ⟨areaIndex (0,4,6),true,(171717/500000)⟩,
   ⟨areaIndex (1,2,8),true,(14049/25000)⟩, ⟨areaIndex (0,6,9),true,(182441/1000000)⟩, ⟨areaIndex (4,7,8),true,(331353/1000000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 41,[147, 2, 137, 0, 111, 5, 425],⟨areaIndex (4,6,7),true,(176673/1000000)⟩⟩, .regular ⟨.polynomial 192,[2, 4, 12, 54, 65, 5, 96],⟨areaIndex (2,4,6),true,(92811/200000)⟩⟩,
   .regular ⟨.polynomial 193,[538, 10, 579, 8, 35, 1, 51],⟨areaIndex (0,5,7),true,(294891/1000000)⟩⟩, .regular ⟨.polynomial 194,[46, 11, 34, 2, 580, 53, 52],⟨areaIndex (0,7,8),true,(261731/1000000)⟩⟩,
   .regular ⟨.polynomial 195,[2, 1, 12, 6, 591, 17, 102],⟨areaIndex (0,2,4),true,(814159/1000000)⟩⟩, .regular ⟨.polynomial 195,[31, 103, 3, 2, 592, 18, 7],⟨areaIndex (0,4,6),false,(404971/1000000)⟩⟩,
   .regular ⟨.polynomial 196,[32, 86, 14, 556, 593, 17, 2],⟨areaIndex (2,4,6),false,(247891/500000)⟩⟩, .regular ⟨.polynomial 197,[594, 1, 0],⟨areaIndex (0,2,4),false,(807753/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,2,4),false,(807753/1000000)⟩, ⟨areaIndex (2,4,6),false,(247891/500000)⟩, ⟨areaIndex (0,4,6),false,(404971/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(814159/1000000)⟩, ⟨areaIndex (0,7,8),true,(261731/1000000)⟩, ⟨areaIndex (0,5,7),true,(294891/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(92811/200000)⟩, ⟨areaIndex (4,6,7),true,(176673/1000000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 3) (u := 0)
    (index := areaIndex (0,2,4)) (low := (814159/1000000))
    (high := (807753/1000000)) hb43
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhlmppStage0
