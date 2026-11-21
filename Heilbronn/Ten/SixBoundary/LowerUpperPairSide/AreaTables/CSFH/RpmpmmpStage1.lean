module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rpmpmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmpmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((6387/50000),(182551/500000)), ((106619/1000000),(454779/1000000)), ((205521/500000),(12997/15625)), ((83279/200000),(682291/1000000)), ((205521/500000),(703547/1000000)), ((381319/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((252021/500000),(418499/500000)), ((182773/500000),(12653/20000)), ((98933/500000),(490309/1000000)), ((685751/1000000),(867813/1000000)), ((788573/1000000),(1)), ((127829/1000000),(61939/125000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) true,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) false, Bracket.fact (5,7,9) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (0,3,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (1,4,7) false,
   Bracket.fact (0,7,9) false, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(480960223921/1000000000000)⟩, ⟨areaIndex (2,4,9),false,(294479/500000)⟩, ⟨areaIndex (2,4,5),false,(366995643741/500000000000)⟩,
   ⟨areaIndex (2,3,4),false,(294479/500000)⟩, ⟨areaIndex (1,5,9),false,(118276499241/125000000000)⟩, ⟨areaIndex (1,4,9),false,(854466912333/1000000000000)⟩,
   ⟨areaIndex (1,3,4),false,(153324156983/200000000000)⟩, ⟨areaIndex (0,8,9),false,(370027694963/500000000000)⟩, ⟨areaIndex (0,5,9),false,(43613/50000)⟩,
   ⟨areaIndex (0,4,9),false,(436111708631/500000000000)⟩, ⟨areaIndex (0,4,5),false,(30683795311/50000000000)⟩, ⟨areaIndex (0,3,5),false,(43613/50000)⟩,
   ⟨areaIndex (0,3,4),false,(75361067149/100000000000)⟩, ⟨areaIndex (0,2,9),false,(92495719/195312500)⟩, ⟨areaIndex (0,2,5),false,(566838161/781250000)⟩,
   ⟨areaIndex (0,2,4),false,(40771196993/50000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(205521/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(7416098479/15625000000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(1592285001/7812500000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(349644046741/1000000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(3130856883/15625000000)⟩, ⟨areaIndex (0,4,9),true,(102228464071/250000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(12423/31250)⟩, ⟨areaIndex (0,3,4),true,(411740630617/1000000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(40533644733/250000000000)⟩, ⟨areaIndex (0,2,4),true,(205521/500000)⟩, ⟨areaIndex (0,2,3),true,(24638932851/100000000000)⟩,
   ⟨areaIndex (0,1,9),true,(100741804111/1000000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(7275299701/50000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (480960223921/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (294479/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (366995643741/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (294479/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (118276499241/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (854466912333/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (153324156983/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (370027694963/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (43613/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (436111708631/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (30683795311/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (43613/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (75361067149/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (92495719/195312500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (566838161/781250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (40771196993/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (205521/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (7416098479/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (1592285001/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (349644046741/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (3130856883/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (102228464071/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (12423/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (411740630617/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (40533644733/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (205521/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (24638932851/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (100741804111/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (7275299701/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (1,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (3,4,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,3,5,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 3 2 4 5 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 4 0 3 7 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 4 0 5 7 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 4 3 5 7 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 7 9 0 3 4 5

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,3,5,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,4,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,4,7,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,5,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (3,4,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (4,5,8,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def terms22 : SignedPoly := [((1),[(4,5,7),(3,4,5)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(3,5,7)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms23 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,3,4) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,3,5) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,3,4) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,4,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (2,5,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (2,8,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (4,5,9) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨9,0,1,2,5⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 4 7 0 2 3 5

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 5 8 2 3 4 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 7 8 0 2 3 5

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 7 9 2 3 4 5

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 8 9 0 2 3 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,3,4,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,3,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨3,0,4,5,9⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 2 5 0 3 7 9

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 3 7 0 2 4 9

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 5 8 0 3 4 9

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (0,5,7,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (2,3,5,7)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (2,4,7,9)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨0,1,2,5,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 4 8 0 2 3 5

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 5 7 0 3 4 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 5 8 0 2 3 4

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (2,4,5,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 4 7 0 1 2 9

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 0 4 3 5 7 9

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (2,3,4,7)

def clause56 : Clause := [(relation56.index facts true).getD []]

def terms57 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   clause57_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 42, 20],⟨areaIndex (0,5,8),false,(106919/250000)⟩⟩, .regular ⟨.polynomial 1,[41, 40, 18],⟨areaIndex (0,5,9),true,(193187/500000)⟩⟩,
   .regular ⟨.polynomial 2,[37, 36, 19],⟨areaIndex (1,5,9),true,(97453/250000)⟩⟩, .regular ⟨.polynomial 3,[3, 26, 23],⟨areaIndex (3,4,8),false,(294961/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[54, 28, 50, 34, 7],⟨areaIndex (0,3,9),true,(51961/500000)⟩⟩, .regular ⟨.polynomial 5,[37, 29, 35, 30, 8],⟨areaIndex (3,5,9),true,(59501/500000)⟩⟩,
   .regular ⟨.polynomial 6,[55, 27, 49, 34, 8],⟨areaIndex (0,4,7),true,(191593/1000000)⟩⟩, .regular ⟨.polynomial 7,[53, 27, 49, 32, 17],⟨areaIndex (3,4,8),true,(52339/500000)⟩⟩,
   .regular ⟨.polynomial 8,[50, 27, 49, 28, 18],⟨areaIndex (4,8,9),true,(417/4000)⟩⟩, .regular ⟨.polynomial 9,[54, 29, 52, 32, 9],⟨areaIndex (0,5,8),true,(130817/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[42, 30, 39, 33, 10],⟨areaIndex (2,5,8),true,(21407/125000)⟩⟩, .regular ⟨.polynomial 11,[40, 55, 32, 61, 39, 56, 23],⟨areaIndex (2,5,7),true,(191/1000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(191/1000)⟩, ⟨areaIndex (2,5,8),true,(21407/125000)⟩, ⟨areaIndex (0,5,8),true,(130817/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(417/4000)⟩, ⟨areaIndex (3,4,8),true,(52339/500000)⟩, ⟨areaIndex (0,4,7),true,(191593/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(59501/500000)⟩, ⟨areaIndex (0,3,9),true,(51961/500000)⟩, ⟨areaIndex (3,4,8),false,(294961/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(97453/250000)⟩, ⟨areaIndex (0,5,9),true,(193187/500000)⟩, ⟨areaIndex (0,5,8),false,(106919/250000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[56, 39, 34, 61, 7, 40, 15],⟨areaIndex (0,7,9),true,(125371/1000000)⟩⟩, .regular ⟨.polynomial 13,[30, 62, 0, 42, 11, 41, 14],⟨areaIndex (0,5,7),true,(106707/500000)⟩⟩,
   .regular ⟨.polynomial 14,[31, 47, 36, 43, 8, 42, 15],⟨areaIndex (3,5,7),true,(15969/125000)⟩⟩, .regular ⟨.polynomial 15,[61, 32, 40, 2, 58, 37, 26],⟨areaIndex (4,7,9),true,(113747/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[60, 2, 1],⟨areaIndex (0,3,5),true,(217083/500000)⟩⟩, .regular ⟨.polynomial 17,[59, 7, 37],⟨areaIndex (0,4,5),true,(316817/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 5, 2],⟨areaIndex (0,4,9),true,(430711/1000000)⟩⟩, .regular ⟨.polynomial 19,[7, 45, 36],⟨areaIndex (2,5,9),true,(377/1000)⟩⟩,
   .regular ⟨.polynomial 20,[12, 43, 40],⟨areaIndex (3,4,5),true,(145339/500000)⟩⟩, .regular ⟨.polynomial 21,[41, 12, 37],⟨areaIndex (4,5,9),true,(1161/4000)⟩⟩,
   .support 22 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [43, 22] ⟨areaIndex (3,5,7),true,(147829/1000000)⟩, .regular ⟨.polynomial 23,[5],⟨areaIndex (0,2,5),true,(316817/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(316817/1000000)⟩, ⟨areaIndex (3,5,7),true,(147829/1000000)⟩, ⟨areaIndex (4,5,9),true,(1161/4000)⟩,
   ⟨areaIndex (3,4,5),true,(145339/500000)⟩, ⟨areaIndex (2,5,9),true,(377/1000)⟩, ⟨areaIndex (0,4,9),true,(430711/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(316817/1000000)⟩, ⟨areaIndex (0,3,5),true,(217083/500000)⟩, ⟨areaIndex (4,7,9),true,(113747/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(15969/125000)⟩, ⟨areaIndex (0,5,7),true,(106707/500000)⟩, ⟨areaIndex (0,7,9),true,(125371/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,5),false,(354661/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[36, 2, 11, 69, 76, 61, 22],⟨areaIndex (1,7,9),true,(62979/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[37, 3, 12, 70, 73, 56, 6],⟨areaIndex (2,7,9),true,(123279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[37, 47, 17, 69, 75, 55, 15],⟨areaIndex (2,7,8),true,(14791/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[38, 48, 18, 70, 74, 7],⟨areaIndex (3,4,8),true,(6653/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[39, 49, 19, 71, 24, 53, 23],⟨areaIndex (3,8,9),true,(19719/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[40, 50, 20, 72, 11, 8],⟨areaIndex (4,8,9),true,(54629/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[39, 48, 18, 17, 77, 10, 55],⟨areaIndex (3,4,7),true,(38849/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[36, 49, 6, 67, 69, 55, 2],⟨areaIndex (3,7,8),true,(119429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[36, 1, 61, 64, 9, 16, 15],⟨areaIndex (0,5,7),true,(335347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[34, 54, 57, 5, 17, 16],⟨areaIndex (0,5,8),true,(36303/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[35, 55, 58, 6, 57, 19, 52],⟨areaIndex (7,8,9),true,(97011/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(97011/1000000)⟩, ⟨areaIndex (0,5,8),true,(36303/250000)⟩, ⟨areaIndex (0,5,7),true,(335347/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(119429/1000000)⟩, ⟨areaIndex (3,4,7),true,(38849/250000)⟩, ⟨areaIndex (4,8,9),true,(54629/500000)⟩,
   ⟨areaIndex (3,8,9),true,(19719/200000)⟩, ⟨areaIndex (3,4,8),true,(6653/62500)⟩, ⟨areaIndex (2,7,8),true,(14791/125000)⟩,
   ⟨areaIndex (2,7,9),true,(123279/1000000)⟩, ⟨areaIndex (1,7,9),true,(62979/500000)⟩, ⟨areaIndex (2,3,5),false,(354661/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 25,[80, 29, 4],⟨areaIndex (0,3,4),true,(439989/1000000)⟩⟩, .regular ⟨.polynomial 26,[81, 3, 14],⟨areaIndex (0,3,5),true,(36011/62500)⟩⟩,
   .regular ⟨.polynomial 0,[80, 3, 58],⟨areaIndex (0,4,5),true,(82803/250000)⟩⟩, .regular ⟨.polynomial 1,[5, 26, 56],⟨areaIndex (0,5,9),true,(276859/500000)⟩⟩,
   .regular ⟨.polynomial 27,[71, 68, 8],⟨areaIndex (2,3,4),true,(85349/250000)⟩⟩, .regular ⟨.polynomial 28,[69, 14, 25],⟨areaIndex (2,4,9),true,(165013/500000)⟩⟩,
   .regular ⟨.polynomial 29,[30, 15, 59],⟨areaIndex (2,5,9),true,(407279/1000000)⟩⟩, .regular ⟨.polynomial 30,[15, 16, 7],⟨areaIndex (2,8,9),true,(169309/500000)⟩⟩,
   .regular ⟨.polynomial 3,[15, 67, 64],⟨areaIndex (3,4,5),true,(9139/31250)⟩⟩, .regular ⟨.polynomial 31,[65, 14, 61],⟨areaIndex (4,5,9),true,(147629/500000)⟩⟩,
   .regular ⟨.polynomial 32,[96, 40, 8, 76, 21],⟨areaIndex (0,3,9),true,(116879/1000000)⟩⟩, .regular ⟨.polynomial 5,[79, 71, 77, 2, 50],⟨areaIndex (3,5,9),true,(60563/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(60563/500000)⟩, ⟨areaIndex (0,3,9),true,(116879/1000000)⟩, ⟨areaIndex (4,5,9),true,(147629/500000)⟩,
   ⟨areaIndex (3,4,5),true,(9139/31250)⟩, ⟨areaIndex (2,8,9),true,(169309/500000)⟩, ⟨areaIndex (2,5,9),true,(407279/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(165013/500000)⟩, ⟨areaIndex (2,3,4),true,(85349/250000)⟩, ⟨areaIndex (0,5,9),true,(276859/500000)⟩,
   ⟨areaIndex (0,4,5),true,(82803/250000)⟩, ⟨areaIndex (0,3,5),true,(36011/62500)⟩, ⟨areaIndex (0,3,4),true,(439989/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 7,[11, 68, 90, 3, 58],⟨areaIndex (3,4,8),true,(110997/1000000)⟩⟩, .regular ⟨.polynomial 8,[91, 3, 30, 69, 59],⟨areaIndex (4,8,9),true,(110017/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[12, 70, 11, 73, 50],⟨areaIndex (0,5,8),true,(35091/200000)⟩⟩, .regular ⟨.polynomial 33,[102, 8, 11, 89, 55],⟨areaIndex (0,2,9),true,(19557/200000)⟩⟩,
   .regular ⟨.polynomial 11,[81, 96, 73, 102, 80, 14, 64],⟨areaIndex (2,5,7),true,(106523/500000)⟩⟩, .regular ⟨.polynomial 12,[97, 11, 75, 102, 6, 81, 56],⟨areaIndex (0,7,9),true,(67737/500000)⟩⟩,
   .regular ⟨.polynomial 34,[104, 75, 16, 82, 30, 22, 29],⟨areaIndex (0,4,7),true,(241863/1000000)⟩⟩, .regular ⟨.polynomial 35,[79, 44, 13, 78, 85, 75, 58],⟨areaIndex (5,8,9),true,(1173/12500)⟩⟩,
   .regular ⟨.polynomial 36,[106, 74, 18, 28, 32, 23, 31],⟨areaIndex (0,7,8),true,(181763/1000000)⟩⟩, .regular ⟨.polynomial 37,[16, 74, 12, 30, 86, 79, 32],⟨areaIndex (4,7,9),true,(149479/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[108, 22, 102, 14, 106, 28, 65],⟨areaIndex (2,3,7),true,(96451/1000000)⟩⟩, .regular ⟨.polynomial 39,[103, 4, 27],⟨areaIndex (0,3,4),true,(490259/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(490259/1000000)⟩, ⟨areaIndex (2,3,7),true,(96451/1000000)⟩, ⟨areaIndex (4,7,9),true,(149479/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(181763/1000000)⟩, ⟨areaIndex (5,8,9),true,(1173/12500)⟩, ⟨areaIndex (0,4,7),true,(241863/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(67737/500000)⟩, ⟨areaIndex (2,5,7),true,(106523/500000)⟩, ⟨areaIndex (0,2,9),true,(19557/200000)⟩,
   ⟨areaIndex (0,5,8),true,(35091/200000)⟩, ⟨areaIndex (4,8,9),true,(110017/1000000)⟩, ⟨areaIndex (3,4,8),true,(110997/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[104, 3, 27],⟨areaIndex (0,3,8),true,(24637/62500)⟩⟩, .regular ⟨.polynomial 17,[103, 10, 81],⟨areaIndex (0,4,5),true,(72291/200000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 8, 4],⟨areaIndex (0,4,9),true,(16463/31250)⟩⟩, .regular ⟨.polynomial 19,[10, 36, 80],⟨areaIndex (2,5,9),true,(17173/40000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 87, 84],⟨areaIndex (3,4,5),true,(296997/1000000)⟩⟩, .regular ⟨.polynomial 21,[85, 15, 9],⟨areaIndex (4,5,9),true,(296857/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (0,2,5),true,(72291/200000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,5),false,(703003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[79, 45, 34, 112, 16, 98, 4],⟨areaIndex (2,7,9),true,(129669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[79, 89, 18, 111, 117, 97, 16],⟨areaIndex (2,7,8),true,(121669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[80, 90, 19, 112, 10, 5],⟨areaIndex (3,4,8),true,(23861/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[81, 91, 20, 113, 24, 95, 23],⟨areaIndex (3,8,9),true,(100881/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(100881/1000000)⟩, ⟨areaIndex (3,4,8),true,(23861/200000)⟩, ⟨areaIndex (2,7,8),true,(121669/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(129669/1000000)⟩, ⟨areaIndex (2,3,5),false,(703003/1000000)⟩, ⟨areaIndex (0,2,5),true,(72291/200000)⟩,
   ⟨areaIndex (4,5,9),true,(296857/1000000)⟩, ⟨areaIndex (3,4,5),true,(296997/1000000)⟩, ⟨areaIndex (2,5,9),true,(17173/40000)⟩,
   ⟨areaIndex (0,4,9),true,(16463/31250)⟩, ⟨areaIndex (0,4,5),true,(72291/200000)⟩, ⟨areaIndex (0,3,8),true,(24637/62500)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[82, 92, 21, 114, 9, 6],⟨areaIndex (4,8,9),true,(15603/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[81, 90, 19, 39, 13, 8, 97],⟨areaIndex (3,4,7),true,(167039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[82, 91, 20, 40, 13, 97, 2],⟨areaIndex (3,7,8),true,(64071/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[78, 1, 103, 16, 8, 37, 13],⟨areaIndex (0,5,7),true,(2471/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[76, 96, 99, 5, 38, 14],⟨areaIndex (0,5,8),true,(181303/1000000)⟩⟩, .regular ⟨.polynomial 25,[121, 22, 3],⟨areaIndex (0,3,4),true,(250951/500000)⟩⟩,
   .regular ⟨.polynomial 26,[122, 2, 55],⟨areaIndex (0,3,5),true,(636189/1000000)⟩⟩, .regular ⟨.polynomial 0,[121, 2, 99],⟨areaIndex (0,4,5),true,(367303/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 26, 97],⟨areaIndex (0,5,9),true,(311917/500000)⟩⟩, .regular ⟨.polynomial 27,[22, 109, 7],⟨areaIndex (2,3,4),true,(35649/100000)⟩⟩,
   .regular ⟨.polynomial 28,[110, 13, 24],⟨areaIndex (2,4,9),true,(93037/250000)⟩⟩, .regular ⟨.polynomial 29,[30, 14, 100],⟨areaIndex (2,5,9),true,(87143/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(87143/200000)⟩, ⟨areaIndex (2,4,9),true,(93037/250000)⟩, ⟨areaIndex (2,3,4),true,(35649/100000)⟩,
   ⟨areaIndex (0,5,9),true,(311917/500000)⟩, ⟨areaIndex (0,4,5),true,(367303/1000000)⟩, ⟨areaIndex (0,3,5),true,(636189/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(250951/500000)⟩, ⟨areaIndex (0,5,8),true,(181303/1000000)⟩, ⟨areaIndex (0,5,7),true,(2471/6250)⟩,
   ⟨areaIndex (3,7,8),true,(64071/500000)⟩, ⟨areaIndex (3,4,7),true,(167039/1000000)⟩, ⟨areaIndex (4,8,9),true,(15603/125000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 3,[13, 107, 104],⟨areaIndex (3,4,5),true,(61061/200000)⟩⟩, .regular ⟨.polynomial 31,[105, 12, 29],⟨areaIndex (4,5,9),true,(19479/62500)⟩⟩,
   .regular ⟨.polynomial 32,[136, 38, 7, 116, 18],⟨areaIndex (0,3,9),true,(126613/1000000)⟩⟩, .regular ⟨.polynomial 41,[8, 111, 0, 2, 99],⟨areaIndex (3,5,9),true,(129803/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[10, 108, 130, 3, 98],⟨areaIndex (3,4,8),true,(15291/125000)⟩⟩, .regular ⟨.polynomial 8,[131, 3, 26, 109, 99],⟨areaIndex (4,8,9),true,(31767/250000)⟩⟩,
   .regular ⟨.polynomial 9,[11, 110, 10, 113, 90],⟨areaIndex (0,5,8),true,(97019/500000)⟩⟩, .regular ⟨.polynomial 33,[142, 7, 10, 129, 95],⟨areaIndex (0,2,9),true,(13463/125000)⟩⟩,
   .regular ⟨.polynomial 11,[121, 136, 113, 142, 120, 13, 104],⟨areaIndex (2,5,7),true,(55113/250000)⟩⟩, .regular ⟨.polynomial 42,[137, 9, 115, 26, 6, 0, 25],⟨areaIndex (0,7,9),true,(145161/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[143, 116, 11, 138, 2, 20, 103],⟨areaIndex (2,3,7),true,(104133/1000000)⟩⟩, .regular ⟨.polynomial 34,[145, 116, 16, 123, 28, 21, 27],⟨areaIndex (0,4,7),true,(267829/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(267829/1000000)⟩, ⟨areaIndex (2,3,7),true,(104133/1000000)⟩, ⟨areaIndex (0,7,9),true,(145161/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(55113/250000)⟩, ⟨areaIndex (0,2,9),true,(13463/125000)⟩, ⟨areaIndex (0,5,8),true,(97019/500000)⟩,
   ⟨areaIndex (4,8,9),true,(31767/250000)⟩, ⟨areaIndex (3,4,8),true,(15291/125000)⟩, ⟨areaIndex (3,5,9),true,(129803/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(126613/1000000)⟩, ⟨areaIndex (4,5,9),true,(19479/62500)⟩, ⟨areaIndex (3,4,5),true,(61061/200000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 44,[120, 5, 33, 119, 9, 116, 108],⟨areaIndex (5,8,9),true,(52291/500000)⟩⟩, .regular ⟨.polynomial 36,[147, 115, 18, 27, 30, 22, 29],⟨areaIndex (0,7,8),true,(41717/200000)⟩⟩,
   .regular ⟨.polynomial 37,[16, 115, 13, 29, 127, 120, 30],⟨areaIndex (4,7,9),true,(3157/20000)⟩⟩, .regular ⟨.polynomial 39,[143, 3, 25],⟨areaIndex (0,3,4),true,(131967/250000)⟩⟩,
   .regular ⟨.polynomial 40,[144, 2, 25],⟨areaIndex (0,3,8),true,(429727/1000000)⟩⟩, .regular ⟨.polynomial 17,[143, 10, 121],⟨areaIndex (0,4,5),true,(190019/500000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 8, 3],⟨areaIndex (0,4,9),true,(14271/25000)⟩⟩, .regular ⟨.polynomial 19,[10, 34, 120],⟨areaIndex (2,5,9),true,(443121/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 127, 124],⟨areaIndex (3,4,5),true,(38541/125000)⟩⟩, .regular ⟨.polynomial 21,[125, 15, 8],⟨areaIndex (4,5,9),true,(6493/20000)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (0,2,5),true,(190019/500000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,5),false,(86459/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(86459/125000)⟩, ⟨areaIndex (0,2,5),true,(190019/500000)⟩, ⟨areaIndex (4,5,9),true,(6493/20000)⟩,
   ⟨areaIndex (3,4,5),true,(38541/125000)⟩, ⟨areaIndex (2,5,9),true,(443121/1000000)⟩, ⟨areaIndex (0,4,9),true,(14271/25000)⟩,
   ⟨areaIndex (0,4,5),true,(190019/500000)⟩, ⟨areaIndex (0,3,8),true,(429727/1000000)⟩, ⟨areaIndex (0,3,4),true,(131967/250000)⟩,
   ⟨areaIndex (4,7,9),true,(3157/20000)⟩, ⟨areaIndex (0,7,8),true,(41717/200000)⟩, ⟨areaIndex (5,8,9),true,(52291/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[119, 85, 32, 152, 16, 138, 4],⟨areaIndex (2,7,9),true,(132821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[119, 129, 18, 151, 157, 137, 16],⟨areaIndex (2,7,8),true,(122791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[120, 130, 19, 152, 10, 5],⟨areaIndex (3,4,8),true,(126721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[121, 131, 20, 153, 24, 135, 23],⟨areaIndex (3,8,9),true,(103671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[122, 132, 21, 154, 9, 6],⟨areaIndex (4,8,9),true,(135707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[121, 130, 19, 37, 13, 8, 137],⟨areaIndex (3,4,7),true,(219/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[122, 131, 20, 38, 13, 137, 2],⟨areaIndex (3,7,8),true,(66869/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[118, 1, 143, 20, 8, 36, 13],⟨areaIndex (0,5,7),true,(84097/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[116, 136, 139, 5, 37, 14],⟨areaIndex (0,5,8),true,(393/2000)⟩⟩, .regular ⟨.polynomial 25,[161, 21, 3],⟨areaIndex (0,3,4),true,(536029/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[162, 2, 95],⟨areaIndex (0,3,5),true,(330657/500000)⟩⟩, .regular ⟨.polynomial 0,[161, 2, 139],⟨areaIndex (0,4,5),true,(153/400)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(153/400)⟩, ⟨areaIndex (0,3,5),true,(330657/500000)⟩, ⟨areaIndex (0,3,4),true,(536029/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(393/2000)⟩, ⟨areaIndex (0,5,7),true,(84097/200000)⟩, ⟨areaIndex (3,7,8),true,(66869/500000)⟩,
   ⟨areaIndex (3,4,7),true,(219/1250)⟩, ⟨areaIndex (4,8,9),true,(135707/1000000)⟩, ⟨areaIndex (3,8,9),true,(103671/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(126721/1000000)⟩, ⟨areaIndex (2,7,8),true,(122791/1000000)⟩, ⟨areaIndex (2,7,9),true,(132821/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 1,[4, 26, 137],⟨areaIndex (0,5,9),true,(329323/500000)⟩⟩, .regular ⟨.polynomial 27,[26, 149, 7],⟨areaIndex (2,3,4),true,(372333/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[150, 13, 23],⟨areaIndex (2,4,9),true,(383671/1000000)⟩⟩, .regular ⟨.polynomial 29,[30, 14, 140],⟨areaIndex (2,5,9),true,(446273/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[13, 147, 144],⟨areaIndex (3,4,5),true,(312721/1000000)⟩⟩, .regular ⟨.polynomial 31,[145, 12, 28],⟨areaIndex (4,5,9),true,(333289/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[176, 38, 7, 156, 18],⟨areaIndex (0,3,9),true,(33789/250000)⟩⟩, .regular ⟨.polynomial 41,[8, 151, 0, 2, 139],⟨areaIndex (3,5,9),true,(68847/500000)⟩⟩,
   .regular ⟨.polynomial 7,[10, 148, 170, 3, 138],⟨areaIndex (3,4,8),true,(8039/62500)⟩⟩, .regular ⟨.polynomial 8,[171, 3, 26, 149, 139],⟨areaIndex (4,8,9),true,(17127/125000)⟩⟩,
   .regular ⟨.polynomial 9,[11, 150, 10, 153, 130],⟨areaIndex (0,5,8),true,(40367/200000)⟩⟩, .regular ⟨.polynomial 33,[182, 7, 10, 169, 135],⟨areaIndex (0,2,9),true,(449/4000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(449/4000)⟩, ⟨areaIndex (0,5,8),true,(40367/200000)⟩, ⟨areaIndex (4,8,9),true,(17127/125000)⟩,
   ⟨areaIndex (3,4,8),true,(8039/62500)⟩, ⟨areaIndex (3,5,9),true,(68847/500000)⟩, ⟨areaIndex (0,3,9),true,(33789/250000)⟩,
   ⟨areaIndex (4,5,9),true,(333289/1000000)⟩, ⟨areaIndex (3,4,5),true,(312721/1000000)⟩, ⟨areaIndex (2,5,9),true,(446273/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(383671/1000000)⟩, ⟨areaIndex (2,3,4),true,(372333/1000000)⟩, ⟨areaIndex (0,5,9),true,(329323/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 11,[161, 176, 153, 182, 160, 13, 144],⟨areaIndex (2,5,7),true,(3493/15625)⟩⟩, .regular ⟨.polynomial 42,[177, 9, 155, 26, 6, 0, 25],⟨areaIndex (0,7,9),true,(77393/500000)⟩⟩,
   .regular ⟨.polynomial 43,[183, 156, 11, 178, 2, 20, 143],⟨areaIndex (2,3,7),true,(53641/500000)⟩⟩, .regular ⟨.polynomial 34,[185, 156, 16, 163, 28, 21, 27],⟨areaIndex (0,4,7),true,(284567/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[160, 5, 33, 159, 9, 156, 148],⟨areaIndex (5,8,9),true,(112031/1000000)⟩⟩, .regular ⟨.polynomial 36,[187, 155, 18, 27, 30, 22, 29],⟨areaIndex (0,7,8),true,(56003/250000)⟩⟩,
   .regular ⟨.polynomial 37,[16, 155, 13, 29, 167, 160, 30],⟨areaIndex (4,7,9),true,(165381/1000000)⟩⟩, .regular ⟨.polynomial 39,[183, 3, 25],⟨areaIndex (0,3,4),true,(552767/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[184, 2, 25],⟨areaIndex (0,3,8),true,(1803/4000)⟩⟩, .regular ⟨.polynomial 17,[183, 10, 161],⟨areaIndex (0,4,5),true,(77567/200000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 8, 3],⟨areaIndex (0,4,9),true,(302367/500000)⟩⟩, .regular ⟨.polynomial 45,[27, 9, 160],⟨areaIndex (0,5,9),true,(668271/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(668271/1000000)⟩, ⟨areaIndex (0,4,9),true,(302367/500000)⟩, ⟨areaIndex (0,4,5),true,(77567/200000)⟩,
   ⟨areaIndex (0,3,8),true,(1803/4000)⟩, ⟨areaIndex (0,3,4),true,(552767/1000000)⟩, ⟨areaIndex (4,7,9),true,(165381/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(56003/250000)⟩, ⟨areaIndex (5,8,9),true,(112031/1000000)⟩, ⟨areaIndex (0,4,7),true,(284567/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(53641/500000)⟩, ⟨areaIndex (0,7,9),true,(77393/500000)⟩, ⟨areaIndex (2,5,7),true,(3493/15625)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 46,[9, 11, 121],⟨areaIndex (2,3,5),true,(478663/1000000)⟩⟩, .regular ⟨.polynomial 47,[173, 36, 6],⟨areaIndex (2,4,9),true,(195601/500000)⟩⟩,
   .regular ⟨.polynomial 20,[17, 169, 166],⟨areaIndex (3,4,5),true,(4916/15625)⟩⟩, .regular ⟨.polynomial 21,[167, 17, 10],⟨areaIndex (4,5,9),true,(342047/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[6],⟨areaIndex (0,2,5),true,(77567/200000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,5),false,(10709/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[162, 36, 14, 194, 18, 180, 4],⟨areaIndex (2,7,9),true,(5371/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[161, 171, 20, 193, 199, 179, 18],⟨areaIndex (2,7,8),true,(123261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[162, 172, 21, 194, 12, 5],⟨areaIndex (3,4,8),true,(131449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[163, 173, 22, 195, 26, 177, 25],⟨areaIndex (3,8,9),true,(106161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[164, 174, 23, 196, 11, 6],⟨areaIndex (4,8,9),true,(3587/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[163, 172, 21, 39, 15, 8, 179],⟨areaIndex (3,4,7),true,(45337/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(45337/250000)⟩, ⟨areaIndex (4,8,9),true,(3587/25000)⟩, ⟨areaIndex (3,8,9),true,(106161/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(131449/1000000)⟩, ⟨areaIndex (2,7,8),true,(123261/1000000)⟩, ⟨areaIndex (2,7,9),true,(5371/40000)⟩,
   ⟨areaIndex (2,3,5),false,(10709/15625)⟩, ⟨areaIndex (0,2,5),true,(77567/200000)⟩, ⟨areaIndex (4,5,9),true,(342047/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(4916/15625)⟩, ⟨areaIndex (2,4,9),true,(195601/500000)⟩, ⟨areaIndex (2,3,5),true,(478663/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[164, 173, 22, 40, 15, 179, 2],⟨areaIndex (3,7,8),true,(137487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[158, 18, 6, 185, 8, 15, 13],⟨areaIndex (0,5,7),true,(432117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[158, 178, 181, 5, 39, 16],⟨areaIndex (0,5,8),true,(101433/500000)⟩⟩, .regular ⟨.polynomial 25,[203, 23, 3],⟨areaIndex (0,3,4),true,(111783/200000)⟩⟩,
   .regular ⟨.polynomial 26,[204, 2, 137],⟨areaIndex (0,3,5),true,(336473/500000)⟩⟩, .regular ⟨.polynomial 0,[203, 2, 181],⟨areaIndex (0,4,5),true,(194433/500000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 28, 179],⟨areaIndex (0,5,9),true,(679903/1000000)⟩⟩, .regular ⟨.polynomial 27,[28, 191, 7],⟨areaIndex (2,3,4),true,(38163/100000)⟩⟩,
   .regular ⟨.polynomial 28,[192, 13, 25],⟨areaIndex (2,4,9),true,(24541/62500)⟩⟩, .regular ⟨.polynomial 29,[32, 14, 182],⟨areaIndex (2,5,9),true,(450827/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[13, 189, 186],⟨areaIndex (3,4,5),true,(317449/1000000)⟩⟩, .regular ⟨.polynomial 31,[187, 12, 30],⟨areaIndex (4,5,9),true,(348511/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(348511/1000000)⟩, ⟨areaIndex (3,4,5),true,(317449/1000000)⟩, ⟨areaIndex (2,5,9),true,(450827/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(24541/62500)⟩, ⟨areaIndex (2,3,4),true,(38163/100000)⟩, ⟨areaIndex (0,5,9),true,(679903/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(194433/500000)⟩, ⟨areaIndex (0,3,5),true,(336473/500000)⟩, ⟨areaIndex (0,3,4),true,(111783/200000)⟩,
   ⟨areaIndex (0,5,8),true,(101433/500000)⟩, ⟨areaIndex (0,5,7),true,(432117/1000000)⟩, ⟨areaIndex (3,7,8),true,(137487/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 48,[222, 5, 220, 36, 182],⟨areaIndex (0,1,9),true,(3173/31250)⟩⟩, .regular ⟨.polynomial 32,[219, 41, 8, 199, 19],⟨areaIndex (0,3,9),true,(140813/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[9, 194, 0, 3, 182],⟨areaIndex (3,5,9),true,(142361/1000000)⟩⟩, .regular ⟨.polynomial 7,[11, 191, 213, 4, 181],⟨areaIndex (3,4,8),true,(132809/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[214, 4, 29, 192, 182],⟨areaIndex (4,8,9),true,(7223/50000)⟩⟩, .regular ⟨.polynomial 9,[12, 193, 11, 196, 173],⟨areaIndex (0,5,8),true,(41063/200000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 8, 11, 212, 178],⟨areaIndex (0,2,9),true,(57601/500000)⟩⟩, .regular ⟨.polynomial 11,[204, 219, 196, 225, 203, 14, 187],⟨areaIndex (2,5,7),true,(56247/250000)⟩⟩,
   .regular ⟨.polynomial 42,[220, 10, 198, 27, 6, 0, 26],⟨areaIndex (0,7,9),true,(20003/125000)⟩⟩, .regular ⟨.polynomial 43,[226, 199, 12, 221, 2, 21, 186],⟨areaIndex (2,3,7),true,(21929/200000)⟩⟩,
   .regular ⟨.polynomial 34,[228, 199, 17, 206, 29, 22, 28],⟨areaIndex (0,4,7),true,(36779/125000)⟩⟩, .regular ⟨.polynomial 49,[229, 199, 34, 221, 30, 7, 190],⟨areaIndex (2,4,8),true,(27271/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(27271/200000)⟩, ⟨areaIndex (0,4,7),true,(36779/125000)⟩, ⟨areaIndex (2,3,7),true,(21929/200000)⟩,
   ⟨areaIndex (0,7,9),true,(20003/125000)⟩, ⟨areaIndex (2,5,7),true,(56247/250000)⟩, ⟨areaIndex (0,2,9),true,(57601/500000)⟩,
   ⟨areaIndex (0,5,8),true,(41063/200000)⟩, ⟨areaIndex (4,8,9),true,(7223/50000)⟩, ⟨areaIndex (3,4,8),true,(132809/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(142361/1000000)⟩, ⟨areaIndex (0,3,9),true,(140813/1000000)⟩, ⟨areaIndex (0,1,9),true,(3173/31250)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 50,[20, 197, 204, 22, 10, 201, 189],⟨areaIndex (3,5,7),true,(15071/100000)⟩⟩, .regular ⟨.polynomial 51,[231, 201, 17, 7, 230, 204, 193],⟨areaIndex (2,5,8),true,(92551/500000)⟩⟩,
   .regular ⟨.polynomial 44,[206, 8, 39, 205, 12, 202, 194],⟨areaIndex (5,8,9),true,(117341/1000000)⟩⟩, .regular ⟨.polynomial 36,[233, 201, 22, 31, 34, 26, 33],⟨areaIndex (0,7,8),true,(116129/500000)⟩⟩,
   .regular ⟨.polynomial 37,[20, 201, 17, 33, 213, 206, 34],⟨areaIndex (4,7,9),true,(21219/125000)⟩⟩, .regular ⟨.polynomial 39,[229, 6, 29],⟨areaIndex (0,3,4),true,(28429/50000)⟩⟩,
   .regular ⟨.polynomial 16,[230, 28, 5],⟨areaIndex (0,3,5),true,(675827/1000000)⟩⟩, .regular ⟨.polynomial 40,[231, 3, 30],⟨areaIndex (0,3,8),true,(92549/200000)⟩⟩,
   .regular ⟨.polynomial 17,[230, 14, 208],⟨areaIndex (0,4,5),true,(78263/200000)⟩⟩, .regular ⟨.polynomial 18,[10, 12, 4],⟨areaIndex (0,4,9),true,(78001/125000)⟩⟩,
   .regular ⟨.polynomial 45,[32, 13, 207],⟨areaIndex (0,5,9),true,(685141/1000000)⟩⟩, .regular ⟨.polynomial 46,[13, 15, 10],⟨areaIndex (2,3,5),true,(485343/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(485343/1000000)⟩, ⟨areaIndex (0,5,9),true,(685141/1000000)⟩, ⟨areaIndex (0,4,9),true,(78001/125000)⟩,
   ⟨areaIndex (0,4,5),true,(78263/200000)⟩, ⟨areaIndex (0,3,8),true,(92549/200000)⟩, ⟨areaIndex (0,3,5),true,(675827/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(28429/50000)⟩, ⟨areaIndex (4,7,9),true,(21219/125000)⟩, ⟨areaIndex (0,7,8),true,(116129/500000)⟩,
   ⟨areaIndex (5,8,9),true,(117341/1000000)⟩, ⟨areaIndex (2,5,8),true,(92551/500000)⟩, ⟨areaIndex (3,5,7),true,(15071/100000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 52,[12, 10, 212],⟨areaIndex (2,4,5),true,(414457/1000000)⟩⟩, .regular ⟨.polynomial 47,[221, 42, 8],⟨areaIndex (2,4,9),true,(397027/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[22, 217, 214],⟨areaIndex (3,4,5),true,(318809/1000000)⟩⟩, .regular ⟨.polynomial 21,[215, 22, 12],⟨areaIndex (4,5,9),true,(354801/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[7],⟨areaIndex (0,2,5),true,(78263/200000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,5),false,(681191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[210, 42, 19, 242, 23, 228, 4],⟨areaIndex (2,7,9),true,(135861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,2, false⟩,[210, 18, 41, 243, 249, 2],⟨areaIndex (0,2,7),true,(81891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[210, 220, 26, 242, 0, 228, 24],⟨areaIndex (2,7,8),true,(7733/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[211, 221, 27, 243, 15, 6],⟨areaIndex (3,4,8),true,(1681/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[212, 222, 28, 244, 32, 226, 31],⟨areaIndex (3,8,9),true,(53863/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[213, 223, 29, 245, 13, 7],⟨areaIndex (4,8,9),true,(74167/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(74167/500000)⟩, ⟨areaIndex (3,8,9),true,(53863/500000)⟩, ⟨areaIndex (3,4,8),true,(1681/12500)⟩,
   ⟨areaIndex (2,7,8),true,(7733/62500)⟩, ⟨areaIndex (0,2,7),true,(81891/500000)⟩, ⟨areaIndex (2,7,9),true,(135861/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(681191/1000000)⟩, ⟨areaIndex (0,2,5),true,(78263/200000)⟩, ⟨areaIndex (4,5,9),true,(354801/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(318809/1000000)⟩, ⟨areaIndex (2,4,9),true,(397027/1000000)⟩, ⟨areaIndex (2,4,5),true,(414457/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[212, 221, 27, 46, 18, 9, 228],⟨areaIndex (3,4,7),true,(46283/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[213, 222, 28, 47, 17, 228, 2],⟨areaIndex (3,7,8),true,(139717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[207, 21, 7, 234, 9, 17, 15],⟨areaIndex (0,5,7),true,(437711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[207, 227, 230, 5, 20, 18],⟨areaIndex (0,5,8),true,(41269/200000)⟩⟩,
   .regular ⟨.polynomial 25,[252, 29, 3],⟨areaIndex (0,3,4),true,(143091/250000)⟩⟩, .regular ⟨.polynomial 26,[253, 2, 28],⟨areaIndex (0,3,5),true,(681421/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[252, 2, 230],⟨areaIndex (0,4,5),true,(78469/200000)⟩⟩, .regular ⟨.polynomial 1,[4, 34, 228],⟨areaIndex (0,5,9),true,(138147/200000)⟩⟩,
   .regular ⟨.polynomial 27,[34, 240, 7],⟨areaIndex (2,3,4),true,(387777/1000000)⟩⟩, .regular ⟨.polynomial 28,[241, 14, 28],⟨areaIndex (2,4,9),true,(398613/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[38, 15, 231],⟨areaIndex (2,5,9),true,(453849/1000000)⟩⟩, .regular ⟨.polynomial 3,[13, 238, 235],⟨areaIndex (3,4,5),true,(2003/6250)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(2003/6250)⟩, ⟨areaIndex (2,5,9),true,(453849/1000000)⟩, ⟨areaIndex (2,4,9),true,(398613/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(387777/1000000)⟩, ⟨areaIndex (0,5,9),true,(138147/200000)⟩, ⟨areaIndex (0,4,5),true,(78469/200000)⟩,
   ⟨areaIndex (0,3,5),true,(681421/1000000)⟩, ⟨areaIndex (0,3,4),true,(143091/250000)⟩, ⟨areaIndex (0,5,8),true,(41269/200000)⟩,
   ⟨areaIndex (0,5,7),true,(437711/1000000)⟩, ⟨areaIndex (3,7,8),true,(139717/1000000)⟩, ⟨areaIndex (3,4,7),true,(46283/250000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 31,[236, 12, 33],⟨areaIndex (4,5,9),true,(14347/40000)⟩⟩, .regular ⟨.polynomial 48,[271, 5, 269, 42, 231],⟨areaIndex (0,1,9),true,(103303/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[268, 47, 8, 248, 20],⟨areaIndex (0,3,9),true,(144523/1000000)⟩⟩, .regular ⟨.polynomial 41,[9, 243, 0, 3, 231],⟨areaIndex (3,5,9),true,(145551/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[11, 240, 262, 4, 230],⟨areaIndex (3,4,8),true,(67653/500000)⟩⟩, .regular ⟨.polynomial 8,[263, 4, 31, 241, 231],⟨areaIndex (4,8,9),true,(148921/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[12, 242, 11, 245, 222],⟨areaIndex (0,5,8),true,(103813/500000)⟩⟩, .regular ⟨.polynomial 33,[5, 8, 11, 261, 227],⟨areaIndex (0,2,9),true,(117439/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[31, 268, 245, 274, 252, 14, 236],⟨areaIndex (2,5,7),true,(45291/200000)⟩⟩, .regular ⟨.polynomial 42,[269, 10, 247, 28, 6, 0, 27],⟨areaIndex (0,7,9),true,(163431/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[275, 248, 12, 270, 2, 21, 235],⟨areaIndex (2,3,7),true,(22251/200000)⟩⟩, .regular ⟨.polynomial 34,[277, 248, 17, 255, 30, 22, 29],⟨areaIndex (0,4,7),true,(300297/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(300297/1000000)⟩, ⟨areaIndex (2,3,7),true,(22251/200000)⟩, ⟨areaIndex (0,7,9),true,(163431/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(45291/200000)⟩, ⟨areaIndex (0,2,9),true,(117439/1000000)⟩, ⟨areaIndex (0,5,8),true,(103813/500000)⟩,
   ⟨areaIndex (4,8,9),true,(148921/1000000)⟩, ⟨areaIndex (3,4,8),true,(67653/500000)⟩, ⟨areaIndex (3,5,9),true,(145551/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(144523/1000000)⟩, ⟨areaIndex (0,1,9),true,(103303/1000000)⟩, ⟨areaIndex (4,5,9),true,(14347/40000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 49,[278, 248, 36, 270, 31, 7, 239],⟨areaIndex (2,4,8),true,(69359/500000)⟩⟩, .regular ⟨.polynomial 50,[20, 246, 253, 22, 10, 250, 238],⟨areaIndex (3,5,7),true,(153927/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[280, 250, 17, 7, 279, 253, 242],⟨areaIndex (2,5,8),true,(93983/500000)⟩⟩, .regular ⟨.polynomial 44,[255, 8, 41, 254, 12, 251, 243],⟨areaIndex (5,8,9),true,(120463/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[282, 250, 22, 31, 35, 26, 34],⟨areaIndex (0,7,8),true,(237669/1000000)⟩⟩, .regular ⟨.polynomial 37,[20, 250, 17, 34, 40, 255, 35],⟨areaIndex (4,7,9),true,(43361/250000)⟩⟩,
   .regular ⟨.polynomial 39,[278, 6, 29],⟨areaIndex (0,3,4),true,(578429/1000000)⟩⟩, .regular ⟨.polynomial 16,[279, 28, 5],⟨areaIndex (0,3,5),true,(342319/500000)⟩⟩,
   .regular ⟨.polynomial 40,[280, 3, 30],⟨areaIndex (0,3,8),true,(235193/500000)⟩⟩, .regular ⟨.polynomial 17,[279, 14, 257],⟨areaIndex (0,4,5),true,(196813/500000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 12, 4],⟨areaIndex (0,4,9),true,(159293/250000)⟩⟩, .regular ⟨.polynomial 45,[32, 13, 256],⟨areaIndex (0,5,9),true,(347071/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(347071/500000)⟩, ⟨areaIndex (0,4,9),true,(159293/250000)⟩, ⟨areaIndex (0,4,5),true,(196813/500000)⟩,
   ⟨areaIndex (0,3,8),true,(235193/500000)⟩, ⟨areaIndex (0,3,5),true,(342319/500000)⟩, ⟨areaIndex (0,3,4),true,(578429/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(43361/250000)⟩, ⟨areaIndex (0,7,8),true,(237669/1000000)⟩, ⟨areaIndex (5,8,9),true,(120463/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(93983/500000)⟩, ⟨areaIndex (3,5,7),true,(153927/1000000)⟩, ⟨areaIndex (2,4,8),true,(69359/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 46,[13, 15, 10],⟨areaIndex (2,3,5),true,(491637/1000000)⟩⟩, .regular ⟨.polynomial 52,[12, 10, 261],⟨areaIndex (2,4,5),true,(104921/250000)⟩⟩,
   .regular ⟨.polynomial 47,[270, 43, 8],⟨areaIndex (2,4,9),true,(80461/200000)⟩⟩, .regular ⟨.polynomial 20,[22, 266, 263],⟨areaIndex (3,4,5),true,(160653/500000)⟩⟩,
   .regular ⟨.polynomial 21,[264, 22, 12],⟨areaIndex (4,5,9),true,(22649/62500)⟩⟩, .regular ⟨.polynomial 23,[7],⟨areaIndex (0,2,5),true,(196813/500000)⟩⟩,
   .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,5),false,(339347/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[259, 42, 19, 291, 300, 253],⟨areaIndex (1,4,7),false,(447943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[260, 43, 20, 292, 24, 278, 5],⟨areaIndex (2,7,9),true,(137173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,2, false⟩,[260, 19, 42, 293, 299, 3],⟨areaIndex (0,2,7),true,(165609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[260, 270, 27, 292, 0, 278, 25],⟨areaIndex (2,7,8),true,(31057/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[261, 271, 28, 293, 16, 7],⟨areaIndex (3,4,8),true,(136351/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(136351/1000000)⟩, ⟨areaIndex (2,7,8),true,(31057/250000)⟩, ⟨areaIndex (0,2,7),true,(165609/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(137173/1000000)⟩, ⟨areaIndex (1,4,7),false,(447943/1000000)⟩, ⟨areaIndex (2,3,5),false,(339347/500000)⟩,
   ⟨areaIndex (0,2,5),true,(196813/500000)⟩, ⟨areaIndex (4,5,9),true,(22649/62500)⟩, ⟨areaIndex (3,4,5),true,(160653/500000)⟩,
   ⟨areaIndex (2,4,9),true,(80461/200000)⟩, ⟨areaIndex (2,4,5),true,(104921/250000)⟩, ⟨areaIndex (2,3,5),true,(491637/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[262, 272, 29, 294, 33, 276, 32],⟨areaIndex (3,8,9),true,(108771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[263, 273, 30, 295, 14, 8],⟨areaIndex (4,8,9),true,(75739/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[262, 271, 28, 47, 19, 10, 278],⟨areaIndex (3,4,7),true,(46883/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[263, 272, 29, 48, 18, 278, 2],⟨areaIndex (3,7,8),true,(2823/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[257, 22, 7, 284, 10, 18, 16],⟨areaIndex (0,5,7),true,(441079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[257, 277, 280, 5, 21, 19],⟨areaIndex (0,5,8),true,(13031/62500)⟩⟩,
   .regular ⟨.polynomial 25,[302, 30, 3],⟨areaIndex (0,3,4),true,(580829/1000000)⟩⟩, .regular ⟨.polynomial 26,[303, 2, 29],⟨areaIndex (0,3,5),true,(344003/500000)⟩⟩,
   .regular ⟨.polynomial 0,[302, 2, 280],⟨areaIndex (0,4,5),true,(6164/15625)⟩⟩, .regular ⟨.polynomial 1,[4, 35, 278],⟨areaIndex (0,5,9),true,(69751/100000)⟩⟩,
   .regular ⟨.polynomial 27,[35, 290, 7],⟨areaIndex (2,3,4),true,(391787/1000000)⟩⟩, .regular ⟨.polynomial 28,[291, 14, 29],⟨areaIndex (2,4,9),true,(403617/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(403617/1000000)⟩, ⟨areaIndex (2,3,4),true,(391787/1000000)⟩, ⟨areaIndex (0,5,9),true,(69751/100000)⟩,
   ⟨areaIndex (0,4,5),true,(6164/15625)⟩, ⟨areaIndex (0,3,5),true,(344003/500000)⟩, ⟨areaIndex (0,3,4),true,(580829/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(13031/62500)⟩, ⟨areaIndex (0,5,7),true,(441079/1000000)⟩, ⟨areaIndex (3,7,8),true,(2823/20000)⟩,
   ⟨areaIndex (3,4,7),true,(46883/250000)⟩, ⟨areaIndex (4,8,9),true,(75739/500000)⟩, ⟨areaIndex (3,8,9),true,(108771/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 29,[39, 15, 281],⟨areaIndex (2,5,9),true,(114157/250000)⟩⟩, .regular ⟨.polynomial 3,[13, 288, 285],⟨areaIndex (3,4,5),true,(322351/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[286, 12, 34],⟨areaIndex (4,5,9),true,(364941/1000000)⟩⟩, .regular ⟨.polynomial 48,[321, 5, 319, 43, 281],⟨areaIndex (0,1,9),true,(52229/500000)⟩⟩,
   .regular ⟨.polynomial 32,[318, 48, 8, 298, 21],⟨areaIndex (0,3,9),true,(36779/250000)⟩⟩, .regular ⟨.polynomial 41,[9, 293, 0, 3, 281],⟨areaIndex (3,5,9),true,(147831/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[11, 290, 312, 4, 280],⟨areaIndex (3,4,8),true,(136873/1000000)⟩⟩, .regular ⟨.polynomial 8,[313, 4, 32, 291, 281],⟨areaIndex (4,8,9),true,(75933/500000)⟩⟩,
   .regular ⟨.polynomial 9,[12, 292, 11, 295, 272],⟨areaIndex (0,5,8),true,(52329/250000)⟩⟩, .regular ⟨.polynomial 33,[5, 8, 11, 311, 277],⟨areaIndex (0,2,9),true,(23793/200000)⟩⟩,
   .regular ⟨.polynomial 11,[32, 318, 295, 324, 302, 14, 286],⟨areaIndex (2,5,7),true,(227913/1000000)⟩⟩, .regular ⟨.polynomial 42,[319, 10, 297, 29, 6, 0, 28],⟨areaIndex (0,7,9),true,(165911/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(165911/1000000)⟩, ⟨areaIndex (2,5,7),true,(227913/1000000)⟩, ⟨areaIndex (0,2,9),true,(23793/200000)⟩,
   ⟨areaIndex (0,5,8),true,(52329/250000)⟩, ⟨areaIndex (4,8,9),true,(75933/500000)⟩, ⟨areaIndex (3,4,8),true,(136873/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(147831/1000000)⟩, ⟨areaIndex (0,3,9),true,(36779/250000)⟩, ⟨areaIndex (0,1,9),true,(52229/500000)⟩,
   ⟨areaIndex (4,5,9),true,(364941/1000000)⟩, ⟨areaIndex (3,4,5),true,(322351/1000000)⟩, ⟨areaIndex (2,5,9),true,(114157/250000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 43,[325, 298, 12, 320, 2, 21, 285],⟨areaIndex (2,3,7),true,(2811/25000)⟩⟩, .regular ⟨.polynomial 53,[331, 43, 315, 49, 9, 305, 29],⟨areaIndex (0,2,9),true,(120043/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[328, 299, 18, 306, 32, 23, 31],⟨areaIndex (0,4,7),true,(152163/500000)⟩⟩, .regular ⟨.polynomial 49,[329, 299, 38, 321, 33, 8, 290],⟨areaIndex (2,4,8),true,(70227/500000)⟩⟩,
   .regular ⟨.polynomial 50,[21, 297, 304, 23, 11, 301, 289],⟨areaIndex (3,5,7),true,(78009/500000)⟩⟩, .regular ⟨.polynomial 51,[331, 301, 18, 8, 330, 304, 293],⟨areaIndex (2,5,8),true,(3799/20000)⟩⟩,
   .regular ⟨.polynomial 44,[306, 9, 43, 305, 13, 302, 294],⟨areaIndex (5,8,9),true,(15327/125000)⟩⟩, .regular ⟨.polynomial 36,[333, 301, 23, 32, 37, 27, 36],⟨areaIndex (0,7,8),true,(120779/500000)⟩⟩,
   .regular ⟨.polynomial 37,[21, 301, 18, 35, 42, 306, 37],⟨areaIndex (4,7,9),true,(35269/200000)⟩⟩, .regular ⟨.polynomial 39,[329, 6, 30],⟨areaIndex (0,3,4),true,(292429/500000)⟩⟩,
   .regular ⟨.polynomial 16,[330, 29, 5],⟨areaIndex (0,3,5),true,(690097/1000000)⟩⟩, .regular ⟨.polynomial 40,[331, 3, 31],⟨areaIndex (0,3,8),true,(118927/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(118927/250000)⟩, ⟨areaIndex (0,3,5),true,(690097/1000000)⟩, ⟨areaIndex (0,3,4),true,(292429/500000)⟩,
   ⟨areaIndex (4,7,9),true,(35269/200000)⟩, ⟨areaIndex (0,7,8),true,(120779/500000)⟩, ⟨areaIndex (5,8,9),true,(15327/125000)⟩,
   ⟨areaIndex (2,5,8),true,(3799/20000)⟩, ⟨areaIndex (3,5,7),true,(78009/500000)⟩, ⟨areaIndex (2,4,8),true,(70227/500000)⟩,
   ⟨areaIndex (0,4,7),true,(152163/500000)⟩, ⟨areaIndex (0,2,9),true,(120043/1000000)⟩, ⟨areaIndex (2,3,7),true,(2811/25000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 17,[330, 15, 308],⟨areaIndex (0,4,5),true,(98829/250000)⟩⟩, .regular ⟨.polynomial 18,[10, 13, 4],⟨areaIndex (0,4,9),true,(323291/500000)⟩⟩,
   .regular ⟨.polynomial 45,[33, 14, 307],⟨areaIndex (0,5,9),true,(69999/100000)⟩⟩, .regular ⟨.polynomial 46,[14, 16, 10],⟨areaIndex (2,3,5),true,(496371/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[12, 10, 312],⟨areaIndex (2,4,5),true,(105851/250000)⟩⟩, .regular ⟨.polynomial 47,[321, 44, 8],⟨areaIndex (2,4,9),true,(203259/500000)⟩⟩,
   .regular ⟨.polynomial 20,[23, 317, 314],⟨areaIndex (3,4,5),true,(322873/1000000)⟩⟩, .regular ⟨.polynomial 21,[315, 23, 12],⟨areaIndex (4,5,9),true,(183741/500000)⟩⟩,
   .regular ⟨.polynomial 23,[7],⟨areaIndex (0,2,5),true,(98829/250000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,5),false,(677127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[310, 43, 19, 342, 351, 304],⟨areaIndex (1,4,7),false,(222519/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[311, 44, 20, 343, 21, 329, 5],⟨areaIndex (2,7,9),true,(138419/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(138419/1000000)⟩, ⟨areaIndex (1,4,7),false,(222519/500000)⟩, ⟨areaIndex (2,3,5),false,(677127/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(98829/250000)⟩, ⟨areaIndex (4,5,9),true,(183741/500000)⟩, ⟨areaIndex (3,4,5),true,(322873/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(203259/500000)⟩, ⟨areaIndex (2,4,5),true,(105851/250000)⟩, ⟨areaIndex (2,3,5),true,(496371/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(69999/100000)⟩, ⟨areaIndex (0,4,9),true,(323291/500000)⟩, ⟨areaIndex (0,4,5),true,(98829/250000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,0,2, false⟩,[311, 19, 43, 344, 350, 3],⟨areaIndex (0,2,7),true,(166741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[311, 321, 28, 343, 0, 329, 26],⟨areaIndex (2,7,8),true,(6231/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[312, 322, 29, 344, 16, 7],⟨areaIndex (3,4,8),true,(68781/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[313, 323, 30, 345, 34, 327, 33],⟨areaIndex (3,8,9),true,(10951/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[314, 324, 31, 346, 14, 8],⟨areaIndex (4,8,9),true,(153677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[313, 322, 29, 48, 19, 10, 329],⟨areaIndex (3,4,7),true,(37833/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[314, 323, 30, 49, 18, 329, 2],⟨areaIndex (3,7,8),true,(17769/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[308, 22, 7, 335, 10, 18, 16],⟨areaIndex (0,5,7),true,(17737/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[308, 328, 331, 5, 21, 19],⟨areaIndex (0,5,8),true,(104939/500000)⟩⟩, .regular ⟨.polynomial 25,[353, 30, 3],⟨areaIndex (0,3,4),true,(586491/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[354, 2, 29],⟨areaIndex (0,3,5),true,(692443/1000000)⟩⟩, .regular ⟨.polynomial 0,[353, 2, 331],⟨areaIndex (0,4,5),true,(197939/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(197939/500000)⟩, ⟨areaIndex (0,3,5),true,(692443/1000000)⟩, ⟨areaIndex (0,3,4),true,(586491/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(104939/500000)⟩, ⟨areaIndex (0,5,7),true,(17737/40000)⟩, ⟨areaIndex (3,7,8),true,(17769/125000)⟩,
   ⟨areaIndex (3,4,7),true,(37833/200000)⟩, ⟨areaIndex (4,8,9),true,(153677/1000000)⟩, ⟨areaIndex (3,8,9),true,(10951/100000)⟩,
   ⟨areaIndex (3,4,8),true,(68781/500000)⟩, ⟨areaIndex (2,7,8),true,(6231/50000)⟩, ⟨areaIndex (0,2,7),true,(166741/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 1,[4, 36, 329],⟨areaIndex (0,5,9),true,(10974/15625)⟩⟩, .regular ⟨.polynomial 27,[36, 341, 7],⟨areaIndex (2,3,4),true,(78921/200000)⟩⟩,
   .regular ⟨.polynomial 28,[342, 14, 29],⟨areaIndex (2,4,9),true,(101941/250000)⟩⟩, .regular ⟨.polynomial 29,[40, 15, 332],⟨areaIndex (2,5,9),true,(114833/250000)⟩⟩,
   .regular ⟨.polynomial 3,[13, 339, 336],⟨areaIndex (3,4,5),true,(161781/500000)⟩⟩, .regular ⟨.polynomial 31,[337, 12, 34],⟨areaIndex (4,5,9),true,(369293/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[372, 5, 370, 40, 332],⟨areaIndex (0,1,9),true,(10541/100000)⟩⟩, .regular ⟨.polynomial 32,[369, 49, 8, 349, 21],⟨areaIndex (0,3,9),true,(29779/200000)⟩⟩,
   .regular ⟨.polynomial 41,[9, 344, 0, 3, 332],⟨areaIndex (3,5,9),true,(149379/1000000)⟩⟩, .regular ⟨.polynomial 7,[11, 341, 363, 4, 331],⟨areaIndex (3,4,8),true,(68957/500000)⟩⟩,
   .regular ⟨.polynomial 8,[364, 4, 32, 342, 332],⟨areaIndex (4,8,9),true,(153951/1000000)⟩⟩, .regular ⟨.polynomial 9,[12, 343, 11, 346, 323],⟨areaIndex (0,5,8),true,(210441/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(210441/1000000)⟩, ⟨areaIndex (4,8,9),true,(153951/1000000)⟩, ⟨areaIndex (3,4,8),true,(68957/500000)⟩,
   ⟨areaIndex (3,5,9),true,(149379/1000000)⟩, ⟨areaIndex (0,3,9),true,(29779/200000)⟩, ⟨areaIndex (0,1,9),true,(10541/100000)⟩,
   ⟨areaIndex (4,5,9),true,(369293/1000000)⟩, ⟨areaIndex (3,4,5),true,(161781/500000)⟩, ⟨areaIndex (2,5,9),true,(114833/250000)⟩,
   ⟨areaIndex (2,4,9),true,(101941/250000)⟩, ⟨areaIndex (2,3,4),true,(78921/200000)⟩, ⟨areaIndex (0,5,9),true,(10974/15625)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 54,[5, 9, 34, 362, 329],⟨areaIndex (0,2,9),true,(120677/1000000)⟩⟩, .regular ⟨.polynomial 11,[32, 369, 346, 375, 353, 14, 337],⟨areaIndex (2,5,7),true,(228919/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[370, 10, 348, 29, 6, 0, 28],⟨areaIndex (0,7,9),true,(167719/1000000)⟩⟩, .regular ⟨.polynomial 43,[376, 349, 12, 371, 2, 21, 336],⟨areaIndex (2,3,7),true,(28369/250000)⟩⟩,
   .regular ⟨.polynomial 53,[382, 43, 366, 49, 9, 356, 29],⟨areaIndex (0,2,9),true,(122473/1000000)⟩⟩, .regular ⟨.polynomial 34,[379, 350, 18, 357, 32, 23, 31],⟨areaIndex (0,4,7),true,(307061/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[380, 350, 38, 372, 33, 8, 341],⟨areaIndex (2,4,8),true,(2214/15625)⟩⟩, .regular ⟨.polynomial 50,[21, 348, 355, 23, 11, 352, 340],⟨areaIndex (3,5,7),true,(157441/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[382, 352, 18, 8, 381, 355, 344],⟨areaIndex (2,5,8),true,(191321/1000000)⟩⟩, .regular ⟨.polynomial 44,[357, 9, 43, 356, 13, 353, 345],⟨areaIndex (5,8,9),true,(15517/125000)⟩⟩,
   .regular ⟨.polynomial 36,[384, 352, 23, 32, 37, 27, 36],⟨areaIndex (0,7,8),true,(244269/1000000)⟩⟩, .regular ⟨.polynomial 37,[21, 352, 18, 35, 42, 357, 37],⟨areaIndex (4,7,9),true,(44623/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(44623/250000)⟩, ⟨areaIndex (0,7,8),true,(244269/1000000)⟩, ⟨areaIndex (5,8,9),true,(15517/125000)⟩,
   ⟨areaIndex (2,5,8),true,(191321/1000000)⟩, ⟨areaIndex (3,5,7),true,(157441/1000000)⟩, ⟨areaIndex (2,4,8),true,(2214/15625)⟩,
   ⟨areaIndex (0,4,7),true,(307061/1000000)⟩, ⟨areaIndex (0,2,9),true,(122473/1000000)⟩, ⟨areaIndex (2,3,7),true,(28369/250000)⟩,
   ⟨areaIndex (0,7,9),true,(167719/1000000)⟩, ⟨areaIndex (2,5,7),true,(228919/1000000)⟩, ⟨areaIndex (0,2,9),true,(120677/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 39,[380, 6, 30],⟨areaIndex (0,3,4),true,(294613/500000)⟩⟩, .regular ⟨.polynomial 16,[381, 29, 5],⟨areaIndex (0,3,5),true,(346933/500000)⟩⟩,
   .regular ⟨.polynomial 40,[382, 3, 31],⟨areaIndex (0,3,8),true,(479421/1000000)⟩⟩, .regular ⟨.polynomial 17,[381, 15, 359],⟨areaIndex (0,4,5),true,(396441/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 13, 4],⟨areaIndex (0,4,9),true,(81659/125000)⟩⟩, .regular ⟨.polynomial 45,[33, 14, 358],⟨areaIndex (0,5,9),true,(44009/62500)⟩⟩,
   .regular ⟨.polynomial 46,[14, 16, 10],⟨areaIndex (2,3,5),true,(124959/250000)⟩⟩, .regular ⟨.polynomial 52,[12, 10, 363],⟨areaIndex (2,4,5),true,(426017/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[372, 44, 8],⟨areaIndex (2,4,9),true,(409911/1000000)⟩⟩, .regular ⟨.polynomial 20,[23, 368, 365],⟨areaIndex (3,4,5),true,(161957/500000)⟩⟩,
   .regular ⟨.polynomial 21,[366, 23, 12],⟨areaIndex (4,5,9),true,(371087/1000000)⟩⟩, .regular ⟨.polynomial 23,[7],⟨areaIndex (0,2,5),true,(396441/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(396441/1000000)⟩, ⟨areaIndex (4,5,9),true,(371087/1000000)⟩, ⟨areaIndex (3,4,5),true,(161957/500000)⟩,
   ⟨areaIndex (2,4,9),true,(409911/1000000)⟩, ⟨areaIndex (2,4,5),true,(426017/1000000)⟩, ⟨areaIndex (2,3,5),true,(124959/250000)⟩,
   ⟨areaIndex (0,5,9),true,(44009/62500)⟩, ⟨areaIndex (0,4,9),true,(81659/125000)⟩, ⟨areaIndex (0,4,5),true,(396441/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(479421/1000000)⟩, ⟨areaIndex (0,3,5),true,(346933/500000)⟩, ⟨areaIndex (0,3,4),true,(294613/500000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,5),false,(338043/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[361, 43, 19, 393, 402, 355],⟨areaIndex (1,4,7),false,(443061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[362, 44, 20, 394, 21, 380, 5],⟨areaIndex (2,7,9),true,(69753/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,2, false⟩,[362, 19, 43, 395, 401, 3],⟨areaIndex (0,2,7),true,(167523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[362, 372, 28, 394, 0, 380, 26],⟨areaIndex (2,7,8),true,(124891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[363, 373, 29, 395, 16, 7],⟨areaIndex (3,4,8),true,(69191/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[364, 374, 30, 396, 34, 378, 33],⟨areaIndex (3,8,9),true,(55007/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[365, 375, 31, 397, 14, 8],⟨areaIndex (4,8,9),true,(155237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[364, 373, 29, 48, 19, 10, 380],⟨areaIndex (3,4,7),true,(190307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[365, 374, 30, 49, 18, 380, 2],⟨areaIndex (3,7,8),true,(142849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[359, 22, 7, 386, 10, 18, 16],⟨areaIndex (0,5,7),true,(445029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[359, 379, 382, 5, 21, 19],⟨areaIndex (0,5,8),true,(8433/40000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(8433/40000)⟩, ⟨areaIndex (0,5,7),true,(445029/1000000)⟩, ⟨areaIndex (3,7,8),true,(142849/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(190307/1000000)⟩, ⟨areaIndex (4,8,9),true,(155237/1000000)⟩, ⟨areaIndex (3,8,9),true,(55007/500000)⟩,
   ⟨areaIndex (3,4,8),true,(69191/500000)⟩, ⟨areaIndex (2,7,8),true,(124891/1000000)⟩, ⟨areaIndex (0,2,7),true,(167523/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(69753/500000)⟩, ⟨areaIndex (1,4,7),false,(443061/1000000)⟩, ⟨areaIndex (2,3,5),false,(338043/500000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 25,[404, 30, 3],⟨areaIndex (0,3,4),true,(18449/31250)⟩⟩, .regular ⟨.polynomial 26,[405, 2, 29],⟨areaIndex (0,3,5),true,(69547/100000)⟩⟩,
   .regular ⟨.polynomial 0,[404, 2, 382],⟨areaIndex (0,4,5),true,(15873/40000)⟩⟩, .regular ⟨.polynomial 1,[4, 36, 380],⟨areaIndex (0,5,9),true,(176437/250000)⟩⟩,
   .regular ⟨.polynomial 27,[36, 392, 7],⟨areaIndex (2,3,4),true,(396783/1000000)⟩⟩, .regular ⟨.polynomial 28,[393, 14, 29],⟨areaIndex (2,4,9),true,(205499/500000)⟩⟩,
   .regular ⟨.polynomial 29,[40, 15, 383],⟨areaIndex (2,5,9),true,(18457/40000)⟩⟩, .regular ⟨.polynomial 3,[13, 390, 387],⟨areaIndex (3,4,5),true,(162191/500000)⟩⟩,
   .regular ⟨.polynomial 31,[388, 12, 34],⟨areaIndex (4,5,9),true,(372373/1000000)⟩⟩, .regular ⟨.polynomial 48,[423, 5, 421, 40, 383],⟨areaIndex (0,1,9),true,(106159/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[420, 49, 8, 400, 21],⟨areaIndex (0,3,9),true,(30021/200000)⟩⟩, .regular ⟨.polynomial 41,[9, 395, 0, 3, 383],⟨areaIndex (3,5,9),true,(30087/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(30087/200000)⟩, ⟨areaIndex (0,3,9),true,(30021/200000)⟩, ⟨areaIndex (0,1,9),true,(106159/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(372373/1000000)⟩, ⟨areaIndex (3,4,5),true,(162191/500000)⟩, ⟨areaIndex (2,5,9),true,(18457/40000)⟩,
   ⟨areaIndex (2,4,9),true,(205499/500000)⟩, ⟨areaIndex (2,3,4),true,(396783/1000000)⟩, ⟨areaIndex (0,5,9),true,(176437/250000)⟩,
   ⟨areaIndex (0,4,5),true,(15873/40000)⟩, ⟨areaIndex (0,3,5),true,(69547/100000)⟩, ⟨areaIndex (0,3,4),true,(18449/31250)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 7,[11, 392, 414, 4, 382],⟨areaIndex (3,4,8),true,(69313/500000)⟩⟩, .regular ⟨.polynomial 8,[415, 4, 32, 393, 383],⟨areaIndex (4,8,9),true,(19429/125000)⟩⟩,
   .regular ⟨.polynomial 9,[12, 394, 11, 397, 374],⟨areaIndex (0,5,8),true,(211209/1000000)⟩⟩, .regular ⟨.polynomial 11,[31, 419, 396, 425, 403, 13, 387],⟨areaIndex (2,5,7),true,(45923/200000)⟩⟩,
   .regular ⟨.polynomial 42,[420, 9, 398, 28, 5, 0, 27],⟨areaIndex (0,7,9),true,(21123/125000)⟩⟩, .regular ⟨.polynomial 43,[426, 399, 11, 421, 48, 20, 386],⟨areaIndex (2,3,7),true,(114371/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[432, 42, 416, 48, 8, 406, 28],⟨areaIndex (0,2,9),true,(62101/500000)⟩⟩, .regular ⟨.polynomial 34,[429, 400, 17, 407, 31, 22, 30],⟨areaIndex (0,4,7),true,(61787/200000)⟩⟩,
   .regular ⟨.polynomial 49,[430, 400, 37, 422, 32, 7, 391],⟨areaIndex (2,4,8),true,(142567/1000000)⟩⟩, .regular ⟨.polynomial 50,[20, 398, 405, 22, 10, 402, 390],⟨areaIndex (3,5,7),true,(39603/250000)⟩⟩,
   .regular ⟨.polynomial 51,[432, 402, 17, 7, 431, 405, 394],⟨areaIndex (2,5,8),true,(96167/500000)⟩⟩, .regular ⟨.polynomial 44,[407, 8, 42, 406, 12, 403, 395],⟨areaIndex (5,8,9),true,(25041/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(25041/200000)⟩, ⟨areaIndex (2,5,8),true,(96167/500000)⟩, ⟨areaIndex (3,5,7),true,(39603/250000)⟩,
   ⟨areaIndex (2,4,8),true,(142567/1000000)⟩, ⟨areaIndex (0,4,7),true,(61787/200000)⟩, ⟨areaIndex (0,2,9),true,(62101/500000)⟩,
   ⟨areaIndex (2,3,7),true,(114371/1000000)⟩, ⟨areaIndex (0,7,9),true,(21123/125000)⟩, ⟨areaIndex (2,5,7),true,(45923/200000)⟩,
   ⟨areaIndex (0,5,8),true,(211209/1000000)⟩, ⟨areaIndex (4,8,9),true,(19429/125000)⟩, ⟨areaIndex (3,4,8),true,(69313/500000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 36,[434, 402, 22, 31, 36, 26, 35],⟨areaIndex (0,7,8),true,(246127/1000000)⟩⟩, .regular ⟨.polynomial 37,[20, 402, 17, 34, 41, 407, 36],⟨areaIndex (4,7,9),true,(36023/200000)⟩⟩,
   .regular ⟨.polynomial 39,[430, 6, 29],⟨areaIndex (0,3,4),true,(296121/500000)⟩⟩, .regular ⟨.polynomial 16,[431, 28, 5],⟨areaIndex (0,3,5),true,(696441/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[432, 3, 30],⟨areaIndex (0,3,8),true,(60247/125000)⟩⟩, .regular ⟨.polynomial 17,[431, 14, 409],⟨areaIndex (0,4,5),true,(397209/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 13, 4],⟨areaIndex (0,4,9),true,(329017/500000)⟩⟩, .regular ⟨.polynomial 45,[32, 14, 408],⟨areaIndex (0,5,9),true,(707013/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[11, 9, 412],⟨areaIndex (2,4,5),true,(427901/1000000)⟩⟩, .regular ⟨.polynomial 47,[421, 42, 7],⟨areaIndex (2,4,9),true,(412621/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[21, 417, 414],⟨areaIndex (3,4,5),true,(162313/500000)⟩⟩, .regular ⟨.polynomial 21,[415, 21, 11],⟨areaIndex (4,5,9),true,(373637/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(373637/1000000)⟩, ⟨areaIndex (3,4,5),true,(162313/500000)⟩, ⟨areaIndex (2,4,9),true,(412621/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(427901/1000000)⟩, ⟨areaIndex (0,5,9),true,(707013/1000000)⟩, ⟨areaIndex (0,4,9),true,(329017/500000)⟩,
   ⟨areaIndex (0,4,5),true,(397209/1000000)⟩, ⟨areaIndex (0,3,8),true,(60247/125000)⟩, ⟨areaIndex (0,3,5),true,(696441/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(296121/500000)⟩, ⟨areaIndex (4,7,9),true,(36023/200000)⟩, ⟨areaIndex (0,7,8),true,(246127/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 23,[6],⟨areaIndex (0,2,5),true,(397209/1000000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,5),false,(337687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[410, 41, 18, 442, 451, 404],⟨areaIndex (1,4,7),false,(441679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[411, 42, 19, 443, 20, 429, 5],⟨areaIndex (2,7,9),true,(70161/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,2, false⟩,[411, 18, 41, 444, 450, 3],⟨areaIndex (0,2,7),true,(84029/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[411, 421, 26, 443, 0, 429, 25],⟨areaIndex (2,7,8),true,(62539/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[412, 422, 27, 444, 15, 7],⟨areaIndex (3,4,8),true,(138947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[413, 423, 28, 445, 32, 427, 31],⟨areaIndex (3,8,9),true,(55179/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[414, 424, 29, 446, 13, 8],⟨areaIndex (4,8,9),true,(31269/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[413, 422, 28, 46, 18, 10, 429],⟨areaIndex (3,4,7),true,(95551/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[414, 423, 29, 47, 17, 429, 2],⟨areaIndex (3,7,8),true,(4479/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[408, 21, 7, 435, 10, 17, 15],⟨areaIndex (0,5,7),true,(27883/62500)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(27883/62500)⟩, ⟨areaIndex (3,7,8),true,(4479/31250)⟩, ⟨areaIndex (3,4,7),true,(95551/500000)⟩,
   ⟨areaIndex (4,8,9),true,(31269/200000)⟩, ⟨areaIndex (3,8,9),true,(55179/500000)⟩, ⟨areaIndex (3,4,8),true,(138947/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(62539/500000)⟩, ⟨areaIndex (0,2,7),true,(84029/500000)⟩, ⟨areaIndex (2,7,9),true,(70161/500000)⟩,
   ⟨areaIndex (1,4,7),false,(441679/1000000)⟩, ⟨areaIndex (2,3,5),false,(337687/500000)⟩, ⟨areaIndex (0,2,5),true,(397209/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[408, 428, 431, 5, 20, 18],⟨areaIndex (0,5,8),true,(211471/1000000)⟩⟩, .regular ⟨.polynomial 25,[453, 29, 3],⟨areaIndex (0,3,4),true,(593037/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[422, 454, 4],⟨areaIndex (0,4,7),false,(469509/1000000)⟩⟩, .regular ⟨.polynomial 26,[455, 3, 29],⟨areaIndex (0,3,5),true,(34877/50000)⟩⟩,
   .regular ⟨.polynomial 0,[454, 3, 432],⟨areaIndex (0,4,5),true,(397471/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 36, 430],⟨areaIndex (0,5,9),true,(44257/62500)⟩⟩,
   .regular ⟨.polynomial 1,[422, 6, 431],⟨areaIndex (0,7,9),false,(83283/250000)⟩⟩, .regular ⟨.polynomial 27,[37, 443, 9],⟨areaIndex (2,3,4),true,(398473/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[444, 16, 30],⟨areaIndex (2,4,9),true,(413437/1000000)⟩⟩, .regular ⟨.polynomial 29,[41, 17, 434],⟨areaIndex (2,5,9),true,(462937/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[15, 441, 438],⟨areaIndex (3,4,5),true,(324947/1000000)⟩⟩, .regular ⟨.polynomial 31,[439, 14, 35],⟨areaIndex (4,5,9),true,(7491/20000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(7491/20000)⟩, ⟨areaIndex (3,4,5),true,(324947/1000000)⟩, ⟨areaIndex (2,5,9),true,(462937/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(413437/1000000)⟩, ⟨areaIndex (2,3,4),true,(398473/1000000)⟩, ⟨areaIndex (0,7,9),false,(83283/250000)⟩,
   ⟨areaIndex (0,5,9),true,(44257/62500)⟩, ⟨areaIndex (0,4,5),true,(397471/1000000)⟩, ⟨areaIndex (0,3,5),true,(34877/50000)⟩,
   ⟨areaIndex (0,4,7),false,(469509/1000000)⟩, ⟨areaIndex (0,3,4),true,(593037/1000000)⟩, ⟨areaIndex (0,5,8),true,(211471/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 48,[474, 6, 472, 41, 434],⟨areaIndex (0,1,9),true,(26671/250000)⟩⟩, .regular ⟨.polynomial 32,[471, 49, 9, 451, 23],⟨areaIndex (0,3,9),true,(150933/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[10, 446, 0, 3, 434],⟨areaIndex (3,5,9),true,(3779/25000)⟩⟩, .regular ⟨.polynomial 7,[13, 443, 465, 4, 433],⟨areaIndex (3,4,8),true,(34779/250000)⟩⟩,
   .regular ⟨.polynomial 8,[466, 4, 33, 444, 434],⟨areaIndex (4,8,9),true,(156483/1000000)⟩⟩, .regular ⟨.polynomial 9,[13, 445, 12, 448, 425],⟨areaIndex (0,5,8),true,(105867/500000)⟩⟩,
   .regular ⟨.polynomial 11,[33, 470, 447, 476, 454, 14, 438],⟨areaIndex (2,5,7),true,(230103/1000000)⟩⟩, .regular ⟨.polynomial 55,[444, 17, 449, 14, 4, 47, 436],⟨areaIndex (3,5,7),true,(159151/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[472, 10, 450, 31, 6, 1, 30],⟨areaIndex (0,7,9),true,(84933/500000)⟩⟩, .regular ⟨.polynomial 43,[478, 451, 12, 473, 50, 23, 438],⟨areaIndex (2,3,7),true,(115121/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[484, 44, 468, 50, 9, 458, 31],⟨areaIndex (0,2,9),true,(125437/1000000)⟩⟩, .regular ⟨.polynomial 34,[481, 452, 19, 459, 34, 25, 33],⟨areaIndex (0,4,7),true,(31023/100000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(31023/100000)⟩, ⟨areaIndex (0,2,9),true,(125437/1000000)⟩, ⟨areaIndex (2,3,7),true,(115121/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(84933/500000)⟩, ⟨areaIndex (3,5,7),true,(159151/1000000)⟩, ⟨areaIndex (2,5,7),true,(230103/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(105867/500000)⟩, ⟨areaIndex (4,8,9),true,(156483/1000000)⟩, ⟨areaIndex (3,4,8),true,(34779/250000)⟩,
   ⟨areaIndex (3,5,9),true,(3779/25000)⟩, ⟨areaIndex (0,3,9),true,(150933/1000000)⟩, ⟨areaIndex (0,1,9),true,(26671/250000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 44,[456, 6, 41, 455, 10, 452, 444],⟨areaIndex (5,8,9),true,(3149/25000)⟩⟩, .regular ⟨.polynomial 36,[483, 451, 21, 31, 36, 26, 35],⟨areaIndex (0,7,8),true,(247407/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[18, 451, 15, 34, 41, 456, 36],⟨areaIndex (4,7,9),true,(90653/500000)⟩⟩, .regular ⟨.polynomial 39,[479, 3, 29],⟨areaIndex (0,3,4),true,(148583/250000)⟩⟩,
   .regular ⟨.polynomial 16,[480, 28, 8],⟨areaIndex (0,3,5),true,(698279/1000000)⟩⟩, .regular ⟨.polynomial 40,[481, 3, 30],⟨areaIndex (0,3,8),true,(96747/200000)⟩⟩,
   .regular ⟨.polynomial 17,[480, 12, 458],⟨areaIndex (0,4,5),true,(198867/500000)⟩⟩, .regular ⟨.polynomial 45,[447, 10, 456],⟨areaIndex (0,5,7),false,(304697/500000)⟩⟩,
   .regular ⟨.polynomial 45,[32, 11, 457],⟨areaIndex (0,5,9),true,(354497/500000)⟩⟩, .regular ⟨.polynomial 56,[11, 469, 35],⟨areaIndex (2,3,4),true,(399223/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[470, 42, 7],⟨areaIndex (2,4,9),true,(103657/250000)⟩⟩, .regular ⟨.polynomial 19,[16, 43, 460],⟨areaIndex (2,5,9),true,(18537/40000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(18537/40000)⟩, ⟨areaIndex (2,4,9),true,(103657/250000)⟩, ⟨areaIndex (2,3,4),true,(399223/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(354497/500000)⟩, ⟨areaIndex (0,5,7),false,(304697/500000)⟩, ⟨areaIndex (0,4,5),true,(198867/500000)⟩,
   ⟨areaIndex (0,3,8),true,(96747/200000)⟩, ⟨areaIndex (0,3,5),true,(698279/1000000)⟩, ⟨areaIndex (0,3,4),true,(148583/250000)⟩,
   ⟨areaIndex (4,7,9),true,(90653/500000)⟩, ⟨areaIndex (0,7,8),true,(247407/1000000)⟩, ⟨areaIndex (5,8,9),true,(3149/25000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 20,[20, 467, 464],⟨areaIndex (3,4,5),true,(81279/250000)⟩⟩, .regular ⟨.polynomial 21,[465, 20, 12],⟨areaIndex (4,5,9),true,(375443/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[7],⟨areaIndex (0,2,5),true,(198867/500000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,5),false,(168721/250000)⟩⟩,
   .regular ⟨.polynomial 57,[6],⟨areaIndex (2,4,5),false,(600777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[461, 43, 17, 493, 18, 479, 6],⟨areaIndex (2,7,9),true,(35229/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,2, false⟩,[461, 22, 42, 494, 500, 3],⟨areaIndex (0,2,7),true,(6737/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,3,4, true⟩,[462, 23, 43, 495, 463, 451],⟨areaIndex (3,4,7),false,(169549/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[462, 472, 26, 494, 16, 7],⟨areaIndex (3,4,8),true,(69669/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[461, 470, 24, 45, 17, 8, 477],⟨areaIndex (3,4,7),true,(95827/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[6, 26, 27, 24, 6],⟨areaIndex (3,5,7),false,(16483/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[7, 27, 28, 25, 6, 455],⟨areaIndex (4,5,7),false,(228723/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(228723/500000)⟩, ⟨areaIndex (3,5,7),false,(16483/50000)⟩, ⟨areaIndex (3,4,7),true,(95827/500000)⟩,
   ⟨areaIndex (3,4,8),true,(69669/500000)⟩, ⟨areaIndex (3,4,7),false,(169549/500000)⟩, ⟨areaIndex (0,2,7),true,(6737/40000)⟩,
   ⟨areaIndex (2,7,9),true,(35229/250000)⟩, ⟨areaIndex (2,4,5),false,(600777/1000000)⟩, ⟨areaIndex (2,3,5),false,(168721/250000)⟩,
   ⟨areaIndex (0,2,5),true,(198867/500000)⟩, ⟨areaIndex (4,5,9),true,(375443/1000000)⟩, ⟨areaIndex (3,4,5),true,(81279/250000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[457, 21, 6, 484, 9, 17, 15],⟨areaIndex (0,5,7),true,(446883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[457, 477, 480, 4, 20, 18],⟨areaIndex (0,5,8),true,(26491/125000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(26491/125000)⟩, ⟨areaIndex (0,5,7),true,(446883/1000000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(24638932851/100000000000)⟩, ⟨areaIndex (0,2,4),true,(205521/500000)⟩,
   ⟨areaIndex (0,2,4),false,(40771196993/50000000000)⟩, ⟨areaIndex (0,2,7),true,(6737/40000)⟩, ⟨areaIndex (0,2,9),true,(125437/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(92495719/195312500)⟩, ⟨areaIndex (0,3,5),false,(43613/50000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(96747/200000)⟩, ⟨areaIndex (0,3,9),true,(150933/1000000)⟩, ⟨areaIndex (0,4,7),true,(31023/100000)⟩,
   ⟨areaIndex (0,4,7),false,(469509/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),false,(436111708631/500000000000)⟩,
   ⟨areaIndex (0,5,7),true,(446883/1000000)⟩, ⟨areaIndex (0,5,7),false,(304697/500000)⟩, ⟨areaIndex (0,5,8),true,(26491/125000)⟩,
   ⟨areaIndex (0,5,8),false,(106919/250000)⟩, ⟨areaIndex (0,5,9),true,(354497/500000)⟩, ⟨areaIndex (0,5,9),false,(43613/50000)⟩,
   ⟨areaIndex (0,7,9),true,(84933/500000)⟩, ⟨areaIndex (0,7,9),false,(83283/250000)⟩, ⟨areaIndex (2,3,7),true,(115121/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(600777/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(103657/250000)⟩,
   ⟨areaIndex (2,4,9),false,(294479/500000)⟩, ⟨areaIndex (2,5,7),true,(230103/1000000)⟩, ⟨areaIndex (2,5,9),true,(18537/40000)⟩,
   ⟨areaIndex (2,7,9),true,(35229/250000)⟩, ⟨areaIndex (3,4,5),true,(81279/250000)⟩, ⟨areaIndex (3,4,5),false,(480960223921/1000000000000)⟩,
   ⟨areaIndex (3,4,7),true,(95827/500000)⟩, ⟨areaIndex (3,4,7),false,(169549/500000)⟩, ⟨areaIndex (3,4,8),true,(69669/500000)⟩,
   ⟨areaIndex (3,4,8),false,(294961/1000000)⟩, ⟨areaIndex (3,5,7),false,(16483/50000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,7),false,(228723/500000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(375443/1000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state38.contains) = true := by decide +kernel
  intro e he
  exact hb39 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmpmmpStage1
