module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpmmpmmpLHLH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhlhStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((1031407/4000000),(697543/2000000)), ((14637/125000),(123193/500000)), ((544653/1000000),(673943/1000000)), ((196113/250000),(907/1000)), ((14637/125000),(56319/200000)), ((196113/250000),(956287/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((568563/1000000),(647801/1000000)), ((179271/500000),(87971/200000)), ((6853/10000),(830989/1000000)), ((46601/62500),(829511/1000000)), ((819861/1000000),(1)), ((680741/2000000),(96677/200000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (2,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(569722235419/1000000000000)⟩, ⟨areaIndex (2,3,8),false,(267384524873/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(929442687589/1000000000000)⟩,
   ⟨areaIndex (1,5,7),false,(111802310683/200000000000)⟩, ⟨areaIndex (1,3,9),false,(125069863017/250000000000)⟩, ⟨areaIndex (1,3,5),false,(118814461181/125000000000)⟩,
   ⟨areaIndex (1,3,4),false,(110363/125000)⟩, ⟨areaIndex (1,2,8),false,(461910711817/1000000000000)⟩, ⟨areaIndex (1,2,5),false,(532505547089/1000000000000)⟩,
   ⟨areaIndex (1,2,3),false,(505060229/1000000000)⟩, ⟨areaIndex (0,8,9),false,(824174641/1600000000)⟩, ⟨areaIndex (0,5,9),false,(2793741/4000000)⟩,
   ⟨areaIndex (0,5,7),false,(1809788213541/4000000000000)⟩, ⟨areaIndex (0,4,9),false,(14649712689/20000000000)⟩, ⟨areaIndex (0,3,9),false,(1133259/2000000)⟩,
   ⟨areaIndex (0,3,5),false,(2793741/4000000)⟩, ⟨areaIndex (0,3,4),false,(340242733563/500000000000)⟩, ⟨areaIndex (0,2,8),false,(306908150431/500000000000)⟩,
   ⟨areaIndex (0,2,5),false,(1882822190763/4000000000000)⟩, ⟨areaIndex (0,2,3),false,(1449971379951/2000000000000)⟩, ⟨areaIndex (0,1,2),false,(388424726921/2000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(13187145279/62500000000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(132976390121/1000000000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(137542393127/400000000000)⟩,
   ⟨areaIndex (2,5,8),true,(127852926313/250000000000)⟩, ⟨areaIndex (2,5,7),true,(70431673523/500000000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(196113/250000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(196113/250000)⟩,
   ⟨areaIndex (1,3,4),true,(721679437/1000000000)⟩, ⟨areaIndex (1,2,7),true,(53470623357/500000000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(252164013117/2000000000000)⟩, ⟨areaIndex (0,5,8),true,(5971436933/20000000000)⟩, ⟨areaIndex (0,5,7),true,(495423624243/2000000000000)⟩,
   ⟨areaIndex (0,4,7),true,(344615771463/1000000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,9),true,(512693356701/2000000000000)⟩, ⟨areaIndex (0,2,8),true,(1769472265321/4000000000000)⟩, ⟨areaIndex (0,2,7),true,(402892422537/2000000000000)⟩,
   ⟨areaIndex (0,2,4),true,(791066607549/2000000000000)⟩, ⟨areaIndex (0,2,3),true,(2178664623853/4000000000000)⟩, ⟨areaIndex (0,1,9),true,(884260836627/4000000000000)⟩,
   ⟨areaIndex (0,1,8),true,(233821046893/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(633581560197/4000000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(159757266437/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,7) true false
      [((-1),[9]), ((-1),[5, 8]), ((1),[5]), ((1),[3, 8])] (569722235419/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (267384524873/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (929442687589/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (111802310683/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (125069863017/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (118814461181/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (110363/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (461910711817/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (532505547089/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (505060229/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (824174641/1600000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (2793741/4000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (1809788213541/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (14649712689/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[0])] (2793741/4000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (340242733563/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (306908150431/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (1882822190763/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (1449971379951/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (388424726921/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (5,7,8) true true
      [((-1),[8, 11]), ((1),[5, 8]), ((1),[9, 10]), ((-1),[5, 10])] (13187145279/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,7,8) true true
      [((-1),[8, 11]), ((1),[8]), ((1),[4, 11]), ((1),[9, 10]), ((-1),[4, 9]), ((-1),[10])] (132976390121/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,9) false true
      [((-1),[2, 13]), ((-1),[5, 12]), ((1),[2, 5])] (137542393127/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false true
      [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5])] (127852926313/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false true
      [((-1),[2, 9]), ((-1),[5, 8]), ((1),[2, 5])] (70431673523/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (196113/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (196113/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (721679437/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,7) true true
      [((-1),[2, 9]), ((1),[1, 9])] (53470623357/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,7,8) true true
      [((-1),[8, 11]), ((1),[0, 8]), ((1),[9, 10]), ((-1),[0, 10])] (252164013117/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (5971436933/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (495423624243/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (344615771463/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (512693356701/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (1769472265321/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (402892422537/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (791066607549/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (2178664623853/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (884260836627/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (233821046893/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (633581560197/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (159757266437/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,4,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (0,5,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (0,8,9) 7

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .fan (1,2,8) 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .fan (2,4,8) 7

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .fan (3,5,7) 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨9,0,2,3,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 2 1 3 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 9 1 2 7 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 9 1 3 5 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 9 2 3 7 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 3 0 2 7 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 3 0 5 7 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 3 2 4 7 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 1 3 2 5 7 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 1 3 4 5 8 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 3 0 1 7 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 2 7 0 3 5 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 2 8 0 1 3 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 2 8 1 3 7 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 7 9 2 3 4 5

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,2,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,3,7,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,5,7,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,4,7,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,5,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (3,5,7,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (3,5,8,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def terms35 : SignedPoly := [((1319259/2000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .fan (0,2,8) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,3,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (3,5,9) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨3,0,5,8,9⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 2 8 0 1 7 9

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 2 8 0 3 7 9

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (1,2,3,7)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (1,3,5,7)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (1,3,7,9)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (3,5,7,9)

def clause47 : Clause := [(relation47.index facts false).getD []]

def terms48 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation49 : Relation := .fan (1,3,9) 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (0,1,2,5)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (0,2,3,7)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,3,5,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (0,2,3) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨0,2,3,7,9⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (2,3,5,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (1,2,7,8)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (2,3,4,8)

def clause58 : Clause := [(relation58.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   clause35_holds S hbox hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   clause48_holds S hs,
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[16, 53, 31],⟨areaIndex (0,4,8),false,(247243/500000)⟩⟩, .regular ⟨.polynomial 1,[54, 50, 31],⟨areaIndex (0,3,5),true,(484571/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[17, 55, 32],⟨areaIndex (0,5,8),false,(128109/250000)⟩⟩, .regular ⟨.polynomial 2,[54, 50, 28],⟨areaIndex (0,4,9),true,(106123/200000)⟩⟩,
   .regular ⟨.polynomial 3,[54, 51, 26],⟨areaIndex (0,5,9),true,(433711/1000000)⟩⟩, .regular ⟨.polynomial 4,[53, 52, 26],⟨areaIndex (0,8,9),true,(156041/500000)⟩⟩,
   .regular ⟨.polynomial 5,[52, 48, 40],⟨areaIndex (1,2,8),true,(292941/1000000)⟩⟩, .regular ⟨.polynomial 6,[45, 41, 33],⟨areaIndex (2,4,8),true,(4984/15625)⟩⟩,
   .regular ⟨.polynomial 7,[38, 37, 31],⟨areaIndex (3,5,7),true,(198497/500000)⟩⟩, .regular ⟨.polynomial 7,[9, 39, 38],⟨areaIndex (5,7,8),false,(383723/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[73, 40, 63, 54, 25],⟨areaIndex (1,3,8),true,(73499/500000)⟩⟩, .regular ⟨.polynomial 9,[69, 41, 64, 51, 26],⟨areaIndex (2,3,8),true,(88489/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(88489/500000)⟩, ⟨areaIndex (1,3,8),true,(73499/500000)⟩, ⟨areaIndex (5,7,8),false,(383723/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(198497/500000)⟩, ⟨areaIndex (2,4,8),true,(4984/15625)⟩, ⟨areaIndex (1,2,8),true,(292941/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(156041/500000)⟩, ⟨areaIndex (0,5,9),true,(433711/1000000)⟩, ⟨areaIndex (0,4,9),true,(106123/200000)⟩,
   ⟨areaIndex (0,5,8),false,(128109/250000)⟩, ⟨areaIndex (0,3,5),true,(484571/1000000)⟩, ⟨areaIndex (0,4,8),false,(247243/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[69, 44, 64, 53, 28],⟨areaIndex (2,4,5),true,(148903/1000000)⟩⟩, .regular ⟨.polynomial 11,[65, 37, 9, 40, 12],⟨areaIndex (4,5,9),true,(23457/200000)⟩⟩,
   .regular ⟨.polynomial 12,[69, 44, 67, 50, 15],⟨areaIndex (0,5,8),true,(331737/1000000)⟩⟩, .regular ⟨.polynomial 13,[69, 43, 9, 54, 29],⟨areaIndex (2,8,9),true,(18659/200000)⟩⟩,
   .regular ⟨.polynomial 14,[59, 71, 45, 80, 5, 72, 35],⟨areaIndex (1,7,8),true,(109521/1000000)⟩⟩, .regular ⟨.polynomial 15,[51, 76, 0, 71, 10, 64, 27],⟨areaIndex (1,2,7),true,(18413/125000)⟩⟩,
   .regular ⟨.polynomial 16,[62, 65, 9, 77, 61, 13, 32],⟨areaIndex (1,5,7),true,(177409/500000)⟩⟩, .regular ⟨.polynomial 16,[63, 66, 10, 78, 62, 14, 22],⟨areaIndex (0,3,9),true,(359653/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[49, 74, 54, 0, 8, 67, 30],⟨areaIndex (2,3,7),true,(143167/1000000)⟩⟩, .regular ⟨.polynomial 18,[77, 10, 55, 84, 76, 64, 30],⟨areaIndex (0,7,8),true,(198921/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[44, 85, 69, 66, 17, 65, 26],⟨areaIndex (0,5,7),true,(35731/125000)⟩⟩, .regular ⟨.polynomial 19,[45, 86, 70, 67, 18, 66, 35],⟨areaIndex (1,3,9),true,(316067/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(316067/1000000)⟩, ⟨areaIndex (0,5,7),true,(35731/125000)⟩, ⟨areaIndex (0,7,8),true,(198921/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(143167/1000000)⟩, ⟨areaIndex (0,3,9),true,(359653/1000000)⟩, ⟨areaIndex (1,5,7),true,(177409/500000)⟩,
   ⟨areaIndex (1,2,7),true,(18413/125000)⟩, ⟨areaIndex (1,7,8),true,(109521/1000000)⟩, ⟨areaIndex (2,8,9),true,(18659/200000)⟩,
   ⟨areaIndex (0,5,8),true,(331737/1000000)⟩, ⟨areaIndex (4,5,9),true,(23457/200000)⟩, ⟨areaIndex (2,4,5),true,(148903/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 20,[62, 13, 58, 69, 16, 67, 33],⟨areaIndex (4,7,8),true,(21869/100000)⟩⟩, .regular ⟨.polynomial 21,[62, 14, 59, 69, 61, 68, 34],⟨areaIndex (5,7,8),true,(139807/500000)⟩⟩,
   .regular ⟨.polynomial 21,[63, 15, 60, 70, 62, 69, 16],⟨areaIndex (1,2,3),true,(36803/100000)⟩⟩, .regular ⟨.polynomial 22,[54, 3, 51, 71, 13, 16, 33],⟨areaIndex (5,8,9),true,(135449/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[89, 67, 75, 1, 87, 7, 47],⟨areaIndex (1,7,9),true,(111183/1000000)⟩⟩, .regular ⟨.polynomial 24,[27, 63, 59, 85, 82, 66, 26],⟨areaIndex (2,3,7),true,(150067/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[93, 64, 73, 85, 91, 18, 37],⟨areaIndex (0,3,7),true,(214083/1000000)⟩⟩, .regular ⟨.polynomial 26,[74, 15, 2, 19, 7, 65, 38],⟨areaIndex (3,7,9),true,(62509/500000)⟩⟩,
   .regular ⟨.polynomial 27,[73, 54, 64, 65, 19, 0, 34],⟨areaIndex (4,7,9),true,(3951/40000)⟩⟩, .regular ⟨.polynomial 28,[89, 11, 67],⟨areaIndex (0,2,8),true,(493367/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[3, 81, 2],⟨areaIndex (0,3,9),true,(432101/1000000)⟩⟩, .regular ⟨.polynomial 30,[12, 82, 57],⟨areaIndex (0,5,9),true,(58981/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(58981/125000)⟩, ⟨areaIndex (0,3,9),true,(432101/1000000)⟩, ⟨areaIndex (0,2,8),true,(493367/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(3951/40000)⟩, ⟨areaIndex (3,7,9),true,(62509/500000)⟩, ⟨areaIndex (0,3,7),true,(214083/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(150067/1000000)⟩, ⟨areaIndex (1,7,9),true,(111183/1000000)⟩, ⟨areaIndex (5,8,9),true,(135449/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(36803/100000)⟩, ⟨areaIndex (5,7,8),true,(139807/500000)⟩, ⟨areaIndex (4,7,8),true,(21869/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 31,[74, 70, 11],⟨areaIndex (2,4,8),true,(40469/100000)⟩⟩, .regular ⟨.polynomial 32,[74, 71, 11],⟨areaIndex (2,5,8),true,(513477/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[68, 67, 12],⟨areaIndex (3,5,7),true,(232807/500000)⟩⟩, .regular ⟨.polynomial 34,[69, 67, 11],⟨areaIndex (3,5,9),true,(321449/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[72],⟨areaIndex (3,5,9),false,(56663/100000)⟩⟩, .regular ⟨.polynomial 36,[73],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[59, 76, 20, 98, 7, 81, 70],⟨areaIndex (3,7,9),true,(144377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, true⟩,[58, 73, 28, 96, 62, 61],⟨areaIndex (0,2,8),false,(18581/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[59, 74, 29, 97, 106, 49],⟨areaIndex (1,5,8),false,(685001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[60, 75, 30, 98, 106, 88, 26],⟨areaIndex (1,7,8),true,(13657/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[61, 76, 31, 99, 100, 85, 81],⟨areaIndex (2,8,9),true,(148153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[62, 77, 32, 100, 12, 7],⟨areaIndex (3,8,9),true,(50169/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(50169/500000)⟩, ⟨areaIndex (2,8,9),true,(148153/1000000)⟩, ⟨areaIndex (1,7,8),true,(13657/100000)⟩,
   ⟨areaIndex (1,5,8),false,(685001/1000000)⟩, ⟨areaIndex (0,2,8),false,(18581/31250)⟩, ⟨areaIndex (3,7,9),true,(144377/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,9),false,(56663/100000)⟩, ⟨areaIndex (3,5,9),true,(321449/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(232807/500000)⟩, ⟨areaIndex (2,5,8),true,(513477/1000000)⟩, ⟨areaIndex (2,4,8),true,(40469/100000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,3,5, true⟩,[62, 5, 95, 17, 63, 7],⟨areaIndex (3,5,7),false,(133501/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,5,9, false⟩,[62, 16, 96, 100, 60, 35],⟨areaIndex (5,7,9),false,(8321/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[59, 20, 93, 32, 110, 16, 103],⟨areaIndex (0,7,8),true,(208563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,1,5, false⟩,[58, 85, 5, 33, 59, 6],⟨areaIndex (1,5,7),false,(250999/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,7, true⟩,[3, 26, 81, 82, 3],⟨areaIndex (5,7,8),false,(87001/250000)⟩⟩, .regular ⟨.polynomial 37,[109, 2, 87],⟨areaIndex (0,2,8),true,(503009/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[23, 101, 11],⟨areaIndex (0,3,9),true,(22573/50000)⟩⟩, .regular ⟨.polynomial 5,[37, 9, 89],⟨areaIndex (1,2,8),true,(188437/500000)⟩⟩,
   .regular ⟨.polynomial 39,[86, 8, 28],⟨areaIndex (3,5,9),true,(328787/1000000)⟩⟩, .regular ⟨.polynomial 40,[110, 0, 2, 87, 72],⟨areaIndex (3,8,9),true,(103893/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[95, 87, 92, 19, 5],⟨areaIndex (2,3,7),true,(162073/1000000)⟩⟩, .regular ⟨.polynomial 12,[5, 89, 112, 21, 60],⟨areaIndex (0,5,8),true,(353547/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(353547/1000000)⟩, ⟨areaIndex (2,3,7),true,(162073/1000000)⟩, ⟨areaIndex (3,8,9),true,(103893/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(328787/1000000)⟩, ⟨areaIndex (1,2,8),true,(188437/500000)⟩, ⟨areaIndex (0,3,9),true,(22573/50000)⟩,
   ⟨areaIndex (0,2,8),true,(503009/1000000)⟩, ⟨areaIndex (5,7,8),false,(87001/250000)⟩, ⟨areaIndex (1,5,7),false,(250999/500000)⟩,
   ⟨areaIndex (0,7,8),true,(208563/1000000)⟩, ⟨areaIndex (5,7,9),false,(8321/31250)⟩, ⟨areaIndex (3,5,7),false,(133501/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 12,[6, 90, 113, 22, 57],⟨areaIndex (2,3,8),true,(92239/500000)⟩⟩, .regular ⟨.polynomial 15,[95, 120, 15, 115, 5, 108, 71],⟨areaIndex (1,2,7),true,(175919/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[106, 109, 23, 121, 105, 26, 76],⟨areaIndex (1,5,7),true,(387849/1000000)⟩⟩, .regular ⟨.polynomial 18,[119, 52, 97, 126, 9, 106, 72],⟨areaIndex (0,7,8),true,(210087/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[86, 127, 111, 108, 28, 107, 68],⟨areaIndex (0,5,7),true,(292937/1000000)⟩⟩, .regular ⟨.polynomial 20,[103, 54, 99, 110, 28, 108, 74],⟨areaIndex (4,7,8),true,(234473/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[103, 55, 100, 110, 28, 109, 75],⟨areaIndex (5,7,8),true,(139997/500000)⟩⟩, .regular ⟨.polynomial 25,[130, 101, 110, 13, 128, 6, 74],⟨areaIndex (0,3,7),true,(3576/15625)⟩⟩,
   .regular ⟨.polynomial 42,[129, 21, 115, 12, 127, 102, 24],⟨areaIndex (1,7,9),true,(13299/100000)⟩⟩, .regular ⟨.polynomial 43,[1, 22, 116, 8, 14, 103, 25],⟨areaIndex (3,7,9),true,(39123/250000)⟩⟩,
   .regular ⟨.polynomial 28,[126, 6, 104],⟨areaIndex (0,2,8),true,(504533/1000000)⟩⟩, .regular ⟨.polynomial 29,[3, 118, 1],⟨areaIndex (0,3,9),true,(119589/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(119589/250000)⟩, ⟨areaIndex (0,2,8),true,(504533/1000000)⟩, ⟨areaIndex (3,7,9),true,(39123/250000)⟩,
   ⟨areaIndex (1,7,9),true,(13299/100000)⟩, ⟨areaIndex (0,3,7),true,(3576/15625)⟩, ⟨areaIndex (5,7,8),true,(139997/500000)⟩,
   ⟨areaIndex (4,7,8),true,(234473/1000000)⟩, ⟨areaIndex (0,5,7),true,(292937/1000000)⟩, ⟨areaIndex (0,7,8),true,(210087/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(387849/1000000)⟩, ⟨areaIndex (1,2,7),true,(175919/1000000)⟩, ⟨areaIndex (2,3,8),true,(92239/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 30,[7, 119, 94],⟨areaIndex (0,5,9),true,(478937/1000000)⟩⟩, .regular ⟨.polynomial 44,[11, 116, 14],⟨areaIndex (1,2,3),true,(26937/62500)⟩⟩,
   .regular ⟨.polynomial 45,[117, 22, 25],⟨areaIndex (1,3,5),false,(471501/500000)⟩⟩, .regular ⟨.polynomial 46,[118, 6, 5],⟨areaIndex (1,3,9),true,(191241/500000)⟩⟩,
   .regular ⟨.polynomial 31,[114, 110, 10],⟨areaIndex (2,4,8),true,(420473/1000000)⟩⟩, .regular ⟨.polynomial 32,[114, 111, 10],⟨areaIndex (2,5,8),true,(513857/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[108, 107, 11],⟨areaIndex (3,5,7),true,(232997/500000)⟩⟩, .regular ⟨.polynomial 47,[0, 9, 29],⟨areaIndex (3,5,9),true,(178107/500000)⟩⟩,
   .regular ⟨.polynomial 48,[6],⟨areaIndex (1,2,5),true,(26937/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[37, 115, 17, 137, 9, 120, 23],⟨areaIndex (3,7,9),true,(156963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[97, 112, 22, 135, 144, 7],⟨areaIndex (1,5,8),false,(679489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[98, 113, 23, 136, 144, 126, 20],⟨areaIndex (1,7,8),true,(17621/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(17621/125000)⟩, ⟨areaIndex (1,5,8),false,(679489/1000000)⟩, ⟨areaIndex (3,7,9),true,(156963/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(26937/62500)⟩, ⟨areaIndex (3,5,9),true,(178107/500000)⟩, ⟨areaIndex (3,5,7),true,(232997/500000)⟩,
   ⟨areaIndex (2,5,8),true,(513857/1000000)⟩, ⟨areaIndex (2,4,8),true,(420473/1000000)⟩, ⟨areaIndex (1,3,9),true,(191241/500000)⟩,
   ⟨areaIndex (1,3,5),false,(471501/500000)⟩, ⟨areaIndex (1,2,3),true,(26937/62500)⟩, ⟨areaIndex (0,5,9),true,(478937/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[99, 114, 24, 137, 12, 4],⟨areaIndex (3,8,9),true,(55563/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,3,5, true⟩,[99, 3, 132, 17, 100, 44],⟨areaIndex (3,5,7),false,(265283/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,9, false⟩,[100, 4, 133, 18, 97, 6],⟨areaIndex (5,7,9),false,(243237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[96, 28, 130, 25, 147, 16, 140],⟨areaIndex (0,7,8),true,(213967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,1,5, false⟩,[95, 122, 4, 26, 96, 5],⟨areaIndex (1,5,7),false,(248913/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[96, 123, 5, 27, 13, 128, 4],⟨areaIndex (3,7,9),true,(79093/500000)⟩⟩,
   .regular ⟨.polynomial 37,[146, 2, 124],⟨areaIndex (0,2,8),true,(508413/1000000)⟩⟩, .regular ⟨.polynomial 38,[23, 138, 1],⟨areaIndex (0,3,9),true,(9601/20000)⟩⟩,
   .regular ⟨.polynomial 5,[30, 8, 126],⟨areaIndex (1,2,8),true,(409887/1000000)⟩⟩, .regular ⟨.polynomial 49,[136, 24, 3],⟨areaIndex (1,3,9),true,(24011/62500)⟩⟩,
   .regular ⟨.polynomial 12,[3, 124, 147, 16, 95],⟨areaIndex (0,5,8),true,(355559/1000000)⟩⟩, .regular ⟨.polynomial 12,[4, 125, 148, 17, 92],⟨areaIndex (2,3,8),true,(185527/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(185527/1000000)⟩, ⟨areaIndex (0,5,8),true,(355559/1000000)⟩, ⟨areaIndex (1,3,9),true,(24011/62500)⟩,
   ⟨areaIndex (1,2,8),true,(409887/1000000)⟩, ⟨areaIndex (0,3,9),true,(9601/20000)⟩, ⟨areaIndex (0,2,8),true,(508413/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(79093/500000)⟩, ⟨areaIndex (1,5,7),false,(248913/500000)⟩, ⟨areaIndex (0,7,8),true,(213967/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(243237/1000000)⟩, ⟨areaIndex (3,5,7),false,(265283/500000)⟩, ⟨areaIndex (3,8,9),true,(55563/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 15,[130, 155, 12, 150, 3, 143, 106],⟨areaIndex (1,2,7),true,(46017/250000)⟩⟩, .regular ⟨.polynomial 16,[141, 144, 18, 156, 140, 24, 111],⟨areaIndex (1,5,7),true,(389161/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[127, 152, 132, 6, 2, 145, 108],⟨areaIndex (2,3,7),true,(10403/62500)⟩⟩, .regular ⟨.polynomial 20,[137, 88, 133, 144, 22, 142, 108],⟨areaIndex (4,7,8),true,(237379/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[137, 89, 134, 144, 22, 143, 109],⟨areaIndex (5,7,8),true,(4376/15625)⟩⟩, .regular ⟨.polynomial 25,[164, 135, 144, 10, 162, 5, 108],⟨areaIndex (0,3,7),true,(28789/125000)⟩⟩,
   .regular ⟨.polynomial 42,[163, 55, 149, 9, 161, 136, 58],⟨areaIndex (1,7,9),true,(69077/500000)⟩⟩, .regular ⟨.polynomial 26,[146, 56, 0, 7, 9, 137, 110],⟨areaIndex (3,7,9),true,(162667/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[124, 166, 23],⟨areaIndex (0,2,5),true,(329779/1000000)⟩⟩, .regular ⟨.polynomial 51,[161, 3, 6],⟨areaIndex (0,2,3),true,(299103/500000)⟩⟩,
   .regular ⟨.polynomial 52,[159, 11, 136],⟨areaIndex (0,3,5),true,(541559/1000000)⟩⟩, .regular ⟨.polynomial 29,[5, 154, 3],⟨areaIndex (0,3,9),true,(485979/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(485979/1000000)⟩, ⟨areaIndex (0,3,5),true,(541559/1000000)⟩, ⟨areaIndex (0,2,3),true,(299103/500000)⟩,
   ⟨areaIndex (0,2,5),true,(329779/1000000)⟩, ⟨areaIndex (3,7,9),true,(162667/1000000)⟩, ⟨areaIndex (1,7,9),true,(69077/500000)⟩,
   ⟨areaIndex (0,3,7),true,(28789/125000)⟩, ⟨areaIndex (5,7,8),true,(4376/15625)⟩, ⟨areaIndex (4,7,8),true,(237379/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(10403/62500)⟩, ⟨areaIndex (1,5,7),true,(389161/1000000)⟩, ⟨areaIndex (1,2,7),true,(46017/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 44,[11, 151, 9],⟨areaIndex (1,2,3),true,(110879/250000)⟩⟩, .regular ⟨.polynomial 44,[118, 12, 152],⟨areaIndex (2,3,7),false,(227993/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[153, 21, 24],⟨areaIndex (1,3,5),false,(29231/31250)⟩⟩, .regular ⟨.polynomial 46,[154, 8, 7],⟨areaIndex (1,3,9),true,(393821/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[150, 146, 12],⟨areaIndex (2,4,8),true,(423379/1000000)⟩⟩, .regular ⟨.polynomial 32,[150, 147, 12],⟨areaIndex (2,5,8),true,(513927/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[144, 143, 13],⟨areaIndex (3,5,7),true,(29129/62500)⟩⟩, .regular ⟨.polynomial 47,[0, 11, 28],⟨areaIndex (3,5,9),true,(192747/500000)⟩⟩,
   .regular ⟨.polynomial 48,[7],⟨areaIndex (1,2,5),true,(110879/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[132, 147, 22, 170, 179, 6],⟨areaIndex (1,5,8),false,(134781/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[133, 148, 23, 171, 179, 161, 20],⟨areaIndex (1,7,8),true,(70571/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[134, 149, 24, 172, 11, 3],⟨areaIndex (3,8,9),true,(2901/25000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(2901/25000)⟩, ⟨areaIndex (1,7,8),true,(70571/500000)⟩, ⟨areaIndex (1,5,8),false,(134781/200000)⟩,
   ⟨areaIndex (1,2,5),true,(110879/250000)⟩, ⟨areaIndex (3,5,9),true,(192747/500000)⟩, ⟨areaIndex (3,5,7),true,(29129/62500)⟩,
   ⟨areaIndex (2,5,8),true,(513927/1000000)⟩, ⟨areaIndex (2,4,8),true,(423379/1000000)⟩, ⟨areaIndex (1,3,9),true,(393821/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(29231/31250)⟩, ⟨areaIndex (2,3,7),false,(227993/1000000)⟩, ⟨areaIndex (1,2,3),true,(110879/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[134, 16, 167, 18, 14, 174],⟨areaIndex (0,2,7),true,(202377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,3,5, true⟩,[135, 17, 168, 19, 136, 80],⟨areaIndex (3,5,7),false,(530229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,9, false⟩,[136, 18, 169, 20, 133, 6],⟨areaIndex (5,7,9),false,(118323/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[132, 24, 166, 26, 185, 18, 16],⟨areaIndex (0,5,7),true,(12003/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[133, 25, 167, 27, 184, 33, 177],⟨areaIndex (0,7,8),true,(215901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,1,5, false⟩,[132, 159, 6, 28, 133, 7],⟨areaIndex (1,5,7),false,(495017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[133, 160, 7, 29, 14, 165, 6],⟨areaIndex (3,7,9),true,(162747/1000000)⟩⟩, .regular ⟨.polynomial 53,[6, 25, 28],⟨areaIndex (0,2,3),true,(599137/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 3, 162],⟨areaIndex (0,2,8),true,(255639/500000)⟩⟩, .regular ⟨.polynomial 38,[27, 176, 2],⟨areaIndex (0,3,9),true,(486059/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 177, 152],⟨areaIndex (0,5,9),true,(19443/40000)⟩⟩, .regular ⟨.polynomial 5,[34, 12, 165],⟨areaIndex (1,2,8),true,(41821/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(41821/100000)⟩, ⟨areaIndex (0,5,9),true,(19443/40000)⟩, ⟨areaIndex (0,3,9),true,(486059/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(255639/500000)⟩, ⟨areaIndex (0,2,3),true,(599137/1000000)⟩, ⟨areaIndex (3,7,9),true,(162747/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(495017/1000000)⟩, ⟨areaIndex (0,7,8),true,(215901/1000000)⟩, ⟨areaIndex (0,5,7),true,(12003/40000)⟩,
   ⟨areaIndex (5,7,9),false,(118323/500000)⟩, ⟨areaIndex (3,5,7),false,(530229/1000000)⟩, ⟨areaIndex (0,2,7),true,(202377/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 49,[175, 29, 5],⟨areaIndex (1,3,9),true,(393901/1000000)⟩⟩, .regular ⟨.polynomial 54,[5, 180, 187, 31, 147],⟨areaIndex (0,2,7),true,(202529/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 164, 187, 20, 131],⟨areaIndex (2,3,8),true,(9303/50000)⟩⟩, .regular ⟨.polynomial 15,[169, 194, 16, 189, 3, 182, 145],⟨areaIndex (1,2,7),true,(185657/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[180, 183, 21, 195, 179, 5, 150],⟨areaIndex (1,5,7),true,(9759/25000)⟩⟩, .regular ⟨.polynomial 17,[166, 191, 171, 7, 2, 184, 147],⟨areaIndex (2,3,7),true,(167629/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[176, 127, 172, 183, 25, 181, 147],⟨areaIndex (4,7,8),true,(118957/500000)⟩⟩, .regular ⟨.polynomial 21,[176, 128, 173, 183, 25, 182, 148],⟨areaIndex (5,7,8),true,(280077/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[33, 174, 170, 6, 193, 177, 30],⟨areaIndex (0,5,8),true,(180489/500000)⟩⟩, .regular ⟨.polynomial 25,[204, 175, 184, 12, 202, 6, 148],⟨areaIndex (0,3,7),true,(7221/31250)⟩⟩,
   .regular ⟨.polynomial 42,[203, 95, 189, 10, 201, 176, 98],⟨areaIndex (1,7,9),true,(27891/200000)⟩⟩, .regular ⟨.polynomial 26,[186, 96, 0, 8, 10, 177, 150],⟨areaIndex (3,7,9),true,(165309/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(165309/1000000)⟩, ⟨areaIndex (1,7,9),true,(27891/200000)⟩, ⟨areaIndex (0,3,7),true,(7221/31250)⟩,
   ⟨areaIndex (0,5,8),true,(180489/500000)⟩, ⟨areaIndex (5,7,8),true,(280077/1000000)⟩, ⟨areaIndex (4,7,8),true,(118957/500000)⟩,
   ⟨areaIndex (2,3,7),true,(167629/1000000)⟩, ⟨areaIndex (1,5,7),true,(9759/25000)⟩, ⟨areaIndex (1,2,7),true,(185657/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(9303/50000)⟩, ⟨areaIndex (0,2,7),true,(202529/1000000)⟩, ⟨areaIndex (1,3,9),true,(393901/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 50,[164, 206, 27],⟨areaIndex (0,2,5),true,(342303/1000000)⟩⟩, .regular ⟨.polynomial 51,[11, 3, 7],⟨areaIndex (0,2,3),true,(60123/100000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 21, 180],⟨areaIndex (0,2,8),true,(51143/100000)⟩⟩, .regular ⟨.polynomial 52,[200, 6, 177],⟨areaIndex (0,3,5),true,(273489/500000)⟩⟩,
   .regular ⟨.polynomial 29,[6, 195, 4],⟨areaIndex (0,3,9),true,(489381/1000000)⟩⟩, .regular ⟨.polynomial 44,[13, 192, 11],⟨areaIndex (1,2,3),true,(223143/500000)⟩⟩,
   .regular ⟨.polynomial 44,[159, 14, 193],⟨areaIndex (2,3,7),false,(56601/250000)⟩⟩, .regular ⟨.polynomial 45,[194, 25, 29],⟨areaIndex (1,3,5),false,(466123/500000)⟩⟩,
   .regular ⟨.polynomial 46,[195, 9, 8],⟨areaIndex (1,3,9),true,(99441/250000)⟩⟩, .regular ⟨.polynomial 31,[191, 187, 14],⟨areaIndex (2,4,8),true,(211957/500000)⟩⟩,
   .regular ⟨.polynomial 32,[191, 188, 14],⟨areaIndex (2,5,8),true,(25697/50000)⟩⟩, .regular ⟨.polynomial 33,[185, 184, 15],⟨areaIndex (3,5,7),true,(466077/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(466077/1000000)⟩, ⟨areaIndex (2,5,8),true,(25697/50000)⟩, ⟨areaIndex (2,4,8),true,(211957/500000)⟩,
   ⟨areaIndex (1,3,9),true,(99441/250000)⟩, ⟨areaIndex (1,3,5),false,(466123/500000)⟩, ⟨areaIndex (2,3,7),false,(56601/250000)⟩,
   ⟨areaIndex (1,2,3),true,(223143/500000)⟩, ⟨areaIndex (0,3,9),true,(489381/1000000)⟩, ⟨areaIndex (0,3,5),true,(273489/500000)⟩,
   ⟨areaIndex (0,2,8),true,(51143/100000)⟩, ⟨areaIndex (0,2,3),true,(60123/100000)⟩, ⟨areaIndex (0,2,5),true,(342303/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 47,[0, 12, 33],⟨areaIndex (3,5,9),true,(19737/50000)⟩⟩, .regular ⟨.polynomial 48,[7],⟨areaIndex (1,2,5),true,(223143/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[173, 188, 17, 211, 220, 6],⟨areaIndex (1,5,8),false,(671597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[174, 189, 18, 212, 220, 202, 22],⟨areaIndex (1,7,8),true,(70651/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[174, 16, 207, 18, 14, 214],⟨areaIndex (0,2,7),true,(203217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,3,5, true⟩,[175, 17, 208, 19, 176, 120],⟨areaIndex (3,5,7),false,(132513/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,9, false⟩,[176, 18, 209, 20, 173, 5],⟨areaIndex (5,7,9),false,(14637/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[172, 25, 206, 27, 225, 18, 15],⟨areaIndex (0,5,7),true,(61157/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[173, 26, 207, 28, 224, 17, 217],⟨areaIndex (0,7,8),true,(108393/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,1,5, false⟩,[172, 199, 5, 29, 173, 6],⟨areaIndex (1,5,7),false,(493831/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[5, 24, 28],⟨areaIndex (0,2,3),true,(300959/500000)⟩⟩, .regular ⟨.polynomial 37,[6, 2, 201],⟨areaIndex (0,2,8),true,(513003/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(513003/1000000)⟩, ⟨areaIndex (0,2,3),true,(300959/500000)⟩, ⟨areaIndex (1,5,7),false,(493831/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(108393/500000)⟩, ⟨areaIndex (0,5,7),true,(61157/200000)⟩, ⟨areaIndex (5,7,9),false,(14637/62500)⟩,
   ⟨areaIndex (3,5,7),false,(132513/250000)⟩, ⟨areaIndex (0,2,7),true,(203217/1000000)⟩, ⟨areaIndex (1,7,8),true,(70651/500000)⟩,
   ⟨areaIndex (1,5,8),false,(671597/1000000)⟩, ⟨areaIndex (1,2,5),true,(223143/500000)⟩, ⟨areaIndex (3,5,9),true,(19737/50000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 3,[4, 215, 190],⟨areaIndex (0,5,9),true,(98357/200000)⟩⟩, .regular ⟨.polynomial 5,[33, 9, 203],⟨areaIndex (1,2,8),true,(419959/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[3, 217, 224, 28, 184],⟨areaIndex (0,2,7),true,(20333/100000)⟩⟩, .regular ⟨.polynomial 12,[3, 201, 224, 16, 168],⟨areaIndex (2,3,8),true,(1491/8000)⟩⟩,
   .regular ⟨.polynomial 15,[206, 231, 12, 226, 2, 219, 182],⟨areaIndex (1,2,7),true,(46513/250000)⟩⟩, .regular ⟨.polynomial 16,[217, 220, 17, 232, 216, 4, 187],⟨areaIndex (1,5,7),true,(195651/500000)⟩⟩,
   .regular ⟨.polynomial 17,[203, 228, 208, 25, 2, 221, 184],⟨areaIndex (2,3,7),true,(33657/200000)⟩⟩, .regular ⟨.polynomial 20,[213, 164, 209, 220, 21, 218, 184],⟨areaIndex (4,7,8),true,(238013/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[213, 165, 210, 220, 21, 219, 185],⟨areaIndex (5,7,8),true,(280079/1000000)⟩⟩, .regular ⟨.polynomial 24,[29, 211, 207, 6, 230, 214, 26],⟨areaIndex (0,5,8),true,(183033/500000)⟩⟩,
   .regular ⟨.polynomial 25,[241, 212, 221, 10, 239, 6, 185],⟨areaIndex (0,3,7),true,(231527/1000000)⟩⟩, .regular ⟨.polynomial 42,[240, 132, 226, 9, 238, 213, 135],⟨areaIndex (1,7,9),true,(139729/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(139729/1000000)⟩, ⟨areaIndex (0,3,7),true,(231527/1000000)⟩, ⟨areaIndex (0,5,8),true,(183033/500000)⟩,
   ⟨areaIndex (5,7,8),true,(280079/1000000)⟩, ⟨areaIndex (4,7,8),true,(238013/1000000)⟩, ⟨areaIndex (2,3,7),true,(33657/200000)⟩,
   ⟨areaIndex (1,5,7),true,(195651/500000)⟩, ⟨areaIndex (1,2,7),true,(46513/250000)⟩, ⟨areaIndex (2,3,8),true,(1491/8000)⟩,
   ⟨areaIndex (0,2,7),true,(20333/100000)⟩, ⟨areaIndex (1,2,8),true,(419959/1000000)⟩, ⟨areaIndex (0,5,9),true,(98357/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 26,[223, 133, 0, 8, 27, 214, 187],⟨areaIndex (3,7,9),true,(41573/250000)⟩⟩, .regular ⟨.polynomial 50,[201, 243, 23],⟨areaIndex (0,2,5),true,(345073/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[11, 3, 7],⟨areaIndex (0,2,3),true,(301571/500000)⟩⟩, .regular ⟨.polynomial 28,[12, 18, 217],⟨areaIndex (0,2,8),true,(128279/250000)⟩⟩,
   .regular ⟨.polynomial 52,[237, 6, 214],⟨areaIndex (0,3,5),true,(276033/500000)⟩⟩, .regular ⟨.polynomial 29,[6, 232, 4],⟨areaIndex (0,3,9),true,(490819/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[13, 229, 11],⟨areaIndex (1,2,3),true,(447337/1000000)⟩⟩, .regular ⟨.polynomial 44,[196, 14, 230],⟨areaIndex (2,3,7),false,(226009/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[231, 22, 26],⟨areaIndex (1,3,5),false,(930883/1000000)⟩⟩, .regular ⟨.polynomial 46,[232, 9, 8],⟨areaIndex (1,3,9),true,(399021/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[228, 224, 14],⟨areaIndex (2,4,8),true,(424013/1000000)⟩⟩, .regular ⟨.polynomial 32,[228, 225, 14],⟨areaIndex (2,5,8),true,(256971/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(256971/500000)⟩, ⟨areaIndex (2,4,8),true,(424013/1000000)⟩, ⟨areaIndex (1,3,9),true,(399021/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(930883/1000000)⟩, ⟨areaIndex (2,3,7),false,(226009/1000000)⟩, ⟨areaIndex (1,2,3),true,(447337/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(490819/1000000)⟩, ⟨areaIndex (0,3,5),true,(276033/500000)⟩, ⟨areaIndex (0,2,8),true,(128279/250000)⟩,
   ⟨areaIndex (0,2,3),true,(301571/500000)⟩, ⟨areaIndex (0,2,5),true,(345073/1000000)⟩, ⟨areaIndex (3,7,9),true,(41573/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 33,[222, 221, 15],⟨areaIndex (3,5,7),true,(466079/1000000)⟩⟩, .regular ⟨.polynomial 47,[0, 12, 30],⟨areaIndex (3,5,9),true,(398179/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[7],⟨areaIndex (1,2,5),true,(447337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[210, 225, 17, 248, 257, 6],⟨areaIndex (1,5,8),false,(670597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[211, 226, 18, 249, 257, 239, 22],⟨areaIndex (1,7,8),true,(35357/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[211, 16, 244, 18, 14, 251],⟨areaIndex (0,2,7),true,(25467/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,3,5, true⟩,[212, 17, 245, 19, 213, 157],⟨areaIndex (3,5,7),false,(529947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,9, false⟩,[213, 18, 246, 20, 210, 5],⟨areaIndex (5,7,9),false,(233067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[209, 25, 243, 27, 262, 18, 15],⟨areaIndex (0,5,7),true,(77131/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[210, 26, 244, 28, 261, 17, 254],⟨areaIndex (0,7,8),true,(217279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,1,5, false⟩,[209, 236, 5, 29, 210, 6],⟨areaIndex (1,5,7),false,(4933/10000)⟩⟩, .regular ⟨.polynomial 53,[5, 24, 28],⟨areaIndex (0,2,3),true,(150887/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(150887/250000)⟩, ⟨areaIndex (1,5,7),false,(4933/10000)⟩, ⟨areaIndex (0,7,8),true,(217279/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(77131/250000)⟩, ⟨areaIndex (5,7,9),false,(233067/1000000)⟩, ⟨areaIndex (3,5,7),false,(529947/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(25467/125000)⟩, ⟨areaIndex (1,7,8),true,(35357/250000)⟩, ⟨areaIndex (1,5,8),false,(670597/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(447337/1000000)⟩, ⟨areaIndex (3,5,9),true,(398179/1000000)⟩, ⟨areaIndex (3,5,7),true,(466079/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 37,[6, 2, 238],⟨areaIndex (0,2,8),true,(102803/200000)⟩⟩, .regular ⟨.polynomial 3,[4, 252, 227],⟨areaIndex (0,5,9),true,(123631/250000)⟩⟩,
   .regular ⟨.polynomial 5,[33, 9, 240],⟨areaIndex (1,2,8),true,(1314/3125)⟩⟩, .regular ⟨.polynomial 54,[3, 254, 261, 28, 221],⟨areaIndex (0,2,7),true,(203803/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[3, 238, 261, 16, 205],⟨areaIndex (2,3,8),true,(186559/1000000)⟩⟩, .regular ⟨.polynomial 15,[243, 268, 12, 263, 2, 256, 219],⟨areaIndex (1,2,7),true,(186209/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[254, 257, 17, 269, 253, 4, 224],⟨areaIndex (1,5,7),true,(48969/125000)⟩⟩, .regular ⟨.polynomial 17,[240, 265, 245, 25, 2, 258, 221],⟨areaIndex (2,3,7),true,(84289/500000)⟩⟩,
   .regular ⟨.polynomial 20,[250, 201, 246, 257, 21, 255, 221],⟨areaIndex (4,7,8),true,(238031/1000000)⟩⟩, .regular ⟨.polynomial 21,[250, 202, 247, 257, 21, 256, 222],⟨areaIndex (5,7,8),true,(3501/12500)⟩⟩,
   .regular ⟨.polynomial 24,[29, 248, 244, 6, 267, 251, 26],⟨areaIndex (0,5,8),true,(184497/500000)⟩⟩, .regular ⟨.polynomial 25,[278, 249, 258, 10, 276, 6, 222],⟨areaIndex (0,3,7),true,(115897/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(115897/500000)⟩, ⟨areaIndex (0,5,8),true,(184497/500000)⟩, ⟨areaIndex (5,7,8),true,(3501/12500)⟩,
   ⟨areaIndex (4,7,8),true,(238031/1000000)⟩, ⟨areaIndex (2,3,7),true,(84289/500000)⟩, ⟨areaIndex (1,5,7),true,(48969/125000)⟩,
   ⟨areaIndex (1,2,7),true,(186209/1000000)⟩, ⟨areaIndex (2,3,8),true,(186559/1000000)⟩, ⟨areaIndex (0,2,7),true,(203803/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(1314/3125)⟩, ⟨areaIndex (0,5,9),true,(123631/250000)⟩, ⟨areaIndex (0,2,8),true,(102803/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 42,[277, 169, 263, 9, 275, 250, 172],⟨areaIndex (1,7,9),true,(13981/100000)⟩⟩, .regular ⟨.polynomial 26,[260, 170, 0, 8, 27, 251, 224],⟨areaIndex (3,7,9),true,(166633/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[238, 280, 23],⟨areaIndex (0,2,5),true,(86531/250000)⟩⟩, .regular ⟨.polynomial 51,[11, 3, 7],⟨areaIndex (0,2,3),true,(24167/40000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 18, 254],⟨areaIndex (0,2,8),true,(257041/500000)⟩⟩, .regular ⟨.polynomial 52,[274, 6, 251],⟨areaIndex (0,3,5),true,(277497/500000)⟩⟩,
   .regular ⟨.polynomial 29,[6, 269, 4],⟨areaIndex (0,3,9),true,(491427/1000000)⟩⟩, .regular ⟨.polynomial 44,[13, 266, 11],⟨areaIndex (1,2,3),true,(447787/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[233, 14, 267],⟨areaIndex (2,3,7),false,(56463/250000)⟩⟩, .regular ⟨.polynomial 45,[268, 22, 26],⟨areaIndex (1,3,5),false,(930247/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[269, 9, 8],⟨areaIndex (1,3,9),true,(399443/1000000)⟩⟩, .regular ⟨.polynomial 31,[265, 261, 14],⟨areaIndex (2,4,8),true,(424031/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(424031/1000000)⟩, ⟨areaIndex (1,3,9),true,(399443/1000000)⟩, ⟨areaIndex (1,3,5),false,(930247/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(56463/250000)⟩, ⟨areaIndex (1,2,3),true,(447787/1000000)⟩, ⟨areaIndex (0,3,9),true,(491427/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(277497/500000)⟩, ⟨areaIndex (0,2,8),true,(257041/500000)⟩, ⟨areaIndex (0,2,3),true,(24167/40000)⟩,
   ⟨areaIndex (0,2,5),true,(86531/250000)⟩, ⟨areaIndex (3,7,9),true,(166633/1000000)⟩, ⟨areaIndex (1,7,9),true,(13981/100000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 32,[265, 262, 14],⟨areaIndex (2,5,8),true,(513943/1000000)⟩⟩, .regular ⟨.polynomial 33,[259, 258, 15],⟨areaIndex (3,5,7),true,(2913/6250)⟩⟩,
   .regular ⟨.polynomial 47,[0, 12, 30],⟨areaIndex (3,5,9),true,(199823/500000)⟩⟩, .regular ⟨.polynomial 48,[7],⟨areaIndex (1,2,5),true,(447787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[247, 262, 17, 285, 294, 6],⟨areaIndex (1,5,8),false,(67013/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[248, 263, 18, 286, 294, 276, 22],⟨areaIndex (1,7,8),true,(141487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[248, 16, 281, 18, 14, 288],⟨areaIndex (0,2,7),true,(204027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,3,5, true⟩,[249, 17, 282, 19, 250, 194],⟨areaIndex (3,5,7),false,(132471/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,9, false⟩,[250, 18, 283, 20, 247, 5],⟨areaIndex (5,7,9),false,(232497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[246, 25, 280, 27, 299, 18, 15],⟨areaIndex (0,5,7),true,(15497/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[247, 26, 281, 28, 298, 17, 291],⟨areaIndex (0,7,8),true,(217539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,1,5, false⟩,[246, 273, 5, 29, 247, 6],⟨areaIndex (1,5,7),false,(493053/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(493053/1000000)⟩, ⟨areaIndex (0,7,8),true,(217539/1000000)⟩, ⟨areaIndex (0,5,7),true,(15497/50000)⟩,
   ⟨areaIndex (5,7,9),false,(232497/1000000)⟩, ⟨areaIndex (3,5,7),false,(132471/250000)⟩, ⟨areaIndex (0,2,7),true,(204027/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(141487/1000000)⟩, ⟨areaIndex (1,5,8),false,(67013/100000)⟩, ⟨areaIndex (1,2,5),true,(447787/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(199823/500000)⟩, ⟨areaIndex (3,5,7),true,(2913/6250)⟩, ⟨areaIndex (2,5,8),true,(513943/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 53,[5, 24, 28],⟨areaIndex (0,2,3),true,(604399/1000000)⟩⟩, .regular ⟨.polynomial 37,[6, 2, 275],⟨areaIndex (0,2,8),true,(257283/500000)⟩⟩,
   .regular ⟨.polynomial 3,[4, 289, 264],⟨areaIndex (0,5,9),true,(24797/50000)⟩⟩, .regular ⟨.polynomial 5,[33, 9, 277],⟨areaIndex (1,2,8),true,(52587/125000)⟩⟩,
   .regular ⟨.polynomial 54,[3, 291, 298, 28, 258],⟨areaIndex (0,2,7),true,(6377/31250)⟩⟩, .regular ⟨.polynomial 12,[3, 275, 298, 16, 242],⟨areaIndex (2,3,8),true,(9333/50000)⟩⟩,
   .regular ⟨.polynomial 15,[280, 305, 12, 300, 2, 293, 256],⟨areaIndex (1,2,7),true,(93139/500000)⟩⟩, .regular ⟨.polynomial 16,[291, 294, 17, 306, 290, 4, 261],⟨areaIndex (1,5,7),true,(78397/200000)⟩⟩,
   .regular ⟨.polynomial 17,[277, 302, 282, 25, 2, 295, 258],⟨areaIndex (2,3,7),true,(84353/500000)⟩⟩, .regular ⟨.polynomial 20,[287, 238, 283, 294, 21, 292, 258],⟨areaIndex (4,7,8),true,(119017/500000)⟩⟩,
   .regular ⟨.polynomial 24,[28, 284, 280, 5, 303, 287, 25],⟨areaIndex (0,5,8),true,(92641/250000)⟩⟩, .regular ⟨.polynomial 25,[314, 285, 294, 9, 312, 5, 258],⟨areaIndex (0,3,7),true,(11597/50000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(11597/50000)⟩, ⟨areaIndex (0,5,8),true,(92641/250000)⟩, ⟨areaIndex (4,7,8),true,(119017/500000)⟩,
   ⟨areaIndex (2,3,7),true,(84353/500000)⟩, ⟨areaIndex (1,5,7),true,(78397/200000)⟩, ⟨areaIndex (1,2,7),true,(93139/500000)⟩,
   ⟨areaIndex (2,3,8),true,(9333/50000)⟩, ⟨areaIndex (0,2,7),true,(6377/31250)⟩, ⟨areaIndex (1,2,8),true,(52587/125000)⟩,
   ⟨areaIndex (0,5,9),true,(24797/50000)⟩, ⟨areaIndex (0,2,8),true,(257283/500000)⟩, ⟨areaIndex (0,2,3),true,(604399/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 42,[313, 205, 299, 8, 311, 286, 208],⟨areaIndex (1,7,9),true,(34961/250000)⟩⟩, .regular ⟨.polynomial 26,[296, 206, 0, 7, 26, 287, 260],⟨areaIndex (3,7,9),true,(166763/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[274, 316, 22],⟨areaIndex (0,2,5),true,(173287/500000)⟩⟩, .regular ⟨.polynomial 51,[10, 3, 6],⟨areaIndex (0,2,3),true,(60471/100000)⟩⟩,
   .regular ⟨.polynomial 28,[11, 17, 290],⟨areaIndex (0,2,8),true,(514603/1000000)⟩⟩, .regular ⟨.polynomial 52,[310, 6, 287],⟨areaIndex (0,3,5),true,(139141/250000)⟩⟩,
   .regular ⟨.polynomial 29,[6, 305, 4],⟨areaIndex (0,3,9),true,(491703/1000000)⟩⟩, .regular ⟨.polynomial 44,[12, 302, 10],⟨areaIndex (1,2,3),true,(27999/62500)⟩⟩,
   .regular ⟨.polynomial 44,[269, 13, 303],⟨areaIndex (2,3,7),false,(225783/1000000)⟩⟩, .regular ⟨.polynomial 45,[304, 21, 25],⟨areaIndex (1,3,5),false,(929937/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[305, 9, 8],⟨areaIndex (1,3,9),true,(399607/1000000)⟩⟩, .regular ⟨.polynomial 55,[17, 34, 293],⟨areaIndex (2,3,5),true,(793603/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(793603/1000000)⟩, ⟨areaIndex (1,3,9),true,(399607/1000000)⟩, ⟨areaIndex (1,3,5),false,(929937/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(225783/1000000)⟩, ⟨areaIndex (1,2,3),true,(27999/62500)⟩, ⟨areaIndex (0,3,9),true,(491703/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(139141/250000)⟩, ⟨areaIndex (0,2,8),true,(514603/1000000)⟩, ⟨areaIndex (0,2,3),true,(60471/100000)⟩,
   ⟨areaIndex (0,2,5),true,(173287/500000)⟩, ⟨areaIndex (3,7,9),true,(166763/1000000)⟩, ⟨areaIndex (1,7,9),true,(34961/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 31,[302, 298, 14],⟨areaIndex (2,4,8),true,(212017/500000)⟩⟩, .regular ⟨.polynomial 47,[35, 11, 28],⟨areaIndex (3,5,9),true,(200173/500000)⟩⟩,
   .regular ⟨.polynomial 48,[6],⟨areaIndex (1,2,5),true,(27999/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[282, 297, 16, 320, 329, 5],⟨areaIndex (1,5,8),false,(669903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[283, 298, 17, 321, 329, 311, 20],⟨areaIndex (1,7,8),true,(70759/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[283, 15, 316, 17, 13, 323],⟨areaIndex (0,2,7),true,(204181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,3,5, true⟩,[284, 16, 317, 18, 285, 229],⟨areaIndex (3,5,7),false,(10597/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,9, false⟩,[285, 17, 318, 19, 282, 5],⟨areaIndex (5,7,9),false,(116101/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[281, 23, 315, 25, 334, 17, 14],⟨areaIndex (0,5,7),true,(62133/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[282, 24, 316, 26, 333, 16, 326],⟨areaIndex (0,7,8),true,(217671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,1,5, false⟩,[281, 308, 5, 27, 282, 6],⟨areaIndex (1,5,7),false,(123233/250000)⟩⟩, .regular ⟨.polynomial 53,[5, 23, 26],⟨areaIndex (0,2,3),true,(604827/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(604827/1000000)⟩, ⟨areaIndex (1,5,7),false,(123233/250000)⟩, ⟨areaIndex (0,7,8),true,(217671/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(62133/200000)⟩, ⟨areaIndex (5,7,9),false,(116101/500000)⟩, ⟨areaIndex (3,5,7),false,(10597/20000)⟩,
   ⟨areaIndex (0,2,7),true,(204181/1000000)⟩, ⟨areaIndex (1,7,8),true,(70759/500000)⟩, ⟨areaIndex (1,5,8),false,(669903/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(27999/62500)⟩, ⟨areaIndex (3,5,9),true,(200173/500000)⟩, ⟨areaIndex (2,4,8),true,(212017/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 37,[6, 2, 310],⟨areaIndex (0,2,8),true,(128713/250000)⟩⟩, .regular ⟨.polynomial 3,[4, 324, 299],⟨areaIndex (0,5,9),true,(99333/200000)⟩⟩,
   .regular ⟨.polynomial 5,[31, 9, 312],⟨areaIndex (1,2,8),true,(105199/250000)⟩⟩, .regular ⟨.polynomial 54,[3, 326, 333, 27, 293],⟨areaIndex (0,2,7),true,(1021/5000)⟩⟩,
   .regular ⟨.polynomial 56,[342, 16, 22, 13, 18],⟨areaIndex (0,2,5),true,(173741/500000)⟩⟩, .regular ⟨.polynomial 12,[4, 311, 334, 52, 278],⟨areaIndex (2,3,8),true,(186711/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[316, 341, 13, 336, 3, 329, 292],⟨areaIndex (1,2,7),true,(186311/1000000)⟩⟩, .regular ⟨.polynomial 16,[327, 330, 53, 342, 326, 5, 297],⟨areaIndex (1,5,7),true,(49013/125000)⟩⟩,
   .regular ⟨.polynomial 17,[313, 338, 318, 25, 2, 331, 294],⟨areaIndex (2,3,7),true,(33753/200000)⟩⟩, .regular ⟨.polynomial 20,[323, 274, 319, 330, 20, 328, 294],⟨areaIndex (4,7,8),true,(47607/200000)⟩⟩,
   .regular ⟨.polynomial 24,[28, 320, 316, 6, 339, 323, 25],⟨areaIndex (0,5,8),true,(18569/50000)⟩⟩, .regular ⟨.polynomial 25,[350, 321, 330, 10, 348, 5, 294],⟨areaIndex (0,3,7),true,(46403/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(46403/200000)⟩, ⟨areaIndex (0,5,8),true,(18569/50000)⟩, ⟨areaIndex (4,7,8),true,(47607/200000)⟩,
   ⟨areaIndex (2,3,7),true,(33753/200000)⟩, ⟨areaIndex (1,5,7),true,(49013/125000)⟩, ⟨areaIndex (1,2,7),true,(186311/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(186711/1000000)⟩, ⟨areaIndex (0,2,5),true,(173741/500000)⟩, ⟨areaIndex (0,2,7),true,(1021/5000)⟩,
   ⟨areaIndex (1,2,8),true,(105199/250000)⟩, ⟨areaIndex (0,5,9),true,(99333/200000)⟩, ⟨areaIndex (0,2,8),true,(128713/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 42,[349, 241, 335, 9, 347, 322, 244],⟨areaIndex (1,7,9),true,(6993/50000)⟩⟩, .regular ⟨.polynomial 26,[332, 242, 0, 7, 26, 323, 296],⟨areaIndex (3,7,9),true,(83409/500000)⟩⟩,
   .regular ⟨.polynomial 51,[10, 2, 5],⟨areaIndex (0,2,3),true,(30249/50000)⟩⟩, .regular ⟨.polynomial 28,[11, 17, 325],⟨areaIndex (0,2,8),true,(514871/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[345, 5, 322],⟨areaIndex (0,3,5),true,(27869/50000)⟩⟩, .regular ⟨.polynomial 29,[5, 340, 3],⟨areaIndex (0,3,9),true,(491833/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 337, 9],⟨areaIndex (1,2,3),true,(112019/250000)⟩⟩, .regular ⟨.polynomial 44,[304, 12, 338],⟨areaIndex (2,3,7),false,(903/4000)⟩⟩,
   .regular ⟨.polynomial 45,[339, 21, 25],⟨areaIndex (1,3,5),false,(464891/500000)⟩⟩, .regular ⟨.polynomial 46,[340, 8, 7],⟨areaIndex (1,3,9),true,(199839/500000)⟩⟩,
   .regular ⟨.polynomial 55,[16, 69, 328],⟨areaIndex (2,3,5),true,(396827/500000)⟩⟩, .regular ⟨.polynomial 31,[337, 333, 13],⟨areaIndex (2,4,8),true,(84807/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(84807/200000)⟩, ⟨areaIndex (2,3,5),true,(396827/500000)⟩, ⟨areaIndex (1,3,9),true,(199839/500000)⟩,
   ⟨areaIndex (1,3,5),false,(464891/500000)⟩, ⟨areaIndex (2,3,7),false,(903/4000)⟩, ⟨areaIndex (1,2,3),true,(112019/250000)⟩,
   ⟨areaIndex (0,3,9),true,(491833/1000000)⟩, ⟨areaIndex (0,3,5),true,(27869/50000)⟩, ⟨areaIndex (0,2,8),true,(514871/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(30249/50000)⟩, ⟨areaIndex (3,7,9),true,(83409/500000)⟩, ⟨areaIndex (1,7,9),true,(6993/50000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 47,[70, 10, 28],⟨areaIndex (3,5,9),true,(50087/125000)⟩⟩, .regular ⟨.polynomial 48,[6],⟨areaIndex (1,2,5),true,(112019/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[317, 332, 15, 355, 364, 5],⟨areaIndex (1,5,8),false,(669789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[318, 333, 16, 356, 364, 346, 19],⟨areaIndex (1,7,8),true,(70767/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[318, 14, 351, 16, 13, 358],⟨areaIndex (0,2,7),true,(204259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,3,5, true⟩,[319, 15, 352, 17, 320, 264],⟨areaIndex (3,5,7),false,(529833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,9, false⟩,[320, 16, 353, 18, 317, 5],⟨areaIndex (5,7,9),false,(58013/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[316, 22, 350, 24, 369, 26, 14],⟨areaIndex (0,5,7),true,(311163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[317, 23, 351, 25, 368, 16, 361],⟨areaIndex (0,7,8),true,(27217/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,1,5, false⟩,[316, 343, 5, 26, 317, 6],⟨areaIndex (1,5,7),false,(492871/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[5, 22, 25],⟨areaIndex (0,2,3),true,(605039/1000000)⟩⟩, .regular ⟨.polynomial 37,[6, 2, 345],⟨areaIndex (0,2,8),true,(102999/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(102999/200000)⟩, ⟨areaIndex (0,2,3),true,(605039/1000000)⟩, ⟨areaIndex (1,5,7),false,(492871/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(27217/125000)⟩, ⟨areaIndex (0,5,7),true,(311163/1000000)⟩, ⟨areaIndex (5,7,9),false,(58013/250000)⟩,
   ⟨areaIndex (3,5,7),false,(529833/1000000)⟩, ⟨areaIndex (0,2,7),true,(204259/1000000)⟩, ⟨areaIndex (1,7,8),true,(70767/500000)⟩,
   ⟨areaIndex (1,5,8),false,(669789/1000000)⟩, ⟨areaIndex (1,2,5),true,(112019/250000)⟩, ⟨areaIndex (3,5,9),true,(50087/125000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 3,[4, 359, 334],⟨areaIndex (0,5,9),true,(497163/1000000)⟩⟩, .regular ⟨.polynomial 5,[30, 9, 347],⟨areaIndex (1,2,8),true,(84169/200000)⟩⟩,
   .regular ⟨.polynomial 54,[3, 361, 368, 26, 328],⟨areaIndex (0,2,7),true,(204269/1000000)⟩⟩, .regular ⟨.polynomial 56,[377, 16, 22, 13, 18],⟨areaIndex (0,2,5),true,(347993/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 346, 369, 87, 313],⟨areaIndex (2,3,8),true,(186737/1000000)⟩⟩, .regular ⟨.polynomial 15,[351, 376, 13, 371, 3, 364, 327],⟨areaIndex (1,2,7),true,(23291/125000)⟩⟩,
   .regular ⟨.polynomial 16,[362, 365, 88, 377, 361, 5, 332],⟨areaIndex (1,5,7),true,(196093/500000)⟩⟩, .regular ⟨.polynomial 17,[348, 373, 353, 25, 2, 366, 329],⟨areaIndex (2,3,7),true,(168793/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[27, 354, 350, 5, 373, 357, 24],⟨areaIndex (0,5,8),true,(371799/1000000)⟩⟩, .regular ⟨.polynomial 25,[384, 355, 364, 9, 382, 4, 328],⟨areaIndex (0,3,7),true,(58013/250000)⟩⟩,
   .regular ⟨.polynomial 42,[383, 275, 369, 8, 381, 356, 278],⟨areaIndex (1,7,9),true,(34967/250000)⟩⟩, .regular ⟨.polynomial 26,[366, 276, 0, 6, 25, 357, 330],⟨areaIndex (3,7,9),true,(166843/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(166843/1000000)⟩, ⟨areaIndex (1,7,9),true,(34967/250000)⟩, ⟨areaIndex (0,3,7),true,(58013/250000)⟩,
   ⟨areaIndex (0,5,8),true,(371799/1000000)⟩, ⟨areaIndex (2,3,7),true,(168793/1000000)⟩, ⟨areaIndex (1,5,7),true,(196093/500000)⟩,
   ⟨areaIndex (1,2,7),true,(23291/125000)⟩, ⟨areaIndex (2,3,8),true,(186737/1000000)⟩, ⟨areaIndex (0,2,5),true,(347993/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(204269/1000000)⟩, ⟨areaIndex (1,2,8),true,(84169/200000)⟩, ⟨areaIndex (0,5,9),true,(497163/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 51,[9, 2, 4],⟨areaIndex (0,2,3),true,(302557/500000)⟩⟩, .regular ⟨.polynomial 28,[10, 16, 359],⟨areaIndex (0,2,8),true,(103001/200000)⟩⟩,
   .regular ⟨.polynomial 52,[379, 5, 356],⟨areaIndex (0,3,5),true,(557799/1000000)⟩⟩, .regular ⟨.polynomial 29,[5, 374, 3],⟨areaIndex (0,3,9),true,(98379/200000)⟩⟩,
   .regular ⟨.polynomial 44,[10, 371, 8],⟨areaIndex (1,2,3),true,(448121/1000000)⟩⟩, .regular ⟨.polynomial 44,[338, 11, 372],⟨areaIndex (2,3,7),false,(225733/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[373, 20, 24],⟨areaIndex (1,3,5),false,(116213/125000)⟩⟩, .regular ⟨.polynomial 46,[374, 8, 7],⟨areaIndex (1,3,9),true,(399711/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[15, 103, 362],⟨areaIndex (2,3,5),true,(9921/12500)⟩⟩, .regular ⟨.polynomial 47,[103, 9, 26],⟨areaIndex (3,5,9),true,(400871/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[5],⟨areaIndex (1,2,5),true,(448121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[350, 365, 14, 388, 397, 4],⟨areaIndex (1,5,8),false,(167433/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(167433/250000)⟩, ⟨areaIndex (1,2,5),true,(448121/1000000)⟩, ⟨areaIndex (3,5,9),true,(400871/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(9921/12500)⟩, ⟨areaIndex (1,3,9),true,(399711/1000000)⟩, ⟨areaIndex (1,3,5),false,(116213/125000)⟩,
   ⟨areaIndex (2,3,7),false,(225733/1000000)⟩, ⟨areaIndex (1,2,3),true,(448121/1000000)⟩, ⟨areaIndex (0,3,9),true,(98379/200000)⟩,
   ⟨areaIndex (0,3,5),true,(557799/1000000)⟩, ⟨areaIndex (0,2,8),true,(103001/200000)⟩, ⟨areaIndex (0,2,3),true,(302557/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[351, 366, 15, 389, 397, 379, 17],⟨areaIndex (1,7,8),true,(28309/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[351, 13, 384, 15, 12, 391],⟨areaIndex (0,2,7),true,(102149/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,3,5, true⟩,[352, 14, 385, 16, 353, 297],⟨areaIndex (3,5,7),false,(16557/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,9, false⟩,[353, 15, 386, 17, 350, 5],⟨areaIndex (5,7,9),false,(115989/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[349, 20, 383, 22, 402, 24, 13],⟨areaIndex (0,5,7),true,(77857/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[350, 21, 384, 23, 401, 15, 394],⟨areaIndex (0,7,8),true,(217769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,1,5, false⟩,[349, 376, 5, 24, 350, 6],⟨areaIndex (1,5,7),false,(492839/1000000)⟩⟩, .regular ⟨.polynomial 53,[5, 21, 23],⟨areaIndex (0,2,3),true,(605143/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[6, 2, 378],⟨areaIndex (0,2,8),true,(515067/1000000)⟩⟩, .regular ⟨.polynomial 3,[4, 392, 367],⟨areaIndex (0,5,9),true,(124357/250000)⟩⟩,
   .regular ⟨.polynomial 5,[28, 9, 380],⟨areaIndex (1,2,8),true,(420873/1000000)⟩⟩, .regular ⟨.polynomial 54,[3, 394, 401, 25, 361],⟨areaIndex (0,2,7),true,(102151/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(102151/500000)⟩, ⟨areaIndex (1,2,8),true,(420873/1000000)⟩, ⟨areaIndex (0,5,9),true,(124357/250000)⟩,
   ⟨areaIndex (0,2,8),true,(515067/1000000)⟩, ⟨areaIndex (0,2,3),true,(605143/1000000)⟩, ⟨areaIndex (1,5,7),false,(492839/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(217769/1000000)⟩, ⟨areaIndex (0,5,7),true,(77857/250000)⟩, ⟨areaIndex (5,7,9),false,(115989/500000)⟩,
   ⟨areaIndex (3,5,7),false,(16557/31250)⟩, ⟨areaIndex (0,2,7),true,(102149/500000)⟩, ⟨areaIndex (1,7,8),true,(28309/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 56,[410, 15, 21, 13, 17],⟨areaIndex (0,2,5),true,(174127/500000)⟩⟩, .regular ⟨.polynomial 12,[4, 379, 402, 120, 346],⟨areaIndex (2,3,8),true,(747/4000)⟩⟩,
   .regular ⟨.polynomial 15,[384, 409, 13, 404, 3, 397, 360],⟨areaIndex (1,2,7),true,(93169/500000)⟩⟩, .regular ⟨.polynomial 16,[395, 398, 121, 410, 394, 5, 365],⟨areaIndex (1,5,7),true,(392229/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[381, 406, 386, 24, 2, 399, 362],⟨areaIndex (2,3,7),true,(168807/1000000)⟩⟩, .regular ⟨.polynomial 24,[26, 387, 383, 5, 406, 390, 23],⟨areaIndex (0,5,8),true,(372013/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[417, 388, 397, 9, 415, 4, 361],⟨areaIndex (0,3,7),true,(232071/1000000)⟩⟩, .regular ⟨.polynomial 42,[416, 308, 402, 8, 414, 389, 311],⟨areaIndex (1,7,9),true,(4371/31250)⟩⟩,
   .regular ⟨.polynomial 26,[399, 309, 0, 6, 24, 390, 363],⟨areaIndex (3,7,9),true,(33371/200000)⟩⟩, .regular ⟨.polynomial 52,[410, 3, 387],⟨areaIndex (0,3,5),true,(558013/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[3, 405, 1],⟨areaIndex (0,3,9),true,(245963/500000)⟩⟩, .regular ⟨.polynomial 44,[8, 402, 6],⟨areaIndex (1,2,3),true,(89629/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(89629/200000)⟩, ⟨areaIndex (0,3,9),true,(245963/500000)⟩, ⟨areaIndex (0,3,5),true,(558013/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(33371/200000)⟩, ⟨areaIndex (1,7,9),true,(4371/31250)⟩, ⟨areaIndex (0,3,7),true,(232071/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(372013/1000000)⟩, ⟨areaIndex (2,3,7),true,(168807/1000000)⟩, ⟨areaIndex (1,5,7),true,(392229/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(93169/500000)⟩, ⟨areaIndex (2,3,8),true,(747/4000)⟩, ⟨areaIndex (0,2,5),true,(174127/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 57,[9, 23, 394],⟨areaIndex (1,2,8),true,(420883/1000000)⟩⟩, .regular ⟨.polynomial 45,[404, 18, 22],⟨areaIndex (1,3,5),false,(929663/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[405, 6, 5],⟨areaIndex (1,3,9),true,(399727/1000000)⟩⟩, .regular ⟨.polynomial 58,[13, 63, 394],⟨areaIndex (2,3,4),true,(140757/200000)⟩⟩,
   .regular ⟨.polynomial 47,[134, 7, 24],⟨areaIndex (3,5,9),true,(400957/1000000)⟩⟩, .regular ⟨.polynomial 48,[5],⟨areaIndex (1,2,5),true,(89629/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[381, 396, 12, 419, 427, 409, 14],⟨areaIndex (1,7,8),true,(141551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[382, 397, 13, 420, 18, 325],⟨areaIndex (2,5,8),false,(309543/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[383, 398, 14, 421, 9, 3],⟨areaIndex (3,8,9),true,(118891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,2,5, false⟩,[376, 403, 2, 18, 3, 1],⟨areaIndex (2,5,7),false,(6703/31250)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(6703/31250)⟩, ⟨areaIndex (3,8,9),true,(118891/1000000)⟩, ⟨areaIndex (2,5,8),false,(309543/500000)⟩,
   ⟨areaIndex (1,7,8),true,(141551/1000000)⟩, ⟨areaIndex (1,2,5),true,(89629/200000)⟩, ⟨areaIndex (3,5,9),true,(400957/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(140757/200000)⟩, ⟨areaIndex (1,3,9),true,(399727/1000000)⟩, ⟨areaIndex (1,3,5),false,(929663/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(420883/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(558013/1000000)⟩, ⟨areaIndex (0,3,9),true,(245963/500000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(89629/200000)⟩,
   ⟨areaIndex (1,2,5),true,(89629/200000)⟩, ⟨areaIndex (1,2,8),true,(420883/1000000)⟩, ⟨areaIndex (1,3,5),false,(929663/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(399727/1000000)⟩, ⟨areaIndex (2,3,4),true,(140757/200000)⟩,
   ⟨areaIndex (2,3,8),true,(747/4000)⟩, ⟨areaIndex (2,5,7),false,(6703/31250)⟩, ⟨areaIndex (2,5,8),false,(309543/500000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(118891/1000000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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
  have hsub : exported.all (state30.contains) = true := by decide +kernel
  intro e he
  exact hb31 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhlhStage0
