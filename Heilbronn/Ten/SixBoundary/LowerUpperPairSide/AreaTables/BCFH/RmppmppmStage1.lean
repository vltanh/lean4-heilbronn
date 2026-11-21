module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmppmppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppmppmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((43199/250000),(91829/200000)), ((56213/500000),(201211/500000)), ((41307/62500),(852069/1000000)), ((129703/200000),(907/1000)), ((41307/62500),(852069/1000000)), ((713651/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((51187/125000),(695259/1000000)), ((24849/125000),(212051/500000)), ((306881/1000000),(609039/1000000)), ((289657/500000),(13629/15625)), ((866847/1000000),(1)), ((69583/250000),(108501/200000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(8720450807/12500000000)⟩, ⟨areaIndex (2,5,8),false,(284891847567/500000000000)⟩, ⟨areaIndex (2,4,5),false,(852069/1000000)⟩,
   ⟨areaIndex (2,3,9),false,(3330840231/15625000000)⟩, ⟨areaIndex (2,3,5),false,(58658449/62500000)⟩, ⟨areaIndex (1,5,9),false,(94856566713/100000000000)⟩,
   ⟨areaIndex (1,4,9),false,(91864099331/125000000000)⟩, ⟨areaIndex (1,4,5),false,(852069/1000000)⟩, ⟨areaIndex (1,3,9),false,(69748671429/125000000000)⟩,
   ⟨areaIndex (1,3,5),false,(494772191/500000000)⟩, ⟨areaIndex (1,2,5),false,(739643/1000000)⟩, ⟨areaIndex (1,2,4),false,(739643/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(670856201/1000000000)⟩, ⟨areaIndex (0,5,9),false,(206801/250000)⟩, ⟨areaIndex (0,4,5),false,(176208721269/250000000000)⟩,
   ⟨areaIndex (0,3,5),false,(206801/250000)⟩, ⟨areaIndex (0,2,9),false,(3313584199/6250000000)⟩, ⟨areaIndex (0,2,4),false,(852069/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(168149672399/200000000000)⟩, ⟨areaIndex (0,1,9),false,(96228691/195312500)⟩, ⟨areaIndex (0,1,3),false,(63937170481/100000000000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(3779549193/12500000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(230078844227/1000000000000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(147931/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(443444285779/1000000000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(21482463769/31250000000)⟩, ⟨areaIndex (1,3,4),true,(189748171/1000000000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(18447164699/100000000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(79562012469/200000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(31850327601/200000000000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(5256439671/31250000000)⟩, ⟨areaIndex (0,2,4),true,(41307/62500)⟩, ⟨areaIndex (0,2,3),true,(30450274733/62500000000)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(25900273357/125000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (8720450807/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (284891847567/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (852069/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (3330840231/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (58658449/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (94856566713/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (91864099331/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (852069/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (69748671429/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (494772191/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (739643/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (739643/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (670856201/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (206801/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (176208721269/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (206801/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (3313584199/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (852069/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (168149672399/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (96228691/195312500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (63937170481/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (3779549193/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (230078844227/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (147931/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (443444285779/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (21482463769/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (189748171/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (18447164699/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (79562012469/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (31850327601/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (5256439671/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (41307/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (30450274733/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (25900273357/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,3,5,7,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 1 2 3 5 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 4 1 3 5 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 4 2 3 5 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 3 0 2 7 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 3 2 5 7 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 7 2 3 4 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 4 0 1 3 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 5 0 3 4 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 3 5 0 2 4 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 4 8 0 1 3 5

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 7 8 2 3 4 5

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 7 9 0 1 3 5

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,2,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,3,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,2,3,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,5,7,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,5,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (3,5,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def terms27 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation33 : Relation := .fan (0,1,9) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,2,8) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,4,5) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,2,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,3,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (3,5,7) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨9,0,1,3,4⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 2 5 0 1 7 9

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 2 5 0 3 7 9

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 2 5 1 3 4 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 2 5 1 3 7 8

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (0,1,7,9)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (0,2,4,8)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (0,2,7,9)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (1,2,7,8)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (2,3,5,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (4,5,7,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def terms57 : SignedPoly := [((-1),[(2,4,8),(2,8,9)]), ((-1023/1000),[(2,4,8)]), ((1023/1000),[(4,8,9)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 3) (d := 9) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation58 : Relation := .fan (0,3,5) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (1,5,9) 7

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .fan (2,5,9) 7

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨2,5,7,8,9⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨3,0,1,5,9⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨5,0,2,3,7⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 0 7 2 3 5 9

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 2 5 0 3 7 8

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 4 8 1 3 5 9

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 7 9 0 2 3 5

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 7 9 2 3 4 5

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (0,2,3,7)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (1,4,7,9)

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .fan (0,2,3) 7

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .fan (0,2,9) 7

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .fan (1,4,5) 8

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .fan (1,8,9) 7

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .plucker ⟨0,2,4,5,9⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .plucker ⟨2,0,5,7,8⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .plucker ⟨8,1,3,4,9⟩

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 0 8 2 3 5 9

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .six 0 9 2 5 7 8

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 1 7 0 2 3 5

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .six 4 8 0 1 5 9

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .six 4 8 0 2 3 5

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .six 7 9 0 1 4 5

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .affine (0,4,5,8)

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨0,1,3,5,9⟩

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .six 0 7 2 3 4 9

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .affine (2,4,5,8)

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .fan (0,2,4) 7

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .plucker ⟨7,0,2,3,9⟩

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .affine (2,3,5,7)

def clause97 : Clause := [(relation97.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97]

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
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   clause57_holds S hs,
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 31, 25],⟨areaIndex (2,3,8),false,(70817/125000)⟩⟩, .regular ⟨.polynomial 1,[3, 32, 24],⟨areaIndex (2,4,8),false,(480069/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[61, 43, 59, 45, 7],⟨areaIndex (0,1,3),true,(229549/1000000)⟩⟩, .regular ⟨.polynomial 3,[46, 42, 45, 43, 11],⟨areaIndex (1,5,7),true,(47121/250000)⟩⟩,
   .regular ⟨.polynomial 4,[41, 34, 40, 36, 5],⟨areaIndex (2,3,7),true,(150827/1000000)⟩⟩, .regular ⟨.polynomial 5,[39, 35, 38, 37, 6],⟨areaIndex (2,4,7),true,(64227/500000)⟩⟩,
   .regular ⟨.polynomial 6,[53, 31, 49, 37, 10],⟨areaIndex (1,5,8),true,(44527/200000)⟩⟩, .regular ⟨.polynomial 7,[41, 32, 38, 35, 11],⟨areaIndex (4,5,8),true,(19283/200000)⟩⟩,
   .regular ⟨.polynomial 8,[60, 0, 58, 39, 6],⟨areaIndex (0,5,8),true,(110081/1000000)⟩⟩, .regular ⟨.polynomial 9,[34, 70, 40, 6, 45, 68, 13],⟨areaIndex (0,1,8),true,(25063/250000)⟩⟩,
   .regular ⟨.polynomial 10,[53, 60, 35, 70, 3, 61, 24],⟨areaIndex (1,3,8),true,(84173/500000)⟩⟩, .regular ⟨.polynomial 11,[48, 61, 36, 66, 42, 62, 10],⟨areaIndex (0,4,5),true,(150421/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(150421/500000)⟩, ⟨areaIndex (1,3,8),true,(84173/500000)⟩, ⟨areaIndex (0,1,8),true,(25063/250000)⟩,
   ⟨areaIndex (0,5,8),true,(110081/1000000)⟩, ⟨areaIndex (4,5,8),true,(19283/200000)⟩, ⟨areaIndex (1,5,8),true,(44527/200000)⟩,
   ⟨areaIndex (2,4,7),true,(64227/500000)⟩, ⟨areaIndex (2,3,7),true,(150827/1000000)⟩, ⟨areaIndex (1,5,7),true,(47121/250000)⟩,
   ⟨areaIndex (0,1,3),true,(229549/1000000)⟩, ⟨areaIndex (2,4,8),false,(480069/1000000)⟩, ⟨areaIndex (2,3,8),false,(70817/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[65, 1, 42, 9, 64, 54, 24],⟨areaIndex (0,7,8),true,(93837/1000000)⟩⟩, .regular ⟨.polynomial 13,[45, 2, 43, 56, 44, 55, 25],⟨areaIndex (5,7,8),true,(157313/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[52, 10, 42, 60, 48, 56, 18],⟨areaIndex (1,4,7),true,(26923/250000)⟩⟩, .regular ⟨.polynomial 15,[12, 9, 57, 70, 73, 53, 26],⟨areaIndex (0,3,7),true,(70783/500000)⟩⟩,
   .regular ⟨.polynomial 16,[67, 47, 43, 70, 66, 53, 18],⟨areaIndex (0,3,8),true,(146251/1000000)⟩⟩, .regular ⟨.polynomial 17,[72, 42, 67, 54, 69, 45, 32],⟨areaIndex (2,4,8),true,(36739/200000)⟩⟩,
   .regular ⟨.polynomial 17,[73, 43, 68, 55, 70, 46, 16],⟨areaIndex (0,3,5),true,(79131/250000)⟩⟩, .regular ⟨.polynomial 18,[16, 11, 62, 69, 78, 46, 34],⟨areaIndex (1,4,8),true,(114497/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[58, 6, 48, 50, 57, 41, 22],⟨areaIndex (3,7,8),true,(113209/1000000)⟩⟩, .regular ⟨.polynomial 20,[64, 69, 2, 60, 80, 45, 41],⟨areaIndex (5,7,9),true,(159559/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[75, 9, 52],⟨areaIndex (0,2,8),true,(279837/1000000)⟩⟩, .regular ⟨.polynomial 22,[6, 14, 48],⟨areaIndex (0,3,5),true,(87333/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(87333/250000)⟩, ⟨areaIndex (0,2,8),true,(279837/1000000)⟩, ⟨areaIndex (5,7,9),true,(159559/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(113209/1000000)⟩, ⟨areaIndex (1,4,8),true,(114497/1000000)⟩, ⟨areaIndex (0,3,5),true,(79131/250000)⟩,
   ⟨areaIndex (2,4,8),true,(36739/200000)⟩, ⟨areaIndex (0,3,8),true,(146251/1000000)⟩, ⟨areaIndex (0,3,7),true,(70783/500000)⟩,
   ⟨areaIndex (1,4,7),true,(26923/250000)⟩, ⟨areaIndex (5,7,8),true,(157313/1000000)⟩, ⟨areaIndex (0,7,8),true,(93837/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[70, 66, 19],⟨areaIndex (1,2,3),true,(336827/1000000)⟩⟩, .regular ⟨.polynomial 24,[57, 55, 11],⟨areaIndex (2,5,8),true,(343313/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[58, 55, 4],⟨areaIndex (2,5,9),true,(345559/1000000)⟩⟩, .regular ⟨.polynomial 26,[52, 6, 13],⟨areaIndex (3,5,7),true,(181761/500000)⟩⟩,
   .regular ⟨.polynomial 27,[3],⟨areaIndex (1,2,5),true,(336827/1000000)⟩⟩, .regular ⟨.polynomial 28,[17],⟨areaIndex (0,2,5),true,(150421/500000)⟩⟩,
   .regular ⟨.polynomial 29,[58],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 30,[65],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[51, 71, 80, 90, 83, 76, 58],⟨areaIndex (3,4,7),true,(123767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[49, 62, 81, 86, 21, 67, 55],⟨areaIndex (4,5,7),true,(185037/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[49, 59, 25, 17, 92, 76, 30],⟨areaIndex (1,7,8),true,(109881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[49, 27, 26, 85, 32, 79, 78],⟨areaIndex (1,3,8),true,(13043/50000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(13043/50000)⟩, ⟨areaIndex (1,7,8),true,(109881/1000000)⟩, ⟨areaIndex (4,5,7),true,(185037/500000)⟩,
   ⟨areaIndex (3,4,7),true,(123767/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(150421/500000)⟩, ⟨areaIndex (1,2,5),true,(336827/1000000)⟩, ⟨areaIndex (3,5,7),true,(181761/500000)⟩,
   ⟨areaIndex (2,5,9),true,(345559/1000000)⟩, ⟨areaIndex (2,5,8),true,(343313/1000000)⟩, ⟨areaIndex (1,2,3),true,(336827/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[50, 28, 27, 86, 92, 74, 73],⟨areaIndex (2,3,8),true,(33299/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[51, 29, 28, 87, 21, 4, 9],⟨areaIndex (3,7,8),true,(39459/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[50, 33, 80, 84, 28, 15, 21],⟨areaIndex (0,7,8),true,(32881/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[51, 34, 81, 85, 19, 21, 66],⟨areaIndex (4,7,8),true,(55203/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[51, 34, 25, 86, 81, 75, 66],⟨areaIndex (3,7,9),true,(62651/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[10, 66, 15, 4, 102, 38, 100],⟨areaIndex (0,1,8),true,(28937/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[11, 67, 16, 5, 12, 18],⟨areaIndex (0,5,8),true,(81537/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[12, 68, 17, 6, 12],⟨areaIndex (2,3,8),false,(470687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[13, 69, 18, 7, 82, 46],⟨areaIndex (2,4,8),false,(386187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[14, 70, 19, 8, 14],⟨areaIndex (2,5,8),false,(68451/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[15, 71, 20, 9, 49, 46],⟨areaIndex (2,8,9),false,(55341/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[16, 72, 21, 10, 81, 75],⟨areaIndex (4,5,8),true,(106361/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(106361/1000000)⟩, ⟨areaIndex (2,8,9),false,(55341/125000)⟩, ⟨areaIndex (2,5,8),false,(68451/125000)⟩,
   ⟨areaIndex (2,4,8),false,(386187/1000000)⟩, ⟨areaIndex (2,3,8),false,(470687/1000000)⟩, ⟨areaIndex (0,5,8),true,(81537/500000)⟩,
   ⟨areaIndex (0,1,8),true,(28937/200000)⟩, ⟨areaIndex (3,7,9),true,(62651/500000)⟩, ⟨areaIndex (4,7,8),true,(55203/500000)⟩,
   ⟨areaIndex (0,7,8),true,(32881/250000)⟩, ⟨areaIndex (3,7,8),true,(39459/250000)⟩, ⟨areaIndex (2,3,8),true,(33299/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[50, 14, 80, 42, 103, 18],⟨areaIndex (0,2,7),true,(117489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[3, 35, 79, 81, 20, 94],⟨areaIndex (1,2,7),true,(20917/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[4, 36, 80, 82, 84, 32],⟨areaIndex (2,4,7),true,(74529/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[51, 29, 80, 83, 112, 110, 108],⟨areaIndex (0,1,7),true,(23559/200000)⟩⟩,
   .regular ⟨.polynomial 31,[82, 14],⟨areaIndex (2,3,5),true,(378843/500000)⟩⟩, .regular ⟨.polynomial 32,[83, 13],⟨areaIndex (2,4,5),true,(44391/62500)⟩⟩,
   .regular ⟨.polynomial 33,[2, 102, 93],⟨areaIndex (0,1,9),true,(60759/200000)⟩⟩, .regular ⟨.polynomial 34,[6, 16, 85],⟨areaIndex (0,2,8),true,(342013/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[106, 13, 8],⟨areaIndex (0,4,5),true,(72487/200000)⟩⟩, .regular ⟨.polynomial 36,[7, 22, 87],⟨areaIndex (1,2,8),true,(153733/500000)⟩⟩,
   .regular ⟨.polynomial 37,[100, 97, 17],⟨areaIndex (1,3,9),true,(155651/500000)⟩⟩, .regular ⟨.polynomial 38,[84, 21, 45],⟨areaIndex (3,5,7),true,(408149/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(408149/1000000)⟩, ⟨areaIndex (1,3,9),true,(155651/500000)⟩, ⟨areaIndex (1,2,8),true,(153733/500000)⟩,
   ⟨areaIndex (0,4,5),true,(72487/200000)⟩, ⟨areaIndex (0,2,8),true,(342013/1000000)⟩, ⟨areaIndex (0,1,9),true,(60759/200000)⟩,
   ⟨areaIndex (2,4,5),true,(44391/62500)⟩, ⟨areaIndex (2,3,5),true,(378843/500000)⟩, ⟨areaIndex (0,1,7),true,(23559/200000)⟩,
   ⟨areaIndex (2,4,7),true,(74529/500000)⟩, ⟨areaIndex (1,2,7),true,(20917/200000)⟩, ⟨areaIndex (0,2,7),true,(117489/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 2,[119, 1, 5, 103, 65],⟨areaIndex (0,1,3),true,(50137/200000)⟩⟩, .regular ⟨.polynomial 39,[116, 93, 31, 10, 63],⟨areaIndex (0,2,7),true,(31191/250000)⟩⟩,
   .regular ⟨.polynomial 40,[33, 92, 4, 94, 16],⟨areaIndex (1,2,7),true,(109419/1000000)⟩⟩, .regular ⟨.polynomial 41,[101, 36, 98, 9, 32],⟨areaIndex (2,4,9),true,(129187/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 94, 27, 96, 18],⟨areaIndex (2,3,7),true,(86959/500000)⟩⟩, .regular ⟨.polynomial 5,[11, 95, 47, 97, 19],⟨areaIndex (2,4,7),true,(151819/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[13, 92, 101, 94, 34],⟨areaIndex (3,5,9),true,(258541/1000000)⟩⟩, .regular ⟨.polynomial 43,[122, 94, 117, 105, 22],⟨areaIndex (0,3,4),true,(97391/500000)⟩⟩,
   .regular ⟨.polynomial 44,[38, 20, 11, 42, 70],⟨areaIndex (0,5,8),true,(5737/31250)⟩⟩, .regular ⟨.polynomial 45,[40, 9, 112, 101, 38],⟨areaIndex (1,5,7),true,(111029/500000)⟩⟩,
   .regular ⟨.polynomial 7,[16, 95, 44, 98, 39],⟨areaIndex (4,5,8),true,(27007/250000)⟩⟩, .regular ⟨.polynomial 46,[16, 97, 120, 12, 77],⟨areaIndex (0,3,9),true,(25869/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(25869/125000)⟩, ⟨areaIndex (4,5,8),true,(27007/250000)⟩, ⟨areaIndex (1,5,7),true,(111029/500000)⟩,
   ⟨areaIndex (0,5,8),true,(5737/31250)⟩, ⟨areaIndex (0,3,4),true,(97391/500000)⟩, ⟨areaIndex (3,5,9),true,(258541/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(151819/1000000)⟩, ⟨areaIndex (2,3,7),true,(86959/500000)⟩, ⟨areaIndex (2,4,9),true,(129187/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(109419/1000000)⟩, ⟨areaIndex (0,2,7),true,(31191/250000)⟩, ⟨areaIndex (0,1,3),true,(50137/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 11,[19, 122, 97, 127, 46, 4, 86],⟨areaIndex (2,3,8),true,(282053/1000000)⟩⟩, .regular ⟨.polynomial 11,[20, 123, 98, 128, 47, 5, 29],⟨areaIndex (0,4,5),true,(422363/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[106, 38, 104, 117, 48, 116, 86],⟨areaIndex (5,7,8),true,(89527/500000)⟩⟩, .regular ⟨.polynomial 47,[114, 45, 123, 46, 20, 107, 75],⟨areaIndex (0,1,7),true,(1961/15625)⟩⟩,
   .regular ⟨.polynomial 16,[8, 50, 103, 46, 126, 23, 78],⟨areaIndex (0,3,8),true,(38803/200000)⟩⟩, .regular ⟨.polynomial 48,[36, 47, 125, 24, 5, 109, 77],⟨areaIndex (0,3,7),true,(182627/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[122, 110, 45, 49, 120, 24, 47],⟨areaIndex (1,4,7),true,(27649/200000)⟩⟩, .regular ⟨.polynomial 50,[121, 53, 41, 50, 43, 111, 48],⟨areaIndex (1,7,8),true,(120563/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[135, 105, 130, 27, 24, 108, 95],⟨areaIndex (2,4,8),true,(9897/50000)⟩⟩, .regular ⟨.polynomial 17,[136, 106, 131, 28, 25, 109, 36],⟨areaIndex (0,3,5),true,(423983/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[125, 130, 0, 121, 141, 41, 102],⟨areaIndex (5,7,9),true,(11243/62500)⟩⟩, .regular ⟨.polynomial 51,[7, 131, 122],⟨areaIndex (0,1,9),true,(19469/62500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(19469/62500)⟩, ⟨areaIndex (5,7,9),true,(11243/62500)⟩, ⟨areaIndex (0,3,5),true,(423983/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(9897/50000)⟩, ⟨areaIndex (1,7,8),true,(120563/1000000)⟩, ⟨areaIndex (1,4,7),true,(27649/200000)⟩,
   ⟨areaIndex (0,3,7),true,(182627/1000000)⟩, ⟨areaIndex (0,3,8),true,(38803/200000)⟩, ⟨areaIndex (0,1,7),true,(1961/15625)⟩,
   ⟨areaIndex (5,7,8),true,(89527/500000)⟩, ⟨areaIndex (0,4,5),true,(422363/1000000)⟩, ⟨areaIndex (2,3,8),true,(282053/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 52,[139, 134, 39],⟨areaIndex (0,2,8),true,(14709/40000)⟩⟩, .regular ⟨.polynomial 53,[23, 133, 114],⟨areaIndex (0,2,9),true,(77691/250000)⟩⟩,
   .regular ⟨.polynomial 23,[23, 128, 21],⟨areaIndex (1,2,3),true,(376337/1000000)⟩⟩, .regular ⟨.polynomial 54,[24, 7, 117],⟨areaIndex (1,2,8),true,(161491/500000)⟩⟩,
   .regular ⟨.polynomial 55,[57, 15, 113],⟨areaIndex (2,5,8),false,(531947/1000000)⟩⟩, .regular ⟨.polynomial 24,[121, 119, 14],⟨areaIndex (2,5,8),true,(182527/500000)⟩⟩,
   .regular ⟨.polynomial 25,[122, 119, 7],⟨areaIndex (2,5,9),true,(5717/15625)⟩⟩, .regular ⟨.polynomial 26,[116, 53, 16],⟨areaIndex (3,5,7),true,(42989/100000)⟩⟩,
   .regular ⟨.polynomial 56,[21, 52, 17],⟨areaIndex (4,5,7),true,(24843/62500)⟩⟩, .support 57 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [12, 46] ⟨areaIndex (4,8,9),true,(28069/250000)⟩,
   .regular ⟨.polynomial 27,[7],⟨areaIndex (1,2,5),true,(376337/1000000)⟩⟩, .regular ⟨.polynomial 28,[21],⟨areaIndex (0,2,5),true,(422363/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(422363/1000000)⟩, ⟨areaIndex (1,2,5),true,(376337/1000000)⟩, ⟨areaIndex (4,8,9),true,(28069/250000)⟩,
   ⟨areaIndex (4,5,7),true,(24843/62500)⟩, ⟨areaIndex (3,5,7),true,(42989/100000)⟩, ⟨areaIndex (2,5,9),true,(5717/15625)⟩,
   ⟨areaIndex (2,5,8),true,(182527/500000)⟩, ⟨areaIndex (2,5,8),false,(531947/1000000)⟩, ⟨areaIndex (1,2,8),true,(161491/500000)⟩,
   ⟨areaIndex (1,2,3),true,(376337/1000000)⟩, ⟨areaIndex (0,2,9),true,(77691/250000)⟩, ⟨areaIndex (0,2,8),true,(14709/40000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 30,[42],⟨areaIndex (2,3,4),false,(18109/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[116, 136, 145, 21, 29, 141, 123],⟨areaIndex (3,4,7),true,(65237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[114, 127, 146, 36, 148, 17, 4],⟨areaIndex (4,7,8),true,(14493/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[113, 28, 30, 149, 38, 143, 142],⟨areaIndex (1,3,8),true,(52951/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[114, 29, 31, 150, 24, 21, 30],⟨areaIndex (1,7,8),true,(70781/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[115, 30, 32, 151, 15, 37, 10],⟨areaIndex (2,8,9),true,(23531/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[116, 31, 33, 152, 24, 4, 10],⟨areaIndex (3,7,8),true,(88987/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[115, 38, 145, 40, 61, 18, 26],⟨areaIndex (0,7,8),true,(3673/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[115, 38, 25, 41, 45, 139, 130],⟨areaIndex (3,7,9),true,(8613/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[74, 13, 137, 40, 10, 148],⟨areaIndex (1,5,7),true,(248859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[75, 131, 16, 33, 167, 45, 165],⟨areaIndex (0,1,8),true,(31293/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[76, 132, 17, 34, 119, 117],⟨areaIndex (1,2,8),false,(318059/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(318059/500000)⟩, ⟨areaIndex (0,1,8),true,(31293/200000)⟩, ⟨areaIndex (1,5,7),true,(248859/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(8613/62500)⟩, ⟨areaIndex (0,7,8),true,(3673/20000)⟩, ⟨areaIndex (3,7,8),true,(88987/500000)⟩,
   ⟨areaIndex (2,8,9),true,(23531/125000)⟩, ⟨areaIndex (1,7,8),true,(70781/500000)⟩, ⟨areaIndex (1,3,8),true,(52951/200000)⟩,
   ⟨areaIndex (4,7,8),true,(14493/125000)⟩, ⟨areaIndex (3,4,7),true,(65237/500000)⟩, ⟨areaIndex (2,3,4),false,(18109/62500)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[77, 133, 18, 35, 13, 151],⟨areaIndex (1,5,8),true,(315271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[78, 134, 19, 36, 78],⟨areaIndex (2,3,8),false,(224473/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[79, 135, 20, 37, 148, 112],⟨areaIndex (2,4,8),false,(362217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[80, 136, 21, 38, 57, 139],⟨areaIndex (4,5,8),true,(110257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[114, 19, 144, 46, 167, 16],⟨areaIndex (0,2,7),true,(147391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[115, 20, 145, 47, 113, 135],⟨areaIndex (5,7,9),false,(116047/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[116, 2, 24, 33, 18, 40],⟨areaIndex (0,5,8),true,(235607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[26, 40, 145, 147, 20, 27],⟨areaIndex (1,2,7),true,(122261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[27, 41, 146, 148, 62, 35],⟨areaIndex (2,4,7),true,(158779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[28, 42, 147, 149, 26, 15],⟨areaIndex (2,7,9),true,(96879/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[148, 15],⟨areaIndex (2,3,5),true,(24307/31250)⟩⟩, .regular ⟨.polynomial 32,[149, 20],⟨areaIndex (2,4,5),true,(357897/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(357897/500000)⟩, ⟨areaIndex (2,3,5),true,(24307/31250)⟩, ⟨areaIndex (2,7,9),true,(96879/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(158779/1000000)⟩, ⟨areaIndex (1,2,7),true,(122261/1000000)⟩, ⟨areaIndex (0,5,8),true,(235607/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(116047/250000)⟩, ⟨areaIndex (0,2,7),true,(147391/1000000)⟩, ⟨areaIndex (4,5,8),true,(110257/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(362217/1000000)⟩, ⟨areaIndex (2,3,8),false,(224473/500000)⟩, ⟨areaIndex (1,5,8),true,(315271/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 34,[7, 16, 150],⟨areaIndex (0,2,8),true,(424041/1000000)⟩⟩, .regular ⟨.polynomial 58,[44, 6, 146],⟨areaIndex (0,3,5),true,(261311/500000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 21, 152],⟨areaIndex (1,2,8),true,(356823/1000000)⟩⟩, .regular ⟨.polynomial 37,[165, 162, 18],⟨areaIndex (1,3,9),true,(10119/31250)⟩⟩,
   .regular ⟨.polynomial 59,[18, 163, 41],⟨areaIndex (1,5,9),true,(521747/1000000)⟩⟩, .regular ⟨.polynomial 60,[157, 7, 42],⟨areaIndex (2,5,9),true,(369767/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[151, 23, 51],⟨areaIndex (3,5,7),true,(112507/250000)⟩⟩, .regular ⟨.polynomial 2,[186, 3, 43, 170, 132],⟨areaIndex (0,1,3),true,(128749/500000)⟩⟩,
   .regular ⟨.polynomial 39,[183, 160, 32, 11, 130],⟨areaIndex (0,2,7),true,(150841/1000000)⟩⟩, .regular ⟨.polynomial 40,[34, 159, 6, 161, 40],⟨areaIndex (1,2,7),true,(128177/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[168, 4, 165, 10, 99],⟨areaIndex (2,4,9),true,(133703/1000000)⟩⟩, .regular ⟨.polynomial 4,[12, 161, 58, 163, 42],⟨areaIndex (2,3,7),true,(185297/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(185297/1000000)⟩, ⟨areaIndex (2,4,9),true,(133703/1000000)⟩, ⟨areaIndex (1,2,7),true,(128177/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(150841/1000000)⟩, ⟨areaIndex (0,1,3),true,(128749/500000)⟩, ⟨areaIndex (3,5,7),true,(112507/250000)⟩,
   ⟨areaIndex (2,5,9),true,(369767/1000000)⟩, ⟨areaIndex (1,5,9),true,(521747/1000000)⟩, ⟨areaIndex (1,3,9),true,(10119/31250)⟩,
   ⟨areaIndex (1,2,8),true,(356823/1000000)⟩, ⟨areaIndex (0,3,5),true,(261311/500000)⟩, ⟨areaIndex (0,2,8),true,(424041/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 5,[12, 162, 51, 164, 43],⟨areaIndex (2,4,7),true,(159747/1000000)⟩⟩, .regular ⟨.polynomial 61,[165, 31, 7, 163, 44],⟨areaIndex (2,7,9),true,(97557/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[6, 67, 12, 10, 143],⟨areaIndex (0,3,9),true,(119147/500000)⟩⟩, .regular ⟨.polynomial 42,[16, 161, 170, 163, 38],⟨areaIndex (3,5,9),true,(27951/100000)⟩⟩,
   .regular ⟨.polynomial 43,[191, 163, 186, 174, 25],⟨areaIndex (0,3,4),true,(25959/125000)⟩⟩, .regular ⟨.polynomial 63,[41, 10, 15, 169, 106],⟨areaIndex (0,5,7),true,(16447/62500)⟩⟩,
   .regular ⟨.polynomial 64,[42, 163, 16, 48, 107],⟨areaIndex (0,5,8),true,(126827/500000)⟩⟩, .regular ⟨.polynomial 45,[44, 12, 182, 171, 108],⟨areaIndex (1,5,7),true,(128607/500000)⟩⟩,
   .regular ⟨.polynomial 65,[59, 165, 50, 167, 30],⟨areaIndex (4,5,8),true,(933/8000)⟩⟩, .regular ⟨.polynomial 11,[22, 191, 166, 196, 51, 4, 31],⟨areaIndex (0,4,5),true,(233451/500000)⟩⟩,
   .regular ⟨.polynomial 66,[23, 190, 6, 13, 177, 4, 142],⟨areaIndex (0,3,7),true,(49801/250000)⟩⟩, .regular ⟨.polynomial 13,[175, 43, 173, 186, 53, 185, 155],⟨areaIndex (5,7,8),true,(11413/62500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(11413/62500)⟩, ⟨areaIndex (0,3,7),true,(49801/250000)⟩, ⟨areaIndex (0,4,5),true,(233451/500000)⟩,
   ⟨areaIndex (4,5,8),true,(933/8000)⟩, ⟨areaIndex (1,5,7),true,(128607/500000)⟩, ⟨areaIndex (0,5,8),true,(126827/500000)⟩,
   ⟨areaIndex (0,5,7),true,(16447/62500)⟩, ⟨areaIndex (0,3,4),true,(25959/125000)⟩, ⟨areaIndex (3,5,9),true,(27951/100000)⟩,
   ⟨areaIndex (0,3,9),true,(119147/500000)⟩, ⟨areaIndex (2,7,9),true,(97557/1000000)⟩, ⟨areaIndex (2,4,7),true,(159747/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 47,[183, 48, 192, 49, 60, 176, 144],⟨areaIndex (0,1,7),true,(73999/500000)⟩⟩, .regular ⟨.polynomial 16,[8, 55, 172, 49, 195, 26, 147],⟨areaIndex (0,3,8),true,(219969/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[3, 56, 43, 50, 0, 178, 115],⟨areaIndex (0,7,8),true,(23201/125000)⟩⟩, .regular ⟨.polynomial 48,[42, 51, 195, 28, 12, 179, 147],⟨areaIndex (0,3,7),true,(218887/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[192, 180, 50, 53, 190, 28, 117],⟨areaIndex (1,4,7),true,(146987/1000000)⟩⟩, .regular ⟨.polynomial 17,[204, 174, 199, 30, 28, 177, 164],⟨areaIndex (2,4,8),true,(104713/500000)⟩⟩,
   .regular ⟨.polynomial 18,[22, 9, 193, 200, 209, 177, 165],⟨areaIndex (1,4,8),true,(62023/500000)⟩⟩, .regular ⟨.polynomial 68,[15, 0, 26, 178, 27, 10, 160],⟨areaIndex (4,8,9),true,(30559/250000)⟩⟩,
   .regular ⟨.polynomial 20,[195, 200, 30, 191, 211, 47, 38],⟨areaIndex (0,1,3),true,(54009/200000)⟩⟩, .regular ⟨.polynomial 69,[34, 201, 31, 19, 57, 48, 171],⟨areaIndex (5,7,9),true,(26989/125000)⟩⟩,
   .regular ⟨.polynomial 70,[192, 0, 182, 20, 34, 49, 123],⟨areaIndex (4,7,9),true,(76987/500000)⟩⟩, .regular ⟨.polynomial 51,[10, 203, 194],⟨areaIndex (0,1,9),true,(166999/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(166999/500000)⟩, ⟨areaIndex (4,7,9),true,(76987/500000)⟩, ⟨areaIndex (5,7,9),true,(26989/125000)⟩,
   ⟨areaIndex (0,1,3),true,(54009/200000)⟩, ⟨areaIndex (4,8,9),true,(30559/250000)⟩, ⟨areaIndex (1,4,8),true,(62023/500000)⟩,
   ⟨areaIndex (2,4,8),true,(104713/500000)⟩, ⟨areaIndex (1,4,7),true,(146987/1000000)⟩, ⟨areaIndex (0,3,7),true,(218887/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(23201/125000)⟩, ⟨areaIndex (0,3,8),true,(219969/1000000)⟩, ⟨areaIndex (0,1,7),true,(73999/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 71,[27, 8, 24],⟨areaIndex (0,2,3),true,(22201/40000)⟩⟩, .regular ⟨.polynomial 21,[28, 10, 187],⟨areaIndex (0,2,8),true,(429449/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[29, 206, 24],⟨areaIndex (0,2,9),true,(170699/500000)⟩⟩, .regular ⟨.polynomial 22,[13, 20, 184],⟨areaIndex (0,3,5),true,(566623/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[30, 202, 28],⟨areaIndex (1,2,3),true,(203237/500000)⟩⟩, .regular ⟨.polynomial 54,[31, 60, 191],⟨areaIndex (1,2,8),true,(362739/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[13, 201, 7],⟨areaIndex (1,4,9),true,(393961/1000000)⟩⟩, .regular ⟨.polynomial 24,[195, 193, 19],⟨areaIndex (2,5,8),true,(11519/31250)⟩⟩,
   .regular ⟨.polynomial 25,[196, 30, 10],⟨areaIndex (2,5,9),true,(406469/1000000)⟩⟩, .regular ⟨.polynomial 26,[190, 62, 21],⟨areaIndex (3,5,7),true,(226791/500000)⟩⟩,
   .regular ⟨.polynomial 27,[5],⟨areaIndex (1,2,5),true,(203237/500000)⟩⟩, .regular ⟨.polynomial 28,[25],⟨areaIndex (0,2,5),true,(233451/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(233451/500000)⟩, ⟨areaIndex (1,2,5),true,(203237/500000)⟩, ⟨areaIndex (3,5,7),true,(226791/500000)⟩,
   ⟨areaIndex (2,5,9),true,(406469/1000000)⟩, ⟨areaIndex (2,5,8),true,(11519/31250)⟩, ⟨areaIndex (1,4,9),true,(393961/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(362739/1000000)⟩, ⟨areaIndex (1,2,3),true,(203237/500000)⟩, ⟨areaIndex (0,3,5),true,(566623/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(170699/500000)⟩, ⟨areaIndex (0,2,8),true,(429449/1000000)⟩, ⟨areaIndex (0,2,3),true,(22201/40000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 30,[48],⟨areaIndex (2,3,4),false,(142103/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[188, 208, 217, 24, 32, 213, 195],⟨areaIndex (3,4,7),true,(132907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[188, 38, 22, 41, 220, 20, 197],⟨areaIndex (4,7,8),true,(123311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[186, 196, 32, 25, 3, 140],⟨areaIndex (2,5,8),false,(511349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[187, 197, 33, 26, 13, 207, 7],⟨areaIndex (2,8,9),true,(204283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[188, 198, 34, 27, 221, 68, 19],⟨areaIndex (7,8,9),true,(4357/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[188, 33, 35, 224, 29, 25, 34],⟨areaIndex (1,7,8),true,(80849/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[189, 34, 36, 225, 18, 213, 56],⟨areaIndex (2,3,8),true,(149201/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[190, 35, 37, 226, 28, 6, 10],⟨areaIndex (3,7,8),true,(37889/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[189, 45, 219, 47, 70, 19, 31],⟨areaIndex (0,7,8),true,(206441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[189, 45, 29, 48, 54, 213, 204],⟨areaIndex (3,7,9),true,(142849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,9, true⟩,[71, 209, 4, 49, 16, 48, 27],⟨areaIndex (4,7,9),true,(41219/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(41219/250000)⟩, ⟨areaIndex (3,7,9),true,(142849/1000000)⟩, ⟨areaIndex (0,7,8),true,(206441/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(37889/200000)⟩, ⟨areaIndex (2,3,8),true,(149201/500000)⟩, ⟨areaIndex (1,7,8),true,(80849/500000)⟩,
   ⟨areaIndex (7,8,9),true,(4357/31250)⟩, ⟨areaIndex (2,8,9),true,(204283/1000000)⟩, ⟨areaIndex (2,5,8),false,(511349/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(123311/1000000)⟩, ⟨areaIndex (3,4,7),true,(132907/1000000)⟩, ⟨areaIndex (2,3,4),false,(142103/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[187, 39, 71, 29, 56, 206, 44],⟨areaIndex (3,8,9),true,(151743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[150, 15, 213, 49, 14, 224],⟨areaIndex (1,5,7),true,(1711/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[151, 16, 214, 50, 182, 46],⟨areaIndex (5,7,9),false,(454919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[152, 208, 19, 7, 244, 30, 242],⟨areaIndex (0,1,8),true,(164951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[153, 209, 20, 8, 16, 24],⟨areaIndex (0,5,8),true,(278151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[154, 210, 21, 9, 197, 195],⟨areaIndex (1,2,8),false,(79481/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[155, 211, 22, 10, 25, 195],⟨areaIndex (1,3,8),false,(444249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[156, 212, 23, 11, 20, 230],⟨areaIndex (1,5,8),true,(64211/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[157, 213, 24, 12, 157],⟨areaIndex (2,3,8),false,(27837/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[158, 214, 25, 13, 227, 191],⟨areaIndex (2,4,8),false,(179149/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[18, 46, 220, 222, 22, 32],⟨areaIndex (0,2,7),true,(163021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[19, 47, 221, 223, 24, 29],⟨areaIndex (1,2,7),true,(69949/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(69949/500000)⟩, ⟨areaIndex (0,2,7),true,(163021/1000000)⟩, ⟨areaIndex (2,4,8),false,(179149/500000)⟩,
   ⟨areaIndex (2,3,8),false,(27837/62500)⟩, ⟨areaIndex (1,5,8),true,(64211/200000)⟩, ⟨areaIndex (1,3,8),false,(444249/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(79481/125000)⟩, ⟨areaIndex (0,5,8),true,(278151/1000000)⟩, ⟨areaIndex (0,1,8),true,(164951/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(454919/1000000)⟩, ⟨areaIndex (1,5,7),true,(1711/6250)⟩, ⟨areaIndex (3,8,9),true,(151743/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[20, 48, 222, 224, 73, 16],⟨areaIndex (2,3,7),true,(39147/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[21, 49, 223, 225, 28, 20],⟨areaIndex (2,7,9),true,(55539/500000)⟩⟩,
   .regular ⟨.polynomial 31,[224, 17],⟨areaIndex (2,3,5),true,(157859/200000)⟩⟩, .regular ⟨.polynomial 32,[225, 24],⟨areaIndex (2,4,5),true,(723161/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[5, 48, 3],⟨areaIndex (0,2,3),true,(577643/1000000)⟩⟩, .regular ⟨.polynomial 34,[6, 19, 227],⟨areaIndex (0,2,8),true,(231231/500000)⟩⟩,
   .regular ⟨.polynomial 74,[7, 246, 4],⟨areaIndex (0,2,9),true,(367099/1000000)⟩⟩, .regular ⟨.polynomial 58,[53, 14, 224],⟨areaIndex (0,3,5),true,(7389/12500)⟩⟩,
   .regular ⟨.polynomial 35,[250, 15, 59],⟨areaIndex (0,4,5),true,(15243/31250)⟩⟩, .regular ⟨.polynomial 36,[9, 26, 231],⟨areaIndex (1,2,8),true,(98649/250000)⟩⟩,
   .regular ⟨.polynomial 37,[244, 241, 23],⟨areaIndex (1,3,9),true,(328849/1000000)⟩⟩, .regular ⟨.polynomial 75,[52, 15, 62],⟨areaIndex (1,4,5),true,(280863/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(280863/500000)⟩, ⟨areaIndex (1,3,9),true,(328849/1000000)⟩, ⟨areaIndex (1,2,8),true,(98649/250000)⟩,
   ⟨areaIndex (0,4,5),true,(15243/31250)⟩, ⟨areaIndex (0,3,5),true,(7389/12500)⟩, ⟨areaIndex (0,2,9),true,(367099/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(231231/500000)⟩, ⟨areaIndex (0,2,3),true,(577643/1000000)⟩, ⟨areaIndex (2,4,5),true,(723161/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(157859/200000)⟩, ⟨areaIndex (2,7,9),true,(55539/500000)⟩, ⟨areaIndex (2,3,7),true,(39147/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 59,[22, 243, 50],⟨areaIndex (1,5,9),true,(36417/62500)⟩⟩, .regular ⟨.polynomial 76,[30, 244, 31],⟨areaIndex (1,8,9),true,(197061/500000)⟩⟩,
   .regular ⟨.polynomial 60,[238, 12, 52],⟨areaIndex (2,5,9),true,(41999/100000)⟩⟩, .regular ⟨.polynomial 77,[39, 256, 8, 6, 224],⟨areaIndex (0,5,9),true,(214067/500000)⟩⟩,
   .regular ⟨.polynomial 2,[267, 5, 52, 251, 213],⟨areaIndex (0,1,3),true,(137147/500000)⟩⟩, .regular ⟨.polynomial 78,[41, 239, 11, 241, 37],⟨areaIndex (0,2,7),true,(6761/40000)⟩⟩,
   .regular ⟨.polynomial 40,[43, 240, 8, 242, 38],⟨areaIndex (1,2,7),true,(36423/250000)⟩⟩, .regular ⟨.polynomial 41,[249, 4, 246, 15, 180],⟨areaIndex (2,4,9),true,(142649/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[17, 242, 36, 244, 40],⟨areaIndex (2,3,7),true,(197821/1000000)⟩⟩, .regular ⟨.polynomial 5,[17, 243, 63, 245, 41],⟨areaIndex (2,4,7),true,(169611/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[246, 41, 7, 244, 42],⟨areaIndex (2,7,9),true,(113537/1000000)⟩⟩, .regular ⟨.polynomial 62,[6, 79, 15, 12, 224],⟨areaIndex (0,3,9),true,(273921/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(273921/1000000)⟩, ⟨areaIndex (2,7,9),true,(113537/1000000)⟩, ⟨areaIndex (2,4,7),true,(169611/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(197821/1000000)⟩, ⟨areaIndex (2,4,9),true,(142649/1000000)⟩, ⟨areaIndex (1,2,7),true,(36423/250000)⟩,
   ⟨areaIndex (0,2,7),true,(6761/40000)⟩, ⟨areaIndex (0,1,3),true,(137147/500000)⟩, ⟨areaIndex (0,5,9),true,(214067/500000)⟩,
   ⟨areaIndex (2,5,9),true,(41999/100000)⟩, ⟨areaIndex (1,8,9),true,(197061/500000)⟩, ⟨areaIndex (1,5,9),true,(36417/62500)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 42,[21, 242, 251, 244, 47],⟨areaIndex (3,5,9),true,(288711/1000000)⟩⟩, .regular ⟨.polynomial 43,[272, 244, 267, 255, 27],⟨areaIndex (0,3,4),true,(209943/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[50, 243, 18, 54, 187],⟨areaIndex (0,5,8),true,(288107/1000000)⟩⟩, .regular ⟨.polynomial 79,[68, 38, 13, 246, 32],⟨areaIndex (4,8,9),true,(31219/250000)⟩⟩,
   .regular ⟨.polynomial 65,[70, 245, 56, 247, 31],⟨areaIndex (4,5,8),true,(15087/125000)⟩⟩, .regular ⟨.polynomial 80,[4, 23, 14, 75, 256, 2, 190],⟨areaIndex (0,8,9),true,(278607/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[254, 0, 252, 14, 58, 270, 238],⟨areaIndex (5,7,8),true,(188631/1000000)⟩⟩, .regular ⟨.polynomial 82,[28, 78, 23, 12, 55, 265, 241],⟨areaIndex (1,5,7),true,(293021/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[263, 56, 272, 57, 68, 256, 224],⟨areaIndex (0,1,7),true,(160951/1000000)⟩⟩, .regular ⟨.polynomial 16,[7, 61, 252, 57, 275, 30, 227],⟨areaIndex (0,3,8),true,(227931/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[78, 62, 49, 58, 0, 258, 195],⟨areaIndex (0,7,8),true,(209849/1000000)⟩⟩, .regular ⟨.polynomial 48,[48, 59, 275, 32, 11, 259, 227],⟨areaIndex (0,3,7),true,(118669/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(118669/500000)⟩, ⟨areaIndex (0,7,8),true,(209849/1000000)⟩, ⟨areaIndex (0,3,8),true,(227931/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(160951/1000000)⟩, ⟨areaIndex (1,5,7),true,(293021/1000000)⟩, ⟨areaIndex (5,7,8),true,(188631/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(278607/1000000)⟩, ⟨areaIndex (4,5,8),true,(15087/125000)⟩, ⟨areaIndex (4,8,9),true,(31219/250000)⟩,
   ⟨areaIndex (0,5,8),true,(288107/1000000)⟩, ⟨areaIndex (0,3,4),true,(209943/1000000)⟩, ⟨areaIndex (3,5,9),true,(288711/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 49,[272, 260, 58, 61, 270, 32, 197],⟨areaIndex (1,4,7),true,(9573/62500)⟩⟩, .regular ⟨.polynomial 83,[288, 9, 24, 279, 73, 8, 242],⟨areaIndex (1,4,8),true,(3207/25000)⟩⟩,
   .regular ⟨.polynomial 84,[33, 9, 35, 280, 62, 257, 245],⟨areaIndex (2,4,8),true,(225513/1000000)⟩⟩, .regular ⟨.polynomial 68,[14, 1, 26, 258, 28, 10, 240],⟨areaIndex (4,8,9),true,(66149/500000)⟩⟩,
   .regular ⟨.polynomial 20,[275, 280, 32, 271, 291, 53, 49],⟨areaIndex (0,1,3),true,(290581/1000000)⟩⟩, .regular ⟨.polynomial 85,[29, 281, 32, 272, 292, 53, 50],⟨areaIndex (0,1,4),true,(248257/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[39, 282, 34, 19, 66, 55, 252],⟨areaIndex (5,7,9),true,(3851/15625)⟩⟩, .regular ⟨.polynomial 70,[273, 0, 263, 20, 39, 56, 204],⟨areaIndex (4,7,9),true,(82867/500000)⟩⟩,
   .regular ⟨.polynomial 51,[11, 284, 275],⟨areaIndex (0,1,9),true,(346951/1000000)⟩⟩, .regular ⟨.polynomial 71,[27, 9, 24],⟨areaIndex (0,2,3),true,(75523/125000)⟩⟩,
   .regular ⟨.polynomial 21,[28, 11, 268],⟨areaIndex (0,2,8),true,(235937/500000)⟩⟩, .regular ⟨.polynomial 53,[29, 287, 24],⟨areaIndex (0,2,9),true,(187781/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(187781/500000)⟩, ⟨areaIndex (0,2,8),true,(235937/500000)⟩, ⟨areaIndex (0,2,3),true,(75523/125000)⟩,
   ⟨areaIndex (0,1,9),true,(346951/1000000)⟩, ⟨areaIndex (4,7,9),true,(82867/500000)⟩, ⟨areaIndex (5,7,9),true,(3851/15625)⟩,
   ⟨areaIndex (0,1,4),true,(248257/1000000)⟩, ⟨areaIndex (0,1,3),true,(290581/1000000)⟩, ⟨areaIndex (4,8,9),true,(66149/500000)⟩,
   ⟨areaIndex (2,4,8),true,(225513/1000000)⟩, ⟨areaIndex (1,4,8),true,(3207/25000)⟩, ⟨areaIndex (1,4,7),true,(9573/62500)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 22,[14, 21, 265],⟨areaIndex (0,3,5),true,(304519/500000)⟩⟩, .regular ⟨.polynomial 86,[291, 22, 20],⟨areaIndex (0,4,5),true,(501803/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[31, 284, 29],⟨areaIndex (1,2,3),true,(436513/1000000)⟩⟩, .regular ⟨.polynomial 54,[32, 68, 273],⟨areaIndex (1,2,8),true,(40039/100000)⟩⟩,
   .regular ⟨.polynomial 72,[15, 283, 8],⟨areaIndex (1,4,9),true,(205951/500000)⟩⟩, .regular ⟨.polynomial 24,[277, 275, 22],⟨areaIndex (2,5,8),true,(374631/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[278, 31, 11],⟨areaIndex (2,5,9),true,(453001/1000000)⟩⟩, .regular ⟨.polynomial 26,[272, 70, 24],⟨areaIndex (3,5,7),true,(117769/250000)⟩⟩,
   .regular ⟨.polynomial 27,[5],⟨areaIndex (1,2,5),true,(436513/1000000)⟩⟩, .regular ⟨.polynomial 28,[7],⟨areaIndex (0,2,5),true,(501803/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[54],⟨areaIndex (2,3,4),false,(276839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[270, 290, 299, 26, 33, 295, 277],⟨areaIndex (3,4,7),true,(16667/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(16667/125000)⟩, ⟨areaIndex (2,3,4),false,(276839/1000000)⟩, ⟨areaIndex (0,2,5),true,(501803/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(436513/1000000)⟩, ⟨areaIndex (3,5,7),true,(117769/250000)⟩, ⟨areaIndex (2,5,9),true,(453001/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(374631/1000000)⟩, ⟨areaIndex (1,4,9),true,(205951/500000)⟩, ⟨areaIndex (1,2,8),true,(40039/100000)⟩,
   ⟨areaIndex (1,2,3),true,(436513/1000000)⟩, ⟨areaIndex (0,4,5),true,(501803/1000000)⟩, ⟨areaIndex (0,3,5),true,(304519/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[270, 39, 24, 42, 302, 21, 279],⟨areaIndex (4,7,8),true,(130407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[268, 278, 34, 27, 3, 222],⟨areaIndex (2,5,8),false,(99739/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[269, 279, 35, 28, 14, 289, 7],⟨areaIndex (2,8,9),true,(223963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[269, 34, 36, 305, 30, 26, 31],⟨areaIndex (1,7,8),true,(172953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[270, 35, 37, 306, 18, 294, 61],⟨areaIndex (2,3,8),true,(62137/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[271, 36, 38, 307, 29, 5, 9],⟨areaIndex (3,7,8),true,(48927/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[270, 45, 300, 47, 24, 313, 40],⟨areaIndex (0,4,7),true,(141879/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[271, 46, 301, 48, 75, 20, 33],⟨areaIndex (0,7,8),true,(27647/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[271, 46, 31, 49, 57, 295, 286],⟨areaIndex (3,7,9),true,(147083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,9, true⟩,[75, 291, 5, 50, 16, 49, 29],⟨areaIndex (4,7,9),true,(22001/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[231, 14, 294, 49, 262, 45],⟨areaIndex (5,7,9),false,(444343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[232, 288, 17, 6, 324, 30, 322],⟨areaIndex (0,1,8),true,(174609/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(174609/1000000)⟩, ⟨areaIndex (5,7,9),false,(444343/1000000)⟩, ⟨areaIndex (4,7,9),true,(22001/125000)⟩,
   ⟨areaIndex (3,7,9),true,(147083/1000000)⟩, ⟨areaIndex (0,7,8),true,(27647/125000)⟩, ⟨areaIndex (0,4,7),true,(141879/500000)⟩,
   ⟨areaIndex (3,7,8),true,(48927/250000)⟩, ⟨areaIndex (2,3,8),true,(62137/200000)⟩, ⟨areaIndex (1,7,8),true,(172953/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(223963/1000000)⟩, ⟨areaIndex (2,5,8),false,(99739/200000)⟩, ⟨areaIndex (4,7,8),true,(130407/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[233, 289, 18, 7, 14, 23],⟨areaIndex (0,5,8),true,(75753/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[234, 290, 19, 8, 16, 308],⟨areaIndex (1,5,8),true,(3287/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[235, 291, 20, 9, 235],⟨areaIndex (2,3,8),false,(439369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[236, 292, 21, 10, 305, 269],⟨areaIndex (2,4,8),false,(175829/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[14, 45, 298, 300, 18, 29],⟨areaIndex (0,2,7),true,(181577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,3, false⟩,[15, 46, 299, 301, 287, 28, 43],⟨areaIndex (0,3,7),false,(23193/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[16, 47, 300, 302, 21, 26],⟨areaIndex (1,2,7),true,(156071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[17, 48, 301, 303, 76, 14],⟨areaIndex (2,3,7),true,(205131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[18, 49, 302, 304, 25, 17],⟨areaIndex (2,7,9),true,(31561/250000)⟩⟩, .regular ⟨.polynomial 31,[303, 15],⟨areaIndex (2,3,5),true,(397779/500000)⟩⟩,
   .regular ⟨.polynomial 32,[304, 21],⟨areaIndex (2,4,5),true,(730257/1000000)⟩⟩, .regular ⟨.polynomial 73,[6, 47, 3],⟨areaIndex (0,2,3),true,(312023/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(312023/500000)⟩, ⟨areaIndex (2,4,5),true,(730257/1000000)⟩, ⟨areaIndex (2,3,5),true,(397779/500000)⟩,
   ⟨areaIndex (2,7,9),true,(31561/250000)⟩, ⟨areaIndex (2,3,7),true,(205131/1000000)⟩, ⟨areaIndex (1,2,7),true,(156071/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(23193/62500)⟩, ⟨areaIndex (0,2,7),true,(181577/1000000)⟩, ⟨areaIndex (2,4,8),false,(175829/500000)⟩,
   ⟨areaIndex (2,3,8),false,(439369/1000000)⟩, ⟨areaIndex (1,5,8),true,(3287/10000)⟩, ⟨areaIndex (0,5,8),true,(75753/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 34,[7, 16, 306],⟨areaIndex (0,2,8),true,(495753/1000000)⟩⟩, .regular ⟨.polynomial 58,[51, 12, 302],⟨areaIndex (0,3,5),true,(623943/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[328, 13, 57],⟨areaIndex (0,4,5),true,(129177/250000)⟩⟩, .regular ⟨.polynomial 36,[8, 23, 309],⟨areaIndex (1,2,8),true,(52753/125000)⟩⟩,
   .regular ⟨.polynomial 37,[322, 319, 19],⟨areaIndex (1,3,9),true,(333083/1000000)⟩⟩, .regular ⟨.polynomial 75,[51, 15, 60],⟨areaIndex (1,4,5),true,(144419/250000)⟩⟩,
   .regular ⟨.polynomial 60,[314, 9, 47],⟨areaIndex (2,5,9),true,(116427/250000)⟩⟩, .regular ⟨.polynomial 87,[342, 67, 46, 5, 296],⟨areaIndex (0,1,3),true,(146247/500000)⟩⟩,
   .regular ⟨.polynomial 78,[34, 314, 7, 316, 30],⟨areaIndex (0,2,7),true,(18603/100000)⟩⟩, .regular ⟨.polynomial 40,[36, 315, 5, 317, 31],⟨areaIndex (1,2,7),true,(32021/200000)⟩⟩,
   .regular ⟨.polynomial 4,[12, 316, 29, 318, 32],⟨areaIndex (2,3,7),true,(206299/1000000)⟩⟩, .regular ⟨.polynomial 5,[12, 317, 56, 319, 33],⟨areaIndex (2,4,7),true,(89119/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(89119/500000)⟩, ⟨areaIndex (2,3,7),true,(206299/1000000)⟩, ⟨areaIndex (1,2,7),true,(32021/200000)⟩,
   ⟨areaIndex (0,2,7),true,(18603/100000)⟩, ⟨areaIndex (0,1,3),true,(146247/500000)⟩, ⟨areaIndex (2,5,9),true,(116427/250000)⟩,
   ⟨areaIndex (1,4,5),true,(144419/250000)⟩, ⟨areaIndex (1,3,9),true,(333083/1000000)⟩, ⟨areaIndex (1,2,8),true,(52753/125000)⟩,
   ⟨areaIndex (0,4,5),true,(129177/250000)⟩, ⟨areaIndex (0,3,5),true,(623943/1000000)⟩, ⟨areaIndex (0,2,8),true,(495753/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 61,[320, 33, 5, 318, 34],⟨areaIndex (2,7,9),true,(64307/500000)⟩⟩, .regular ⟨.polynomial 62,[5, 72, 11, 8, 298],⟨areaIndex (0,3,9),true,(295359/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[16, 316, 325, 318, 39],⟨areaIndex (3,5,9),true,(149249/500000)⟩⟩, .regular ⟨.polynomial 43,[346, 318, 341, 329, 23],⟨areaIndex (0,3,4),true,(213907/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[42, 317, 14, 46, 261],⟨areaIndex (0,5,8),true,(19323/62500)⟩⟩, .regular ⟨.polynomial 88,[43, 2, 15, 10, 262],⟨areaIndex (0,5,9),true,(97103/200000)⟩⟩,
   .regular ⟨.polynomial 65,[63, 319, 48, 321, 27],⟨areaIndex (4,5,8),true,(12703/100000)⟩⟩, .regular ⟨.polynomial 89,[333, 343, 321, 10, 330, 36, 25],⟨areaIndex (2,4,9),true,(154809/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[5, 19, 13, 70, 331, 3, 265],⟨areaIndex (0,8,9),true,(19493/62500)⟩⟩, .regular ⟨.polynomial 81,[329, 0, 327, 3, 51, 345, 313],⟨areaIndex (5,7,8),true,(205591/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[337, 48, 346, 49, 61, 330, 298],⟨areaIndex (0,1,7),true,(34267/200000)⟩⟩, .regular ⟨.polynomial 16,[7, 53, 326, 49, 349, 25, 301],⟨areaIndex (0,3,8),true,(4713/20000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(4713/20000)⟩, ⟨areaIndex (0,1,7),true,(34267/200000)⟩, ⟨areaIndex (5,7,8),true,(205591/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(19493/62500)⟩, ⟨areaIndex (2,4,9),true,(154809/1000000)⟩, ⟨areaIndex (4,5,8),true,(12703/100000)⟩,
   ⟨areaIndex (0,5,9),true,(97103/200000)⟩, ⟨areaIndex (0,5,8),true,(19323/62500)⟩, ⟨areaIndex (0,3,4),true,(213907/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(149249/500000)⟩, ⟨areaIndex (0,3,9),true,(295359/1000000)⟩, ⟨areaIndex (2,7,9),true,(64307/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 67,[72, 54, 42, 50, 0, 332, 269],⟨areaIndex (0,7,8),true,(23047/100000)⟩⟩, .regular ⟨.polynomial 48,[40, 51, 349, 27, 11, 333, 301],⟨areaIndex (0,3,7),true,(125611/500000)⟩⟩,
   .regular ⟨.polynomial 49,[346, 334, 50, 53, 344, 27, 271],⟨areaIndex (1,4,7),true,(19813/125000)⟩⟩, .regular ⟨.polynomial 84,[27, 8, 29, 353, 53, 330, 318],⟨areaIndex (2,4,8),true,(24169/100000)⟩⟩,
   .regular ⟨.polynomial 85,[22, 352, 25, 343, 363, 42, 41],⟨areaIndex (0,1,4),true,(26589/100000)⟩⟩, .regular ⟨.polynomial 69,[31, 353, 27, 16, 55, 44, 323],⟨areaIndex (5,7,9),true,(67809/250000)⟩⟩,
   .regular ⟨.polynomial 71,[21, 4, 19],⟨areaIndex (0,2,3),true,(643551/1000000)⟩⟩, .regular ⟨.polynomial 21,[22, 6, 337],⟨areaIndex (0,2,8),true,(1019/2000)⟩⟩,
   .regular ⟨.polynomial 53,[23, 356, 19],⟨areaIndex (0,2,9),true,(101911/250000)⟩⟩, .regular ⟨.polynomial 22,[9, 16, 334],⟨areaIndex (0,3,5),true,(318909/500000)⟩⟩,
   .regular ⟨.polynomial 86,[360, 17, 15],⟨areaIndex (0,4,5),true,(264599/500000)⟩⟩, .regular ⟨.polynomial 90,[7, 65, 16],⟨areaIndex (2,4,5),true,(743351/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(743351/1000000)⟩, ⟨areaIndex (0,4,5),true,(264599/500000)⟩, ⟨areaIndex (0,3,5),true,(318909/500000)⟩,
   ⟨areaIndex (0,2,9),true,(101911/250000)⟩, ⟨areaIndex (0,2,8),true,(1019/2000)⟩, ⟨areaIndex (0,2,3),true,(643551/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(67809/250000)⟩, ⟨areaIndex (0,1,4),true,(26589/100000)⟩, ⟨areaIndex (2,4,8),true,(24169/100000)⟩,
   ⟨areaIndex (1,4,7),true,(19813/125000)⟩, ⟨areaIndex (0,3,7),true,(125611/500000)⟩, ⟨areaIndex (0,7,8),true,(23047/100000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 90,[314, 8, 17],⟨areaIndex (2,5,8),false,(483349/1000000)⟩⟩, .regular ⟨.polynomial 24,[345, 343, 15],⟨areaIndex (2,5,8),true,(391591/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[346, 1, 344],⟨areaIndex (5,7,8),false,(297349/1000000)⟩⟩, .regular ⟨.polynomial 25,[347, 26, 9],⟨areaIndex (2,5,9),true,(9857/20000)⟩⟩,
   .regular ⟨.polynomial 26,[341, 58, 18],⟨areaIndex (3,5,7),true,(494299/1000000)⟩⟩, .regular ⟨.polynomial 28,[6],⟨areaIndex (0,2,5),true,(264599/500000)⟩⟩,
   .regular ⟨.polynomial 30,[6],⟨areaIndex (2,3,4),false,(256649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[338, 358, 367, 20, 27, 363, 345],⟨areaIndex (3,4,7),true,(33521/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[334, 25, 27, 370, 13, 358, 46],⟨areaIndex (2,3,8),true,(161353/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[335, 26, 28, 371, 12, 25, 5],⟨areaIndex (2,8,9),true,(244979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[336, 27, 29, 372, 20, 2, 5],⟨areaIndex (3,7,8),true,(50681/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[335, 36, 365, 37, 18, 378, 31],⟨areaIndex (0,4,7),true,(14593/50000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(14593/50000)⟩, ⟨areaIndex (3,7,8),true,(50681/250000)⟩, ⟨areaIndex (2,8,9),true,(244979/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(161353/500000)⟩, ⟨areaIndex (3,4,7),true,(33521/250000)⟩, ⟨areaIndex (2,3,4),false,(256649/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(264599/500000)⟩, ⟨areaIndex (3,5,7),true,(494299/1000000)⟩, ⟨areaIndex (2,5,9),true,(9857/20000)⟩,
   ⟨areaIndex (5,7,8),false,(297349/1000000)⟩, ⟨areaIndex (2,5,8),true,(391591/1000000)⟩, ⟨areaIndex (2,5,8),false,(483349/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[336, 37, 366, 38, 60, 16, 24],⟨areaIndex (0,7,8),true,(117801/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[336, 37, 22, 39, 44, 360, 351],⟨areaIndex (3,7,9),true,(75427/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[295, 351, 12, 5, 19, 341],⟨areaIndex (0,3,8),false,(15963/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[296, 352, 13, 6, 9, 17],⟨areaIndex (0,5,8),true,(65927/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[297, 353, 14, 7, 297],⟨areaIndex (2,3,8),false,(422409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[298, 354, 15, 8, 367, 331],⟨areaIndex (2,4,8),false,(332959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[17, 32, 360, 362, 12, 22],⟨areaIndex (0,2,7),true,(199853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,3, false⟩,[18, 33, 361, 363, 349, 21, 31],⟨areaIndex (0,3,7),false,(174577/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[19, 34, 362, 364, 58, 11],⟨areaIndex (2,3,7),true,(107581/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[20, 35, 363, 365, 21, 29],⟨areaIndex (2,4,7),true,(189529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[21, 36, 364, 366, 18, 12],⟨areaIndex (2,7,9),true,(141963/1000000)⟩⟩, .regular ⟨.polynomial 73,[4, 33, 2],⟨areaIndex (0,2,3),true,(666237/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(666237/1000000)⟩, ⟨areaIndex (2,7,9),true,(141963/1000000)⟩, ⟨areaIndex (2,4,7),true,(189529/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(107581/500000)⟩, ⟨areaIndex (0,3,7),false,(174577/500000)⟩, ⟨areaIndex (0,2,7),true,(199853/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(332959/1000000)⟩, ⟨areaIndex (2,3,8),false,(422409/1000000)⟩, ⟨areaIndex (0,5,8),true,(65927/200000)⟩,
   ⟨areaIndex (0,3,8),false,(15963/50000)⟩, ⟨areaIndex (3,7,9),true,(75427/500000)⟩, ⟨areaIndex (0,7,8),true,(117801/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 91,[5, 12, 2],⟨areaIndex (0,2,4),true,(340621/500000)⟩⟩, .regular ⟨.polynomial 34,[6, 12, 367],⟨areaIndex (0,2,8),true,(105691/200000)⟩⟩,
   .regular ⟨.polynomial 58,[38, 10, 363],⟨areaIndex (0,3,5),true,(131657/200000)⟩⟩, .regular ⟨.polynomial 0,[18, 25, 364],⟨areaIndex (2,3,5),true,(807297/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[372, 5, 34],⟨areaIndex (2,5,9),true,(506199/1000000)⟩⟩, .regular ⟨.polynomial 38,[366, 18, 43],⟨areaIndex (3,5,7),true,(100263/200000)⟩⟩,
   .regular ⟨.polynomial 78,[24, 372, 4, 374, 29],⟨areaIndex (0,2,7),true,(407/2000)⟩⟩, .regular ⟨.polynomial 4,[3, 373, 22, 375, 30],⟨areaIndex (2,3,7),true,(217421/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[8, 371, 44, 382, 15],⟨areaIndex (0,3,4),true,(229209/1000000)⟩⟩, .regular ⟨.polynomial 93,[9, 371, 0, 380, 26],⟨areaIndex (0,3,9),true,(81119/250000)⟩⟩,
   .regular ⟨.polynomial 42,[6, 372, 381, 374, 27],⟨areaIndex (3,5,9),true,(326233/1000000)⟩⟩, .regular ⟨.polynomial 43,[10, 374, 397, 385, 17],⟨areaIndex (0,3,4),true,(231599/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(231599/1000000)⟩, ⟨areaIndex (3,5,9),true,(326233/1000000)⟩, ⟨areaIndex (0,3,9),true,(81119/250000)⟩,
   ⟨areaIndex (0,3,4),true,(229209/1000000)⟩, ⟨areaIndex (2,3,7),true,(217421/1000000)⟩, ⟨areaIndex (0,2,7),true,(407/2000)⟩,
   ⟨areaIndex (3,5,7),true,(100263/200000)⟩, ⟨areaIndex (2,5,9),true,(506199/1000000)⟩, ⟨areaIndex (2,3,5),true,(807297/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(131657/200000)⟩, ⟨areaIndex (0,2,8),true,(105691/200000)⟩, ⟨areaIndex (0,2,4),true,(340621/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 64,[30, 373, 9, 34, 317],⟨areaIndex (0,5,8),true,(338471/1000000)⟩⟩, .regular ⟨.polynomial 88,[31, 2, 10, 8, 318],⟨areaIndex (0,5,9),true,(278867/500000)⟩⟩,
   .regular ⟨.polynomial 94,[7, 24, 398, 6, 18],⟨areaIndex (2,7,9),true,(29167/200000)⟩⟩, .regular ⟨.polynomial 95,[383, 28, 381, 9, 36],⟨areaIndex (2,3,7),true,(220197/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[14, 379, 402, 31, 22],⟨areaIndex (0,3,8),true,(11887/50000)⟩⟩, .regular ⟨.polynomial 96,[15, 380, 403, 32, 26],⟨areaIndex (2,4,8),true,(123971/500000)⟩⟩,
   .regular ⟨.polynomial 65,[0, 379, 40, 381, 25],⟨areaIndex (4,5,8),true,(140803/1000000)⟩⟩, .regular ⟨.polynomial 80,[8, 17, 14, 2, 390, 6, 324],⟨areaIndex (0,8,9),true,(71493/200000)⟩⟩,
   .regular ⟨.polynomial 81,[388, 0, 386, 6, 42, 404, 372],⟨areaIndex (5,7,8),true,(229229/1000000)⟩⟩, .regular ⟨.polynomial 48,[31, 39, 405, 17, 11, 389, 357],⟨areaIndex (0,3,7),true,(53061/200000)⟩⟩,
   .regular ⟨.polynomial 84,[22, 3, 18, 408, 40, 385, 373],⟨areaIndex (2,4,8),true,(263661/1000000)⟩⟩, .regular ⟨.polynomial 71,[16, 1, 7],⟨areaIndex (0,2,3),true,(344501/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(344501/500000)⟩, ⟨areaIndex (2,4,8),true,(263661/1000000)⟩, ⟨areaIndex (0,3,7),true,(53061/200000)⟩,
   ⟨areaIndex (5,7,8),true,(229229/1000000)⟩, ⟨areaIndex (0,8,9),true,(71493/200000)⟩, ⟨areaIndex (4,5,8),true,(140803/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(123971/500000)⟩, ⟨areaIndex (0,3,8),true,(11887/50000)⟩, ⟨areaIndex (2,3,7),true,(220197/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(29167/200000)⟩, ⟨areaIndex (0,5,9),true,(278867/500000)⟩, ⟨areaIndex (0,5,8),true,(338471/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 97,[8, 392, 18],⟨areaIndex (2,3,5),true,(50907/62500)⟩⟩, .regular ⟨.polynomial 90,[363, 2, 6],⟨areaIndex (2,5,8),false,(89521/200000)⟩⟩,
   .regular ⟨.polynomial 24,[394, 392, 5],⟨areaIndex (2,5,8),true,(415229/1000000)⟩⟩, .regular ⟨.polynomial 26,[388, 40, 6],⟨areaIndex (3,5,7),true,(524953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[380, 13, 412, 21, 16, 402, 390],⟨areaIndex (3,4,7),true,(3519/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[379, 10, 16, 415, 5, 403, 4],⟨areaIndex (2,3,8),true,(343971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[380, 11, 17, 416, 8, 1, 2],⟨areaIndex (3,7,8),true,(54083/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[336, 392, 4, 1, 336],⟨areaIndex (2,3,8),false,(398771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[6, 11, 398, 400, 0, 393],⟨areaIndex (3,7,8),false,(213741/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(213741/1000000)⟩, ⟨areaIndex (2,3,8),false,(398771/1000000)⟩, ⟨areaIndex (3,7,8),true,(54083/250000)⟩,
   ⟨areaIndex (2,3,8),true,(343971/1000000)⟩, ⟨areaIndex (3,4,7),true,(3519/25000)⟩, ⟨areaIndex (3,5,7),true,(524953/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(415229/1000000)⟩, ⟨areaIndex (2,5,8),false,(89521/200000)⟩, ⟨areaIndex (2,3,5),true,(50907/62500)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 2) (u := 0)
    (index := areaIndex (3,7,8)) (low := (54083/250000))
    (high := (213741/1000000)) hb31
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppmppmStage1
