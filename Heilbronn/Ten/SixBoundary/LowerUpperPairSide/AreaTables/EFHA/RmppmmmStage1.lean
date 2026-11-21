module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmppmmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmppmmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((130037/1000000),(22253/50000)), ((106901/1000000),(156187/500000)), ((683181/1000000),(817277/1000000)), ((241901/500000),(630071/1000000)), ((683181/1000000),(817277/1000000)), ((684977/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((112787/200000),(727127/1000000)), ((647667/1000000),(394017/500000)), ((20127/100000),(442209/1000000)), ((485787/1000000),(770347/1000000)), ((863241/1000000),(1)), ((130253/1000000),(223313/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (0,3,7) true, Bracket.fact (0,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (3,5,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (5,8,9) false, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (1,5,7) false, Bracket.fact (1,5,8) false,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) false, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(192096541637/250000000000)⟩, ⟨areaIndex (3,5,9),false,(550409120111/1000000000000)⟩, ⟨areaIndex (3,4,5),false,(19177548019/40000000000)⟩,
   ⟨areaIndex (2,4,5),false,(817277/1000000)⟩, ⟨areaIndex (1,4,5),false,(817277/1000000)⟩, ⟨areaIndex (1,3,9),false,(223193477991/500000000000)⟩,
   ⟨areaIndex (1,2,4),false,(88797/125000)⟩, ⟨areaIndex (1,2,3),false,(55948414587/125000000000)⟩, ⟨areaIndex (0,4,9),false,(108726929113/125000000000)⟩,
   ⟨areaIndex (0,4,5),false,(711000750751/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(249909/500000)⟩, ⟨areaIndex (0,3,4),false,(125655494707/200000000000)⟩,
   ⟨areaIndex (0,2,4),false,(817277/1000000)⟩, ⟨areaIndex (0,2,3),false,(596265235047/1000000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(23356594929/250000000000)⟩, ⟨areaIndex (3,8,9),true,(145298419799/1000000000000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(20822451981/40000000000)⟩, ⟨areaIndex (2,3,4),true,(182723/1000000)⟩, ⟨areaIndex (1,5,9),true,(418018875681/1000000000000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(12540988639/25000000000)⟩, ⟨areaIndex (1,3,5),true,(12442703211/20000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(240159457269/1000000000000)⟩, ⟨areaIndex (1,2,5),true,(253994266439/1000000000000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(630540297747/1000000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(403734764953/1000000000000)⟩, ⟨areaIndex (0,2,9),true,(112400837013/1000000000000)⟩,
   ⟨areaIndex (0,2,4),true,(683181/1000000)⟩, ⟨areaIndex (0,2,3),true,(74344505293/200000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (192096541637/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (550409120111/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (19177548019/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (817277/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (817277/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (223193477991/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (88797/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (55948414587/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (108726929113/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (711000750751/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (249909/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (125655494707/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (817277/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (596265235047/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (23356594929/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,8,9) true true
      [((-1),[10, 13]), ((1),[3, 10]), ((1),[13]), ((1),[11, 12]), ((-1),[11]), ((-1),[3, 12])] (145298419799/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (20822451981/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (182723/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (418018875681/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (12540988639/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (12442703211/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,7) true true
      [((-1),[2, 9]), ((1),[1, 9])] (240159457269/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (253994266439/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (630540297747/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (403734764953/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (112400837013/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (683181/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (74344505293/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,4,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,5,9) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,2,5,7,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,2,5,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,3,4,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 4 3 5 8 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 5 0 2 4 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 3 5 1 2 4 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 3 5 4 7 8 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 7 8 0 2 3 4

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,4,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,2,4,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,4,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (2,5,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (3,4,5,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (3,5,8,9)

def clause23 : Clause := [(relation23.index facts false).getD []]

def terms24 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((542896104037/630071000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((542896104037/630071000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def relation29 : Relation := .fan (2,4,8) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨4,5,7,8,9⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨8,0,2,5,7⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 2 4 3 5 8 9

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 2 5 0 3 4 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 3 5 2 4 7 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (4,7,8,9)

def clause39 : Clause := [(relation39.index facts true).getD []]

def terms40 : SignedPoly := [((1),[(1,2,4),(2,4,8)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 8) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation41 : Relation := .fan (0,3,5) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,4,5) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (2,4,5) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (4,8,9) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨9,0,2,3,5⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 4 7 2 3 5 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 4 7 3 5 8 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 5 8 0 2 4 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 5 9 2 3 4 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (2,3,5,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (3,4,7,8)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .fan (2,3,5) 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (3,4,8) 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (4,5,9) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨4,2,5,7,8⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨8,3,4,5,9⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 5 9 3 4 7 8

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (4,5,7,9)

def clause65 : Clause := [(relation65.index facts false).getD []]

def terms66 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause66 : Clause := [(terms66.index facts).getD []]

theorem clause66_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause66).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms66 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms66,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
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
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   clause24_holds S hbox hs,
   clause25_holds S hbox hs,
   clause26_holds S hbox hs,
   clause27_holds S hs,
   clause28_holds S hs,
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   clause40_holds S hs,
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   clause66_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[37, 33, 27],⟨areaIndex (1,2,4),true,(426159/1000000)⟩⟩, .regular ⟨.polynomial 1,[27, 24, 20],⟨areaIndex (3,4,5),true,(139713/500000)⟩⟩,
   .regular ⟨.polynomial 2,[24, 22, 16],⟨areaIndex (3,5,9),true,(165649/500000)⟩⟩, .regular ⟨.polynomial 3,[48, 32, 47, 34, 16],⟨areaIndex (2,4,9),true,(141001/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[42, 33, 40, 34, 11],⟨areaIndex (2,5,9),true,(160937/1000000)⟩⟩, .regular ⟨.polynomial 5,[50, 30, 47, 36, 16],⟨areaIndex (2,4,8),true,(82607/250000)⟩⟩,
   .regular ⟨.polynomial 6,[40, 33, 39, 34, 12],⟨areaIndex (4,5,7),true,(156529/1000000)⟩⟩, .regular ⟨.polynomial 7,[34, 24, 3, 0, 10],⟨areaIndex (4,7,9),true,(105977/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 25, 4, 26, 11],⟨areaIndex (4,8,9),true,(296631/1000000)⟩⟩, .regular ⟨.polynomial 9,[44, 23, 41, 31, 10],⟨areaIndex (1,5,8),true,(175749/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[40, 24, 5, 32, 11],⟨areaIndex (2,5,8),true,(115149/1000000)⟩⟩, .regular ⟨.polynomial 11,[9, 25, 33, 28, 12],⟨areaIndex (4,5,8),true,(6579/40000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(6579/40000)⟩, ⟨areaIndex (2,5,8),true,(115149/1000000)⟩, ⟨areaIndex (1,5,8),true,(175749/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(296631/1000000)⟩, ⟨areaIndex (4,7,9),true,(105977/1000000)⟩, ⟨areaIndex (4,5,7),true,(156529/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(82607/250000)⟩, ⟨areaIndex (2,5,9),true,(160937/1000000)⟩, ⟨areaIndex (2,4,9),true,(141001/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(165649/500000)⟩, ⟨areaIndex (3,4,5),true,(139713/500000)⟩, ⟨areaIndex (1,2,4),true,(426159/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[41, 29, 7, 36, 13],⟨areaIndex (2,4,9),true,(72227/500000)⟩⟩, .regular ⟨.polynomial 13,[35, 54, 27, 56, 10, 55, 22],⟨areaIndex (3,8,9),true,(178619/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[59, 4, 8, 62, 56, 52, 18],⟨areaIndex (0,2,8),true,(42683/200000)⟩⟩, .regular ⟨.polynomial 15,[14, 38, 42, 50, 48, 45, 17],⟨areaIndex (1,2,7),true,(304321/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[32, 13, 7, 39, 8, 38, 18],⟨areaIndex (7,8,9),true,(3559/25000)⟩⟩, .regular ⟨.polynomial 17,[63, 33, 48, 56, 62, 38, 28],⟨areaIndex (2,7,8),true,(91599/500000)⟩⟩,
   .regular ⟨.polynomial 18,[60, 58, 6],⟨areaIndex (0,4,5),true,(14019/40000)⟩⟩, .regular ⟨.polynomial 19,[3, 52, 46],⟨areaIndex (1,2,4),true,(490321/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[47, 2, 36],⟨areaIndex (2,4,8),true,(184599/500000)⟩⟩, .regular ⟨.polynomial 21,[10, 3, 36],⟨areaIndex (2,5,7),true,(391347/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[48, 45, 15],⟨areaIndex (3,4,5),true,(342529/1000000)⟩⟩, .regular ⟨.polynomial 23,[45, 9, 37],⟨areaIndex (3,5,9),true,(364619/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(364619/1000000)⟩, ⟨areaIndex (3,4,5),true,(342529/1000000)⟩, ⟨areaIndex (2,5,7),true,(391347/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(184599/500000)⟩, ⟨areaIndex (1,2,4),true,(490321/1000000)⟩, ⟨areaIndex (0,4,5),true,(14019/40000)⟩,
   ⟨areaIndex (2,7,8),true,(91599/500000)⟩, ⟨areaIndex (7,8,9),true,(3559/25000)⟩, ⟨areaIndex (1,2,7),true,(304321/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(42683/200000)⟩, ⟨areaIndex (3,8,9),true,(178619/1000000)⟩, ⟨areaIndex (2,4,9),true,(72227/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[41],⟨areaIndex (2,5,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 25,[42],⟨areaIndex (3,4,9),false,(167643/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[3],⟨areaIndex (3,5,9),false,(259557/500000)⟩⟩, .regular ⟨.polynomial 27,[8],⟨areaIndex (0,2,5),true,(14019/40000)⟩⟩,
   .regular ⟨.polynomial 28,[5],⟨areaIndex (2,3,5),false,(657471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[35, 56, 62, 13, 76, 14, 71],⟨areaIndex (0,7,8),true,(27191/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[33, 23, 8, 57, 17, 47],⟨areaIndex (4,7,9),true,(53319/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[34, 19, 20, 10, 60, 55, 7],⟨areaIndex (3,8,9),true,(215701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[35, 20, 21, 11, 19, 49],⟨areaIndex (4,8,9),true,(342579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[6, 47, 1, 55, 64, 36, 20],⟨areaIndex (2,4,8),false,(465831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[7, 48, 2, 56, 36, 8],⟨areaIndex (3,4,8),false,(42211/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[8, 49, 3, 57, 12, 52],⟨areaIndex (4,5,8),true,(37139/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(37139/200000)⟩, ⟨areaIndex (3,4,8),false,(42211/125000)⟩, ⟨areaIndex (2,4,8),false,(465831/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(342579/1000000)⟩, ⟨areaIndex (3,8,9),true,(215701/1000000)⟩, ⟨areaIndex (4,7,9),true,(53319/500000)⟩,
   ⟨areaIndex (0,7,8),true,(27191/250000)⟩, ⟨areaIndex (2,3,5),false,(657471/1000000)⟩, ⟨areaIndex (0,2,5),true,(14019/40000)⟩,
   ⟨areaIndex (3,5,9),false,(259557/500000)⟩, ⟨areaIndex (3,4,9),false,(167643/1000000)⟩, ⟨areaIndex (2,5,9),false,(153/500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,4,9, false⟩,[9, 50, 4, 58, 60, 36],⟨areaIndex (4,8,9),false,(476411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[37, 51, 4, 1, 82, 9, 81],⟨areaIndex (0,2,8),true,(287627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,4,5, false⟩,[1, 21, 7, 54, 2, 55],⟨areaIndex (4,5,7),true,(2213/12500)⟩⟩, .regular ⟨.polynomial 29,[5, 66, 55],⟨areaIndex (2,7,8),false,(279831/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[66, 63, 1],⟨areaIndex (3,4,5),true,(2269/6250)⟩⟩, .regular ⟨.polynomial 2,[63, 9, 55],⟨areaIndex (3,5,9),true,(401701/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[91, 70, 14, 22, 54],⟨areaIndex (1,2,5),true,(289237/1000000)⟩⟩, .regular ⟨.polynomial 4,[0, 72, 79, 73, 18],⟨areaIndex (1,2,3),true,(49223/200000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 73, 80, 74, 51],⟨areaIndex (2,5,9),true,(8413/50000)⟩⟩, .regular ⟨.polynomial 31,[76, 0, 74, 73, 16],⟨areaIndex (2,4,9),true,(144929/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[91, 71, 88, 77, 12],⟨areaIndex (0,3,4),true,(55707/125000)⟩⟩, .regular ⟨.polynomial 7,[74, 64, 1, 8, 50],⟨areaIndex (4,7,9),true,(55183/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(55183/500000)⟩, ⟨areaIndex (0,3,4),true,(55707/125000)⟩, ⟨areaIndex (2,4,9),true,(144929/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(8413/50000)⟩, ⟨areaIndex (1,2,3),true,(49223/200000)⟩, ⟨areaIndex (1,2,5),true,(289237/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(401701/1000000)⟩, ⟨areaIndex (3,4,5),true,(2269/6250)⟩, ⟨areaIndex (2,7,8),false,(279831/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(2213/12500)⟩, ⟨areaIndex (0,2,8),true,(287627/1000000)⟩, ⟨areaIndex (4,8,9),false,(476411/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 8,[27, 65, 2, 12, 51],⟨areaIndex (4,8,9),true,(173219/500000)⟩⟩, .regular ⟨.polynomial 32,[13, 1, 66, 65, 12],⟨areaIndex (4,5,7),true,(178493/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[78, 64, 5, 14, 50],⟨areaIndex (2,5,8),true,(6233/50000)⟩⟩, .regular ⟨.polynomial 11,[10, 65, 73, 68, 24],⟨areaIndex (4,5,8),true,(18937/100000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 67, 22, 1, 12],⟨areaIndex (0,5,8),true,(144043/1000000)⟩⟩, .regular ⟨.polynomial 35,[89, 11, 85, 82, 58],⟨areaIndex (2,5,9),true,(170779/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[83, 71, 0, 78, 27],⟨areaIndex (2,4,9),true,(77463/500000)⟩⟩, .regular ⟨.polynomial 36,[77, 0, 69, 86, 13, 34, 58],⟨areaIndex (3,8,9),true,(109943/500000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 5, 81, 28, 98, 86, 59],⟨areaIndex (0,3,8),true,(30857/125000)⟩⟩, .regular ⟨.polynomial 15,[37, 80, 84, 92, 90, 87, 59],⟨areaIndex (1,2,7),true,(316767/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[85, 80, 74, 88, 37, 81, 60],⟨areaIndex (2,7,8),true,(23829/125000)⟩⟩, .regular ⟨.polynomial 16,[75, 17, 10, 82, 11, 81, 61],⟨areaIndex (7,8,9),true,(16653/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(16653/100000)⟩, ⟨areaIndex (2,7,8),true,(23829/125000)⟩, ⟨areaIndex (1,2,7),true,(316767/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(30857/125000)⟩, ⟨areaIndex (3,8,9),true,(109943/500000)⟩, ⟨areaIndex (2,4,9),true,(77463/500000)⟩,
   ⟨areaIndex (2,5,9),true,(170779/1000000)⟩, ⟨areaIndex (0,5,8),true,(144043/1000000)⟩, ⟨areaIndex (4,5,8),true,(18937/100000)⟩,
   ⟨areaIndex (2,5,8),true,(6233/50000)⟩, ⟨areaIndex (4,5,7),true,(178493/1000000)⟩, ⟨areaIndex (4,8,9),true,(173219/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 18,[102, 7, 8],⟨areaIndex (0,4,5),true,(426413/1000000)⟩⟩, .regular ⟨.polynomial 19,[3, 94, 88],⟨areaIndex (1,2,4),true,(502767/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[89, 3, 78],⟨areaIndex (2,4,8),true,(47079/125000)⟩⟩, .regular ⟨.polynomial 21,[12, 4, 78],⟨areaIndex (2,5,7),true,(102073/250000)⟩⟩,
   .regular ⟨.polynomial 22,[90, 87, 14],⟨areaIndex (3,4,5),true,(364493/1000000)⟩⟩, .regular ⟨.polynomial 23,[87, 9, 79],⟨areaIndex (3,5,9),true,(202943/500000)⟩⟩,
   .regular ⟨.polynomial 39,[82, 18, 6],⟨areaIndex (4,8,9),true,(46237/125000)⟩⟩, .regular ⟨.polynomial 26,[2],⟨areaIndex (3,5,9),false,(9943/20000)⟩⟩,
   .regular ⟨.polynomial 26,[2],⟨areaIndex (3,4,5),false,(455757/1000000)⟩⟩, .support 40 ⟨areaIndex (1,2,4), areaIndex (2,4,8), areaIndex (1,2,8), (1023/1000)⟩ [7, 35] ⟨areaIndex (1,2,8),true,(68457/250000)⟩,
   .regular ⟨.polynomial 27,[9],⟨areaIndex (0,2,5),true,(426413/1000000)⟩⟩, .regular ⟨.polynomial 28,[6],⟨areaIndex (2,3,5),false,(635507/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(635507/1000000)⟩, ⟨areaIndex (0,2,5),true,(426413/1000000)⟩, ⟨areaIndex (1,2,8),true,(68457/250000)⟩,
   ⟨areaIndex (3,4,5),false,(455757/1000000)⟩, ⟨areaIndex (3,5,9),false,(9943/20000)⟩, ⟨areaIndex (4,8,9),true,(46237/125000)⟩,
   ⟨areaIndex (3,5,9),true,(202943/500000)⟩, ⟨areaIndex (3,4,5),true,(364493/1000000)⟩, ⟨areaIndex (2,5,7),true,(102073/250000)⟩,
   ⟨areaIndex (2,4,8),true,(47079/125000)⟩, ⟨areaIndex (1,2,4),true,(502767/1000000)⟩, ⟨areaIndex (0,4,5),true,(426413/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[75, 22, 8, 99, 17, 89],⟨areaIndex (4,7,9),true,(112807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[76, 21, 22, 10, 2, 12],⟨areaIndex (0,5,8),true,(40961/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[77, 22, 23, 11, 103, 98, 8],⟨areaIndex (3,8,9),true,(237189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,2, false⟩,[40, 91, 96, 101, 31, 13, 5],⟨areaIndex (1,2,7),true,(324429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,8,9, false⟩,[41, 92, 97, 102, 1, 9],⟨areaIndex (7,8,9),true,(20899/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[9, 91, 2, 99, 108, 80, 22],⟨areaIndex (2,4,8),false,(89669/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[10, 92, 3, 100, 108, 24],⟨areaIndex (2,5,8),true,(64663/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[11, 93, 4, 101, 10, 53],⟨areaIndex (3,4,8),false,(79151/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[12, 94, 5, 102, 12],⟨areaIndex (3,8,9),false,(6223/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[13, 95, 6, 103, 16, 98],⟨areaIndex (4,5,8),true,(24751/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,9, false⟩,[14, 96, 7, 104, 106, 82],⟨areaIndex (4,8,9),false,(463511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,4,5, false⟩,[0, 6, 10, 99, 1, 100],⟨areaIndex (4,5,7),true,(46859/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(46859/250000)⟩, ⟨areaIndex (4,8,9),false,(463511/1000000)⟩, ⟨areaIndex (4,5,8),true,(24751/125000)⟩,
   ⟨areaIndex (3,8,9),false,(6223/20000)⟩, ⟨areaIndex (3,4,8),false,(79151/250000)⟩, ⟨areaIndex (2,5,8),true,(64663/500000)⟩,
   ⟨areaIndex (2,4,8),false,(89669/200000)⟩, ⟨areaIndex (7,8,9),true,(20899/125000)⟩, ⟨areaIndex (1,2,7),true,(324429/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(237189/1000000)⟩, ⟨areaIndex (0,5,8),true,(40961/250000)⟩, ⟨areaIndex (4,7,9),true,(112807/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 41,[27, 10, 106],⟨areaIndex (0,3,5),true,(5037/10000)⟩⟩, .regular ⟨.polynomial 42,[127, 11, 3],⟨areaIndex (0,4,5),true,(113713/250000)⟩⟩,
   .regular ⟨.polynomial 0,[10, 119, 113],⟨areaIndex (1,2,4),true,(510429/1000000)⟩⟩, .regular ⟨.polynomial 43,[24, 8, 5],⟨areaIndex (2,4,5),true,(351983/500000)⟩⟩,
   .regular ⟨.polynomial 1,[114, 111, 4],⟨areaIndex (3,4,5),true,(93359/250000)⟩⟩, .regular ⟨.polynomial 2,[111, 14, 103],⟨areaIndex (3,5,9),true,(423189/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[106, 17, 13],⟨areaIndex (4,8,9),true,(372999/1000000)⟩⟩, .regular ⟨.polynomial 30,[140, 3, 20, 4, 103],⟨areaIndex (1,2,5),true,(346421/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 121, 128, 122, 99],⟨areaIndex (2,5,9),true,(90071/500000)⟩⟩, .regular ⟨.polynomial 45,[124, 109, 120, 118, 15],⟨areaIndex (3,4,7),true,(47887/500000)⟩⟩,
   .regular ⟨.polynomial 7,[121, 111, 39, 10, 97],⟨areaIndex (4,7,9),true,(114503/1000000)⟩⟩, .regular ⟨.polynomial 32,[13, 0, 112, 111, 12],⟨areaIndex (4,5,7),true,(588/3125)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(588/3125)⟩, ⟨areaIndex (4,7,9),true,(114503/1000000)⟩, ⟨areaIndex (3,4,7),true,(47887/500000)⟩,
   ⟨areaIndex (2,5,9),true,(90071/500000)⟩, ⟨areaIndex (1,2,5),true,(346421/1000000)⟩, ⟨areaIndex (4,8,9),true,(372999/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(423189/1000000)⟩, ⟨areaIndex (3,4,5),true,(93359/250000)⟩, ⟨areaIndex (2,4,5),true,(351983/500000)⟩,
   ⟨areaIndex (1,2,4),true,(510429/1000000)⟩, ⟨areaIndex (0,4,5),true,(113713/250000)⟩, ⟨areaIndex (0,3,5),true,(5037/10000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 46,[25, 113, 10, 3, 99],⟨areaIndex (0,5,9),true,(9247/20000)⟩⟩, .regular ⟨.polynomial 47,[12, 111, 0, 119, 29],⟨areaIndex (0,5,8),true,(36143/200000)⟩⟩,
   .regular ⟨.polynomial 11,[9, 112, 120, 115, 30],⟨areaIndex (4,5,8),true,(199681/1000000)⟩⟩, .regular ⟨.polynomial 48,[143, 9, 2, 128, 109],⟨areaIndex (2,5,9),true,(45299/250000)⟩⟩,
   .regular ⟨.polynomial 12,[129, 117, 0, 124, 32],⟨areaIndex (2,4,9),true,(163719/1000000)⟩⟩, .regular ⟨.polynomial 38,[128, 123, 117, 131, 38, 124, 32],⟨areaIndex (2,7,8),true,(101027/500000)⟩⟩,
   .regular ⟨.polynomial 16,[118, 12, 11, 125, 7, 124, 33],⟨areaIndex (7,8,9),true,(23229/125000)⟩⟩, .regular ⟨.polynomial 49,[13, 130, 3, 9, 132, 7, 31],⟨areaIndex (4,7,9),true,(116771/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[126, 0, 118, 10, 14, 120, 23],⟨areaIndex (4,5,7),true,(38003/200000)⟩⟩, .regular ⟨.polynomial 51,[150, 119, 4, 7, 149, 6, 113],⟨areaIndex (2,5,8),true,(132863/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[137, 120, 131, 6, 43, 16, 106],⟨areaIndex (2,3,8),true,(295337/1000000)⟩⟩, .regular ⟨.polynomial 18,[149, 9, 8],⟨areaIndex (0,4,5),true,(118349/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(118349/250000)⟩, ⟨areaIndex (2,3,8),true,(295337/1000000)⟩, ⟨areaIndex (2,5,8),true,(132863/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(38003/200000)⟩, ⟨areaIndex (4,7,9),true,(116771/1000000)⟩, ⟨areaIndex (7,8,9),true,(23229/125000)⟩,
   ⟨areaIndex (2,7,8),true,(101027/500000)⟩, ⟨areaIndex (2,4,9),true,(163719/1000000)⟩, ⟨areaIndex (2,5,9),true,(45299/250000)⟩,
   ⟨areaIndex (4,5,8),true,(199681/1000000)⟩, ⟨areaIndex (0,5,8),true,(36143/200000)⟩, ⟨areaIndex (0,5,9),true,(9247/20000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 53,[1, 2, 130],⟨areaIndex (2,3,5),true,(1303/2500)⟩⟩, .regular ⟨.polynomial 20,[136, 7, 125],⟨areaIndex (2,4,8),true,(194027/500000)⟩⟩,
   .regular ⟨.polynomial 21,[4, 8, 125],⟨areaIndex (2,5,7),true,(427917/1000000)⟩⟩, .regular ⟨.polynomial 22,[17, 134, 6],⟨areaIndex (3,4,5),true,(378789/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[18, 133, 128],⟨areaIndex (3,4,8),true,(140887/500000)⟩⟩, .regular ⟨.polynomial 39,[129, 9, 10],⟨areaIndex (4,8,9),true,(395603/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[2],⟨areaIndex (3,5,9),false,(241427/500000)⟩⟩, .regular ⟨.polynomial 26,[25],⟨areaIndex (3,4,5),false,(219227/500000)⟩⟩,
   .regular ⟨.polynomial 27,[8],⟨areaIndex (0,2,5),true,(118349/250000)⟩⟩, .regular ⟨.polynomial 28,[5],⟨areaIndex (2,3,5),false,(621211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[121, 13, 7, 145, 17, 135],⟨areaIndex (4,7,9),true,(29259/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[122, 20, 13, 9, 148, 143, 29],⟨areaIndex (3,8,9),true,(124889/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(124889/500000)⟩, ⟨areaIndex (4,7,9),true,(29259/250000)⟩, ⟨areaIndex (2,3,5),false,(621211/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(118349/250000)⟩, ⟨areaIndex (3,4,5),false,(219227/500000)⟩, ⟨areaIndex (3,5,9),false,(241427/500000)⟩,
   ⟨areaIndex (4,8,9),true,(395603/1000000)⟩, ⟨areaIndex (3,4,8),true,(140887/500000)⟩, ⟨areaIndex (3,4,5),true,(378789/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(427917/1000000)⟩, ⟨areaIndex (2,4,8),true,(194027/500000)⟩, ⟨areaIndex (2,3,5),true,(1303/2500)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,4, false⟩,[42, 136, 18, 147, 151, 7],⟨areaIndex (3,4,7),true,(1927/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,8,9, false⟩,[41, 137, 142, 0, 1, 7],⟨areaIndex (7,8,9),true,(7583/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[7, 136, 2, 144, 4, 151],⟨areaIndex (2,3,8),false,(364003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[8, 137, 3, 145, 154, 126, 22],⟨areaIndex (2,4,8),false,(27233/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[9, 138, 4, 146, 15, 24],⟨areaIndex (2,5,8),true,(33821/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[10, 139, 5, 147, 9, 99],⟨areaIndex (3,4,8),false,(301847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[11, 140, 6, 148, 11],⟨areaIndex (3,8,9),false,(148427/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[12, 141, 7, 149, 15, 144],⟨areaIndex (4,5,8),true,(6457/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,9, false⟩,[13, 142, 8, 150, 152, 128],⟨areaIndex (4,8,9),false,(90897/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[129, 143, 15, 1, 174, 12, 173],⟨areaIndex (0,2,8),true,(183671/500000)⟩⟩,
   .regular ⟨.polynomial 55,[23, 5, 152],⟨areaIndex (2,3,5),true,(523621/1000000)⟩⟩, .regular ⟨.polynomial 43,[21, 6, 3],⟨areaIndex (2,4,5),true,(364981/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(364981/500000)⟩, ⟨areaIndex (2,3,5),true,(523621/1000000)⟩, ⟨areaIndex (0,2,8),true,(183671/500000)⟩,
   ⟨areaIndex (4,8,9),false,(90897/200000)⟩, ⟨areaIndex (4,5,8),true,(6457/31250)⟩, ⟨areaIndex (3,8,9),false,(148427/500000)⟩,
   ⟨areaIndex (3,4,8),false,(301847/1000000)⟩, ⟨areaIndex (2,5,8),true,(33821/250000)⟩, ⟨areaIndex (2,4,8),false,(27233/62500)⟩,
   ⟨areaIndex (2,3,8),false,(364003/1000000)⟩, ⟨areaIndex (7,8,9),true,(7583/40000)⟩, ⟨areaIndex (3,4,7),true,(1927/20000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 56,[11, 153, 148],⟨areaIndex (3,4,8),true,(5647/20000)⟩⟩, .regular ⟨.polynomial 2,[155, 13, 147],⟨areaIndex (3,5,9),true,(217889/500000)⟩⟩,
   .regular ⟨.polynomial 57,[6, 20, 148],⟨areaIndex (4,5,9),true,(695227/1000000)⟩⟩, .regular ⟨.polynomial 44,[151, 16, 13],⟨areaIndex (4,8,9),true,(399611/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[19, 35, 180, 4, 148],⟨areaIndex (2,5,9),true,(24403/125000)⟩⟩, .regular ⟨.polynomial 31,[168, 0, 166, 5, 19],⟨areaIndex (2,4,9),true,(10419/62500)⟩⟩,
   .regular ⟨.polynomial 45,[169, 154, 165, 5, 14],⟨areaIndex (3,4,7),true,(99263/1000000)⟩⟩, .regular ⟨.polynomial 59,[29, 163, 1, 6, 10],⟨areaIndex (2,3,4),true,(182971/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[8, 156, 167, 12, 16],⟨areaIndex (4,5,7),true,(199901/1000000)⟩⟩, .regular ⟨.polynomial 33,[9, 155, 4, 13, 141],⟨areaIndex (2,5,8),true,(70423/500000)⟩⟩,
   .regular ⟨.polynomial 61,[12, 9, 184, 35, 18],⟨areaIndex (0,3,8),true,(301071/1000000)⟩⟩, .regular ⟨.polynomial 62,[13, 165, 0, 1, 20],⟨areaIndex (0,5,8),true,(52587/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(52587/250000)⟩, ⟨areaIndex (0,3,8),true,(301071/1000000)⟩, ⟨areaIndex (2,5,8),true,(70423/500000)⟩,
   ⟨areaIndex (4,5,7),true,(199901/1000000)⟩, ⟨areaIndex (2,3,4),true,(182971/1000000)⟩, ⟨areaIndex (3,4,7),true,(99263/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(10419/62500)⟩, ⟨areaIndex (2,5,9),true,(24403/125000)⟩, ⟨areaIndex (4,8,9),true,(399611/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(695227/1000000)⟩, ⟨areaIndex (3,5,9),true,(217889/500000)⟩, ⟨areaIndex (3,4,8),true,(5647/20000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 63,[11, 158, 166, 8, 17],⟨areaIndex (4,5,8),true,(13353/62500)⟩⟩, .regular ⟨.polynomial 12,[174, 10, 8, 169, 30],⟨areaIndex (2,4,9),true,(34301/200000)⟩⟩,
   .regular ⟨.polynomial 38,[173, 168, 162, 15, 36, 169, 30],⟨areaIndex (2,7,8),true,(2131/10000)⟩⟩, .regular ⟨.polynomial 49,[13, 174, 10, 8, 176, 6, 29],⟨areaIndex (4,7,9),true,(3159/25000)⟩⟩,
   .regular ⟨.polynomial 50,[170, 0, 162, 9, 14, 164, 21],⟨areaIndex (4,5,7),true,(207207/1000000)⟩⟩, .regular ⟨.polynomial 51,[194, 163, 3, 5, 193, 4, 157],⟨areaIndex (2,5,8),true,(8883/62500)⟩⟩,
   .regular ⟨.polynomial 64,[11, 164, 166, 16, 171, 15, 24],⟨areaIndex (5,7,9),true,(379049/1000000)⟩⟩, .regular ⟨.polynomial 20,[178, 4, 167],⟨areaIndex (2,4,8),true,(3991/10000)⟩⟩,
   .regular ⟨.polynomial 22,[13, 175, 3],⟨areaIndex (3,4,5),true,(39947/100000)⟩⟩, .regular ⟨.polynomial 54,[14, 174, 169],⟨areaIndex (3,4,8),true,(285263/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[5, 6, 3],⟨areaIndex (4,5,9),true,(89077/125000)⟩⟩, .regular ⟨.polynomial 25,[0],⟨areaIndex (3,4,9),false,(149027/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(149027/1000000)⟩, ⟨areaIndex (4,5,9),true,(89077/125000)⟩, ⟨areaIndex (3,4,8),true,(285263/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(39947/100000)⟩, ⟨areaIndex (2,4,8),true,(3991/10000)⟩, ⟨areaIndex (5,7,9),true,(379049/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(8883/62500)⟩, ⟨areaIndex (4,5,7),true,(207207/1000000)⟩, ⟨areaIndex (4,7,9),true,(3159/25000)⟩,
   ⟨areaIndex (2,7,8),true,(2131/10000)⟩, ⟨areaIndex (2,4,9),true,(34301/200000)⟩, ⟨areaIndex (4,5,8),true,(13353/62500)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 26,[3],⟨areaIndex (3,5,9),false,(462173/1000000)⟩⟩, .regular ⟨.polynomial 26,[23],⟨areaIndex (3,4,5),false,(85173/200000)⟩⟩,
   .regular ⟨.polynomial 66,[18],⟨areaIndex (2,4,5),false,(817029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[0, 14, 9, 7, 188, 183, 25],⟨areaIndex (3,8,9),true,(260439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[3, 174, 0, 182, 2, 4],⟨areaIndex (3,4,8),false,(56893/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(56893/200000)⟩, ⟨areaIndex (3,8,9),true,(260439/1000000)⟩, ⟨areaIndex (2,4,5),false,(817029/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(85173/200000)⟩, ⟨areaIndex (3,5,9),false,(462173/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 7) (u := 0)
    (index := areaIndex (3,4,8)) (low := (285263/1000000))
    (high := (56893/200000)) hb14
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmppmmmStage1
