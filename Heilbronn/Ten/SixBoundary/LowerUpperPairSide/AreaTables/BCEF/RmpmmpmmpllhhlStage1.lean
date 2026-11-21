module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLLHHL-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhhlStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((80091/500000),(697543/2000000)), ((55369/500000),(28521/100000)), ((508767/1000000),(1382651/2000000)), ((304749/500000),(907/1000)), ((55369/500000),(28521/100000)), ((321717/400000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((7211/15625),(354117/500000)), ((126591/500000),(119711/250000)), ((352143/500000),(907/1000)), ((607683/1000000),(166669/200000)), ((71/100),(1)), ((80091/500000),(680741/2000000))]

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
   Bracket.fact (2,4,8) false, Bracket.fact (5,8,9) false, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(852245303/1000000000)⟩, ⟨areaIndex (1,3,4),false,(444631/500000)⟩, ⟨areaIndex (1,2,8),false,(7741275043/16000000000)⟩,
   ⟨areaIndex (1,2,4),false,(46447/80000)⟩, ⟨areaIndex (1,2,3),false,(42127429/80000000)⟩, ⟨areaIndex (0,8,9),false,(673163/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(373409/500000)⟩, ⟨areaIndex (0,3,5),false,(419909/500000)⟩, ⟨areaIndex (0,3,4),false,(98757705599/125000000000)⟩,
   ⟨areaIndex (0,2,8),false,(2605335070697/4000000000000)⟩, ⟨areaIndex (0,2,4),false,(626273106979/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(2938756387507/4000000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(1722123147051/4000000000000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(42800396043/200000000000)⟩, ⟨areaIndex (1,4,8),true,(104769/250000)⟩,
   ⟨areaIndex (1,4,5),true,(55369/500000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(149747032131/200000000000)⟩, ⟨areaIndex (1,3,4),true,(71479/100000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(160408531503/500000000000)⟩, ⟨areaIndex (0,4,8),true,(40055738427/125000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(340487681319/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(739891657253/2000000000000)⟩,
   ⟨areaIndex (0,2,3),true,(97194788343/250000000000)⟩, ⟨areaIndex (0,1,8),true,(16236930579/100000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(55369/500000)⟩, ⟨areaIndex (0,1,3),true,(26242294401/125000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (852245303/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (444631/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (7741275043/16000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (46447/80000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (42127429/80000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (673163/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (373409/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (419909/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (98757705599/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (2605335070697/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (626273106979/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (2938756387507/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,8) false true
      [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5])] (1722123147051/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (42800396043/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,8) false true
      [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1])] (104769/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (55369/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (149747032131/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (71479/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (160408531503/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,8) false true
      [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10])] (40055738427/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (340487681319/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (739891657253/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (97194788343/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (16236930579/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (55369/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (26242294401/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 1 3 0 2 7 8

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 3 2 4 7 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 7 1 3 4 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 8 0 1 3 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 2 8 1 3 7 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .affine (0,3,7,9)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (1,2,3,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (1,3,7,9)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,4,7,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (3,4,7,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def terms16 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation18 : Relation := .fan (0,2,8) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (1,3,9) 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 7 1 3 4 5

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 3 7 0 1 2 4

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 7 9 2 3 4 5

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,2,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (2,3,4,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,4,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (1,2,8) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 1 3 2 5 7 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 1 3 2 7 8 9

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (2,5,7,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,5,7,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (1,2,3) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   clause16_holds S hs,
   clause17_holds S hs,
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 32, 16],⟨areaIndex (1,4,8),false,(351631/500000)⟩⟩, .regular ⟨.polynomial 1,[1, 26, 17],⟨areaIndex (2,4,8),false,(333123/500000)⟩⟩,
   .regular ⟨.polynomial 2,[46, 22, 45, 25, 0],⟨areaIndex (0,2,7),true,(3099/31250)⟩⟩, .regular ⟨.polynomial 3,[52, 19, 45, 38, 11],⟨areaIndex (1,3,8),true,(108851/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[49, 20, 46, 30, 12],⟨areaIndex (2,3,8),true,(3983/31250)⟩⟩, .regular ⟨.polynomial 5,[49, 22, 46, 31, 13],⟨areaIndex (2,4,5),true,(125239/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 2, 26, 55, 49, 39, 10],⟨areaIndex (0,7,8),true,(117707/1000000)⟩⟩, .regular ⟨.polynomial 7,[30, 3, 27, 42, 29, 40, 11],⟨areaIndex (4,7,8),true,(97367/500000)⟩⟩,
   .regular ⟨.polynomial 8,[43, 28, 24, 45, 4, 31, 7],⟨areaIndex (2,3,7),true,(121217/1000000)⟩⟩, .regular ⟨.polynomial 9,[58, 29, 42, 52, 56, 4, 11],⟨areaIndex (0,3,7),true,(1303/10000)⟩⟩,
   .regular ⟨.polynomial 10,[43, 28, 37, 5, 41, 30, 12],⟨areaIndex (3,7,9),true,(96003/1000000)⟩⟩, .regular ⟨.polynomial 11,[1, 49, 0],⟨areaIndex (0,3,9),true,(319303/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(319303/1000000)⟩, ⟨areaIndex (3,7,9),true,(96003/1000000)⟩, ⟨areaIndex (0,3,7),true,(1303/10000)⟩,
   ⟨areaIndex (2,3,7),true,(121217/1000000)⟩, ⟨areaIndex (4,7,8),true,(97367/500000)⟩, ⟨areaIndex (0,7,8),true,(117707/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(125239/1000000)⟩, ⟨areaIndex (2,3,8),true,(3983/31250)⟩, ⟨areaIndex (1,3,8),true,(108851/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(3099/31250)⟩, ⟨areaIndex (2,4,8),false,(333123/500000)⟩, ⟨areaIndex (1,4,8),false,(351631/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[49, 45, 3],⟨areaIndex (1,2,3),true,(307217/1000000)⟩⟩, .regular ⟨.polynomial 13,[46, 40, 2],⟨areaIndex (1,3,9),true,(282003/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[37, 34, 6],⟨areaIndex (2,4,8),true,(190367/500000)⟩⟩, .regular ⟨.polynomial 15,[31, 29, 7],⟨areaIndex (3,4,7),true,(190367/500000)⟩⟩,
   .regular ⟨.polynomial 16,[3],⟨areaIndex (1,2,5),true,(307217/1000000)⟩⟩, .regular ⟨.polynomial 17,[34],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[27, 38, 11, 15, 6, 42, 31],⟨areaIndex (3,7,9),true,(1958/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[27, 35, 59, 61, 67, 20],⟨areaIndex (1,4,8),false,(666873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[28, 36, 60, 62, 64, 20],⟨areaIndex (2,4,8),false,(608059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[28, 36, 60, 63, 68, 54, 49],⟨areaIndex (1,7,8),true,(106399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[28, 3, 60, 12, 72, 9, 58],⟨areaIndex (1,2,7),true,(29919/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[27, 14, 56, 0, 69, 66, 65],⟨areaIndex (0,7,8),true,(38169/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(38169/250000)⟩, ⟨areaIndex (1,2,7),true,(29919/250000)⟩, ⟨areaIndex (1,7,8),true,(106399/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(608059/1000000)⟩, ⟨areaIndex (1,4,8),false,(666873/1000000)⟩, ⟨areaIndex (3,7,9),true,(1958/15625)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(307217/1000000)⟩, ⟨areaIndex (3,4,7),true,(190367/500000)⟩,
   ⟨areaIndex (2,4,8),true,(190367/500000)⟩, ⟨areaIndex (1,3,9),true,(282003/1000000)⟩, ⟨areaIndex (1,2,3),true,(307217/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[26, 44, 2, 1, 10, 48, 37],⟨areaIndex (3,7,9),true,(129329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[26, 41, 54, 21, 75, 36, 35],⟨areaIndex (0,2,8),false,(317429/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[26, 10, 49, 17, 76, 75, 74],⟨areaIndex (0,1,7),true,(108283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[27, 11, 50, 18, 10, 61, 57],⟨areaIndex (1,5,7),true,(268133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[7, 20, 48, 51, 72, 71],⟨areaIndex (0,2,7),true,(108657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[8, 21, 49, 52, 55, 24],⟨areaIndex (2,3,7),true,(62819/500000)⟩⟩,
   .regular ⟨.polynomial 18,[1, 6, 50],⟨areaIndex (0,2,8),true,(354333/1000000)⟩⟩, .regular ⟨.polynomial 19,[64, 58, 6],⟨areaIndex (1,3,9),true,(315329/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[76, 52, 1, 55, 11],⟨areaIndex (0,2,7),true,(4431/40000)⟩⟩, .regular ⟨.polynomial 7,[56, 29, 53, 68, 18, 66, 37],⟨areaIndex (4,7,8),true,(212701/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[51, 11, 64, 4, 68, 57, 35],⟨areaIndex (2,5,7),true,(3327/31250)⟩⟩, .regular ⟨.polynomial 8,[70, 55, 51, 12, 31, 58, 15],⟨areaIndex (2,3,7),true,(4111/31250)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(4111/31250)⟩, ⟨areaIndex (2,5,7),true,(3327/31250)⟩, ⟨areaIndex (4,7,8),true,(212701/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(4431/40000)⟩, ⟨areaIndex (1,3,9),true,(315329/1000000)⟩, ⟨areaIndex (0,2,8),true,(354333/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(62819/500000)⟩, ⟨areaIndex (0,2,7),true,(108657/1000000)⟩, ⟨areaIndex (1,5,7),true,(268133/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(108283/1000000)⟩, ⟨areaIndex (0,2,8),false,(317429/500000)⟩, ⟨areaIndex (3,7,9),true,(129329/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 21,[86, 20, 80, 69, 84, 0, 39],⟨areaIndex (0,3,7),true,(145337/1000000)⟩⟩, .regular ⟨.polynomial 22,[63, 49, 54, 56, 31, 12, 19],⟨areaIndex (4,7,9),true,(98553/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[5, 14, 58],⟨areaIndex (0,2,8),true,(356451/1000000)⟩⟩, .regular ⟨.polynomial 11,[2, 77, 14],⟨areaIndex (0,3,9),true,(183833/500000)⟩⟩,
   .regular ⟨.polynomial 12,[17, 73, 4],⟨areaIndex (1,2,3),true,(86057/250000)⟩⟩, .regular ⟨.polynomial 24,[41, 5, 64],⟨areaIndex (3,4,7),false,(313847/500000)⟩⟩,
   .regular ⟨.polynomial 14,[65, 62, 8],⟨areaIndex (2,4,8),true,(398701/1000000)⟩⟩, .regular ⟨.polynomial 25,[66, 62, 5],⟨areaIndex (2,4,9),true,(284553/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[60, 58, 10],⟨areaIndex (3,4,7),true,(398701/1000000)⟩⟩, .regular ⟨.polynomial 16,[4],⟨areaIndex (1,2,5),true,(86057/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[20, 66, 22, 13, 6, 70, 59],⟨areaIndex (3,7,9),true,(26647/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[54, 62, 86, 89, 20, 80, 19],⟨areaIndex (1,7,8),true,(57043/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(57043/500000)⟩, ⟨areaIndex (3,7,9),true,(26647/200000)⟩, ⟨areaIndex (1,2,5),true,(86057/250000)⟩,
   ⟨areaIndex (3,4,7),true,(398701/1000000)⟩, ⟨areaIndex (2,4,9),true,(284553/1000000)⟩, ⟨areaIndex (2,4,8),true,(398701/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(313847/500000)⟩, ⟨areaIndex (1,2,3),true,(86057/250000)⟩, ⟨areaIndex (0,3,9),true,(183833/500000)⟩,
   ⟨areaIndex (0,2,8),true,(356451/1000000)⟩, ⟨areaIndex (4,7,9),true,(98553/1000000)⟩, ⟨areaIndex (0,3,7),true,(145337/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[54, 1, 86, 11, 98, 7, 84],⟨areaIndex (1,2,7),true,(24857/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[53, 13, 82, 0, 95, 10, 91],⟨areaIndex (0,7,8),true,(19607/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[52, 70, 2, 1, 18, 74, 63],⟨areaIndex (3,7,9),true,(27147/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[51, 6, 74, 15, 101, 100, 99],⟨areaIndex (0,1,7),true,(54249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[52, 7, 75, 16, 6, 86, 82],⟨areaIndex (1,5,7),true,(28959/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[32, 19, 73, 76, 97, 14],⟨areaIndex (0,2,7),true,(111099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[12, 20, 68, 70, 78, 10, 73],⟨areaIndex (2,8,9),true,(6069/50000)⟩⟩, .regular ⟨.polynomial 18,[1, 5, 75],⟨areaIndex (0,2,8),true,(72191/200000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 8, 76],⟨areaIndex (1,2,8),true,(331371/1000000)⟩⟩, .regular ⟨.polynomial 19,[90, 84, 6],⟨areaIndex (1,3,9),true,(64347/200000)⟩⟩,
   .regular ⟨.polynomial 2,[102, 78, 2, 81, 37],⟨areaIndex (0,2,7),true,(27947/250000)⟩⟩, .regular ⟨.polynomial 7,[82, 55, 79, 94, 16, 92, 63],⟨areaIndex (4,7,8),true,(107937/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(107937/500000)⟩, ⟨areaIndex (0,2,7),true,(27947/250000)⟩, ⟨areaIndex (1,3,9),true,(64347/200000)⟩,
   ⟨areaIndex (1,2,8),true,(331371/1000000)⟩, ⟨areaIndex (0,2,8),true,(72191/200000)⟩, ⟨areaIndex (2,8,9),true,(6069/50000)⟩,
   ⟨areaIndex (0,2,7),true,(111099/1000000)⟩, ⟨areaIndex (1,5,7),true,(28959/100000)⟩, ⟨areaIndex (0,1,7),true,(54249/500000)⟩,
   ⟨areaIndex (3,7,9),true,(27147/200000)⟩, ⟨areaIndex (0,7,8),true,(19607/125000)⟩, ⟨areaIndex (1,2,7),true,(24857/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 27,[25, 56, 80, 94, 81, 93, 64],⟨areaIndex (5,7,8),true,(230273/1000000)⟩⟩, .regular ⟨.polynomial 28,[81, 3, 6, 94, 80, 57, 65],⟨areaIndex (7,8,9),true,(97481/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[79, 13, 92, 26, 96, 85, 63],⟨areaIndex (2,5,7),true,(107683/1000000)⟩⟩, .regular ⟨.polynomial 8,[98, 83, 79, 14, 59, 86, 43],⟨areaIndex (2,3,7),true,(66097/500000)⟩⟩,
   .regular ⟨.polynomial 23,[5, 14, 84],⟨areaIndex (0,2,8),true,(90411/250000)⟩⟩, .regular ⟨.polynomial 12,[16, 98, 1],⟨areaIndex (1,2,3),true,(349479/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[89, 86, 6],⟨areaIndex (2,4,8),true,(200937/500000)⟩⟩, .regular ⟨.polynomial 29,[4, 87, 6],⟨areaIndex (2,5,8),true,(107739/250000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 87, 80],⟨areaIndex (2,5,9),true,(293683/1000000)⟩⟩, .regular ⟨.polynomial 15,[85, 83, 9],⟨areaIndex (3,4,7),true,(200937/500000)⟩⟩,
   .regular ⟨.polynomial 16,[4],⟨areaIndex (1,2,5),true,(349479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[78, 86, 110, 113, 19, 104, 18],⟨areaIndex (1,7,8),true,(58243/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(58243/500000)⟩, ⟨areaIndex (1,2,5),true,(349479/1000000)⟩, ⟨areaIndex (3,4,7),true,(200937/500000)⟩,
   ⟨areaIndex (2,5,9),true,(293683/1000000)⟩, ⟨areaIndex (2,5,8),true,(107739/250000)⟩, ⟨areaIndex (2,4,8),true,(200937/500000)⟩,
   ⟨areaIndex (1,2,3),true,(349479/1000000)⟩, ⟨areaIndex (0,2,8),true,(90411/250000)⟩, ⟨areaIndex (2,3,7),true,(66097/500000)⟩,
   ⟨areaIndex (2,5,7),true,(107683/1000000)⟩, ⟨areaIndex (7,8,9),true,(97481/1000000)⟩, ⟨areaIndex (5,7,8),true,(230273/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[77, 10, 110, 22, 122, 15, 108],⟨areaIndex (1,2,7),true,(125931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[77, 9, 106, 0, 119, 8, 115],⟨areaIndex (0,7,8),true,(78929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[76, 94, 2, 1, 16, 98, 87],⟨areaIndex (3,7,9),true,(68483/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[75, 5, 98, 11, 125, 124, 123],⟨areaIndex (0,1,7),true,(3391/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[76, 6, 99, 12, 5, 110, 106],⟨areaIndex (1,5,7),true,(36617/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[77, 7, 100, 13, 59, 94],⟨areaIndex (3,5,7),false,(652913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[57, 18, 98, 101, 122, 13],⟨areaIndex (0,2,7),true,(111893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[1, 18, 93, 94, 103, 10, 98],⟨areaIndex (2,8,9),true,(24317/200000)⟩⟩,
   .regular ⟨.polynomial 18,[1, 6, 100],⟨areaIndex (0,2,8),true,(362751/1000000)⟩⟩, .regular ⟨.polynomial 26,[8, 9, 101],⟨areaIndex (1,2,8),true,(335417/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[115, 109, 7],⟨areaIndex (1,3,9),true,(161483/500000)⟩⟩, .regular ⟨.polynomial 2,[127, 103, 2, 106, 62],⟨areaIndex (0,2,7),true,(56031/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(56031/500000)⟩, ⟨areaIndex (1,3,9),true,(161483/500000)⟩, ⟨areaIndex (1,2,8),true,(335417/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(362751/1000000)⟩, ⟨areaIndex (2,8,9),true,(24317/200000)⟩, ⟨areaIndex (0,2,7),true,(111893/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(652913/1000000)⟩, ⟨areaIndex (1,5,7),true,(36617/125000)⟩, ⟨areaIndex (0,1,7),true,(3391/31250)⟩,
   ⟨areaIndex (3,7,9),true,(68483/500000)⟩, ⟨areaIndex (0,7,8),true,(78929/500000)⟩, ⟨areaIndex (1,2,7),true,(125931/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 7,[107, 80, 104, 119, 17, 117, 88],⟨areaIndex (4,7,8),true,(108217/500000)⟩⟩, .regular ⟨.polynomial 27,[22, 81, 105, 119, 17, 118, 89],⟨areaIndex (5,7,8),true,(1153/5000)⟩⟩,
   .regular ⟨.polynomial 28,[106, 3, 6, 119, 105, 82, 90],⟨areaIndex (7,8,9),true,(48867/500000)⟩⟩, .regular ⟨.polynomial 20,[104, 14, 117, 23, 121, 110, 88],⟨areaIndex (2,5,7),true,(21587/200000)⟩⟩,
   .regular ⟨.polynomial 8,[123, 108, 104, 15, 84, 111, 68],⟨areaIndex (2,3,7),true,(16553/125000)⟩⟩, .regular ⟨.polynomial 23,[5, 15, 109],⟨areaIndex (0,2,8),true,(9073/25000)⟩⟩,
   .regular ⟨.polynomial 12,[17, 123, 1],⟨areaIndex (1,2,3),true,(70271/200000)⟩⟩, .regular ⟨.polynomial 14,[114, 111, 6],⟨areaIndex (2,4,8),true,(201217/500000)⟩⟩,
   .regular ⟨.polynomial 29,[4, 112, 6],⟨areaIndex (2,5,8),true,(86307/200000)⟩⟩, .regular ⟨.polynomial 30,[5, 112, 105],⟨areaIndex (2,5,9),true,(58787/200000)⟩⟩,
   .regular ⟨.polynomial 15,[110, 108, 9],⟨areaIndex (3,4,7),true,(201217/500000)⟩⟩, .regular ⟨.polynomial 16,[4],⟨areaIndex (1,2,5),true,(70271/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(70271/200000)⟩, ⟨areaIndex (3,4,7),true,(201217/500000)⟩, ⟨areaIndex (2,5,9),true,(58787/200000)⟩,
   ⟨areaIndex (2,5,8),true,(86307/200000)⟩, ⟨areaIndex (2,4,8),true,(201217/500000)⟩, ⟨areaIndex (1,2,3),true,(70271/200000)⟩,
   ⟨areaIndex (0,2,8),true,(9073/25000)⟩, ⟨areaIndex (2,3,7),true,(16553/125000)⟩, ⟨areaIndex (2,5,7),true,(21587/200000)⟩,
   ⟨areaIndex (7,8,9),true,(48867/500000)⟩, ⟨areaIndex (5,7,8),true,(1153/5000)⟩, ⟨areaIndex (4,7,8),true,(108217/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[103, 111, 135, 138, 20, 129, 19],⟨areaIndex (1,7,8),true,(58429/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[102, 10, 135, 23, 147, 15, 133],⟨areaIndex (1,2,7),true,(12649/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[102, 9, 131, 0, 144, 8, 140],⟨areaIndex (0,7,8),true,(79057/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[101, 119, 2, 1, 16, 123, 112],⟨areaIndex (3,7,9),true,(137203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[100, 5, 123, 11, 150, 149, 148],⟨areaIndex (0,1,7),true,(27129/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[101, 6, 124, 12, 5, 135, 131],⟨areaIndex (1,5,7),true,(146989/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[102, 7, 125, 13, 84, 119],⟨areaIndex (3,5,7),false,(652643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[82, 18, 123, 126, 147, 13],⟨areaIndex (0,2,7),true,(14011/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[1, 18, 118, 119, 128, 10, 123],⟨areaIndex (2,8,9),true,(3801/31250)⟩⟩, .regular ⟨.polynomial 18,[1, 6, 125],⟨areaIndex (0,2,8),true,(181601/500000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 9, 126],⟨areaIndex (1,2,8),true,(84087/250000)⟩⟩, .regular ⟨.polynomial 19,[140, 134, 7],⟨areaIndex (1,3,9),true,(323203/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(323203/1000000)⟩, ⟨areaIndex (1,2,8),true,(84087/250000)⟩, ⟨areaIndex (0,2,8),true,(181601/500000)⟩,
   ⟨areaIndex (2,8,9),true,(3801/31250)⟩, ⟨areaIndex (0,2,7),true,(14011/125000)⟩, ⟨areaIndex (3,5,7),false,(652643/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(146989/500000)⟩, ⟨areaIndex (0,1,7),true,(27129/250000)⟩, ⟨areaIndex (3,7,9),true,(137203/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(79057/500000)⟩, ⟨areaIndex (1,2,7),true,(12649/100000)⟩, ⟨areaIndex (1,7,8),true,(58429/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 2,[152, 128, 2, 131, 87],⟨areaIndex (0,2,7),true,(112131/1000000)⟩⟩, .regular ⟨.polynomial 7,[132, 105, 129, 144, 17, 142, 113],⟨areaIndex (4,7,8),true,(216533/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[22, 106, 130, 144, 17, 143, 114],⟨areaIndex (5,7,8),true,(46151/200000)⟩⟩, .regular ⟨.polynomial 28,[131, 3, 6, 144, 130, 107, 115],⟨areaIndex (7,8,9),true,(12223/125000)⟩⟩,
   .regular ⟨.polynomial 20,[129, 14, 142, 23, 146, 135, 113],⟨areaIndex (2,5,7),true,(54011/500000)⟩⟩, .regular ⟨.polynomial 8,[148, 133, 129, 15, 109, 136, 93],⟨areaIndex (2,3,7),true,(66251/500000)⟩⟩,
   .regular ⟨.polynomial 23,[5, 15, 134],⟨areaIndex (0,2,8),true,(72649/200000)⟩⟩, .regular ⟨.polynomial 12,[17, 148, 1],⟨areaIndex (1,2,3),true,(43999/125000)⟩⟩,
   .regular ⟨.polynomial 14,[139, 136, 6],⟨areaIndex (2,4,8),true,(402533/1000000)⟩⟩, .regular ⟨.polynomial 29,[4, 137, 6],⟨areaIndex (2,5,8),true,(431777/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 137, 130],⟨areaIndex (2,5,9),true,(147011/500000)⟩⟩, .regular ⟨.polynomial 15,[135, 133, 9],⟨areaIndex (3,4,7),true,(402533/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(402533/1000000)⟩, ⟨areaIndex (2,5,9),true,(147011/500000)⟩, ⟨areaIndex (2,5,8),true,(431777/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(402533/1000000)⟩, ⟨areaIndex (1,2,3),true,(43999/125000)⟩, ⟨areaIndex (0,2,8),true,(72649/200000)⟩,
   ⟨areaIndex (2,3,7),true,(66251/500000)⟩, ⟨areaIndex (2,5,7),true,(54011/500000)⟩, ⟨areaIndex (7,8,9),true,(12223/125000)⟩,
   ⟨areaIndex (5,7,8),true,(46151/200000)⟩, ⟨areaIndex (4,7,8),true,(216533/1000000)⟩, ⟨areaIndex (0,2,7),true,(112131/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 16,[4],⟨areaIndex (1,2,5),true,(43999/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[128, 136, 160, 163, 20, 154, 19],⟨areaIndex (1,7,8),true,(58487/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[127, 10, 160, 23, 172, 15, 158],⟨areaIndex (1,2,7),true,(126619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[127, 9, 156, 0, 169, 8, 165],⟨areaIndex (0,7,8),true,(158181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[126, 144, 2, 1, 16, 148, 137],⟨areaIndex (3,7,9),true,(4289/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[125, 5, 148, 11, 175, 174, 173],⟨areaIndex (0,1,7),true,(54259/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[126, 6, 149, 12, 5, 160, 156],⟨areaIndex (1,5,7),true,(294307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[127, 7, 150, 13, 109, 144],⟨areaIndex (3,5,7),false,(652551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[107, 18, 148, 151, 172, 13],⟨areaIndex (0,2,7),true,(56069/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[1, 18, 143, 144, 153, 10, 148],⟨areaIndex (2,8,9),true,(121649/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[1, 6, 150],⟨areaIndex (0,2,8),true,(363319/1000000)⟩⟩, .regular ⟨.polynomial 26,[8, 9, 151],⟨areaIndex (1,2,8),true,(336593/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(336593/1000000)⟩, ⟨areaIndex (0,2,8),true,(363319/1000000)⟩, ⟨areaIndex (2,8,9),true,(121649/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(56069/500000)⟩, ⟨areaIndex (3,5,7),false,(652551/1000000)⟩, ⟨areaIndex (1,5,7),true,(294307/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(54259/500000)⟩, ⟨areaIndex (3,7,9),true,(4289/31250)⟩, ⟨areaIndex (0,7,8),true,(158181/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(126619/1000000)⟩, ⟨areaIndex (1,7,8),true,(58487/500000)⟩, ⟨areaIndex (1,2,5),true,(43999/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 19,[165, 159, 7],⟨areaIndex (1,3,9),true,(20203/62500)⟩⟩, .regular ⟨.polynomial 2,[177, 153, 2, 156, 112],⟨areaIndex (0,2,7),true,(112149/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[157, 130, 154, 169, 17, 167, 138],⟨areaIndex (4,7,8),true,(4331/20000)⟩⟩, .regular ⟨.polynomial 27,[22, 131, 155, 169, 17, 168, 139],⟨areaIndex (5,7,8),true,(46163/200000)⟩⟩,
   .regular ⟨.polynomial 28,[156, 3, 6, 169, 155, 132, 140],⟨areaIndex (7,8,9),true,(19559/200000)⟩⟩, .regular ⟨.polynomial 20,[154, 14, 167, 23, 171, 160, 138],⟨areaIndex (2,5,7),true,(21609/200000)⟩⟩,
   .regular ⟨.polynomial 8,[173, 158, 154, 15, 134, 161, 118],⟨areaIndex (2,3,7),true,(3313/25000)⟩⟩, .regular ⟨.polynomial 23,[5, 15, 159],⟨areaIndex (0,2,8),true,(36333/100000)⟩⟩,
   .regular ⟨.polynomial 12,[17, 173, 1],⟨areaIndex (1,2,3),true,(352139/1000000)⟩⟩, .regular ⟨.polynomial 14,[164, 161, 6],⟨areaIndex (2,4,8),true,(8051/20000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 161, 154],⟨areaIndex (2,5,9),true,(58809/200000)⟩⟩, .regular ⟨.polynomial 15,[159, 157, 8],⟨areaIndex (3,4,7),true,(8051/20000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(8051/20000)⟩, ⟨areaIndex (2,5,9),true,(58809/200000)⟩, ⟨areaIndex (2,4,8),true,(8051/20000)⟩,
   ⟨areaIndex (1,2,3),true,(352139/1000000)⟩, ⟨areaIndex (0,2,8),true,(36333/100000)⟩, ⟨areaIndex (2,3,7),true,(3313/25000)⟩,
   ⟨areaIndex (2,5,7),true,(21609/200000)⟩, ⟨areaIndex (7,8,9),true,(19559/200000)⟩, ⟨areaIndex (5,7,8),true,(46163/200000)⟩,
   ⟨areaIndex (4,7,8),true,(4331/20000)⟩, ⟨areaIndex (0,2,7),true,(112149/1000000)⟩, ⟨areaIndex (1,3,9),true,(20203/62500)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 16,[3],⟨areaIndex (1,2,5),true,(352139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[152, 160, 184, 187, 19, 178, 18],⟨areaIndex (1,7,8),true,(11701/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[151, 9, 184, 22, 196, 14, 182],⟨areaIndex (1,2,7),true,(126653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[151, 8, 180, 0, 193, 7, 189],⟨areaIndex (0,7,8),true,(158199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[150, 168, 2, 1, 15, 172, 161],⟨areaIndex (3,7,9),true,(137257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[149, 5, 172, 10, 4, 183, 179],⟨areaIndex (1,5,7),true,(294381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[150, 6, 173, 11, 132, 167],⟨areaIndex (3,5,7),false,(65253/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[130, 16, 171, 174, 195, 11],⟨areaIndex (0,2,7),true,(112151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[1, 16, 166, 167, 176, 9, 171],⟨areaIndex (2,8,9),true,(121653/1000000)⟩⟩, .regular ⟨.polynomial 18,[1, 5, 173],⟨areaIndex (0,2,8),true,(7267/20000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 8, 174],⟨areaIndex (1,2,8),true,(336663/1000000)⟩⟩, .regular ⟨.polynomial 19,[188, 182, 6],⟨areaIndex (1,3,9),true,(323257/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(323257/1000000)⟩, ⟨areaIndex (1,2,8),true,(336663/1000000)⟩, ⟨areaIndex (0,2,8),true,(7267/20000)⟩,
   ⟨areaIndex (2,8,9),true,(121653/1000000)⟩, ⟨areaIndex (0,2,7),true,(112151/1000000)⟩, ⟨areaIndex (3,5,7),false,(65253/100000)⟩,
   ⟨areaIndex (1,5,7),true,(294381/1000000)⟩, ⟨areaIndex (3,7,9),true,(137257/1000000)⟩, ⟨areaIndex (0,7,8),true,(158199/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(126653/1000000)⟩, ⟨areaIndex (1,7,8),true,(11701/100000)⟩, ⟨areaIndex (1,2,5),true,(352139/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 2,[200, 176, 2, 179, 135],⟨areaIndex (0,2,7),true,(56077/500000)⟩⟩, .regular ⟨.polynomial 7,[180, 153, 177, 192, 15, 190, 161],⟨areaIndex (4,7,8),true,(216553/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[178, 2, 5, 191, 177, 154, 162],⟨areaIndex (7,8,9),true,(48899/500000)⟩⟩, .regular ⟨.polynomial 8,[194, 179, 175, 12, 155, 182, 139],⟨areaIndex (2,3,7),true,(33131/250000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 12, 180],⟨areaIndex (0,2,8),true,(363353/1000000)⟩⟩, .regular ⟨.polynomial 12,[14, 194, 1],⟨areaIndex (1,2,3),true,(352177/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[185, 182, 4],⟨areaIndex (2,4,8),true,(402553/1000000)⟩⟩, .regular ⟨.polynomial 15,[179, 177, 5],⟨areaIndex (3,4,7),true,(402553/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[2],⟨areaIndex (1,2,5),true,(352177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[172, 180, 204, 207, 39, 198, 15],⟨areaIndex (1,7,8),true,(117019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[171, 7, 204, 18, 216, 11, 202],⟨areaIndex (1,2,7),true,(63331/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[171, 7, 200, 0, 213, 6, 209],⟨areaIndex (0,7,8),true,(158203/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(158203/1000000)⟩, ⟨areaIndex (1,2,7),true,(63331/500000)⟩, ⟨areaIndex (1,7,8),true,(117019/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(352177/1000000)⟩, ⟨areaIndex (3,4,7),true,(402553/1000000)⟩, ⟨areaIndex (2,4,8),true,(402553/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(352177/1000000)⟩, ⟨areaIndex (0,2,8),true,(363353/1000000)⟩, ⟨areaIndex (2,3,7),true,(33131/250000)⟩,
   ⟨areaIndex (7,8,9),true,(48899/500000)⟩, ⟨areaIndex (4,7,8),true,(216553/1000000)⟩, ⟨areaIndex (0,2,7),true,(56077/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[168, 4, 191, 8, 3, 202, 198],⟨areaIndex (1,5,7),true,(184/625)⟩⟩, .regular ⟨.polynomial 18,[12, 1, 189],⟨areaIndex (0,2,8),true,(363357/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 4, 190],⟨areaIndex (1,2,8),true,(336681/1000000)⟩⟩, .regular ⟨.polynomial 2,[215, 191, 1, 194, 150],⟨areaIndex (0,2,7),true,(22431/200000)⟩⟩,
   .regular ⟨.polynomial 7,[195, 168, 192, 207, 9, 205, 176],⟨areaIndex (4,7,8),true,(108277/500000)⟩⟩, .regular ⟨.polynomial 8,[208, 193, 189, 6, 169, 196, 153],⟨areaIndex (2,3,7),true,(66263/500000)⟩⟩,
   .regular ⟨.polynomial 23,[2, 6, 194],⟨areaIndex (0,2,8),true,(181679/500000)⟩⟩, .regular ⟨.polynomial 15,[191, 189, 2],⟨areaIndex (3,4,7),true,(201277/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[183, 191, 215, 218, 50, 209, 7],⟨areaIndex (1,7,8),true,(117021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[182, 18, 215, 9, 227, 6, 213],⟨areaIndex (1,2,7),true,(25333/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[182, 4, 211, 0, 224, 3, 220],⟨areaIndex (0,7,8),true,(31641/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[179, 3, 202, 5, 229, 228, 227],⟨areaIndex (0,1,7),true,(108519/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(108519/1000000)⟩, ⟨areaIndex (0,7,8),true,(31641/200000)⟩, ⟨areaIndex (1,2,7),true,(25333/200000)⟩,
   ⟨areaIndex (1,7,8),true,(117021/1000000)⟩, ⟨areaIndex (3,4,7),true,(201277/500000)⟩, ⟨areaIndex (0,2,8),true,(181679/500000)⟩,
   ⟨areaIndex (2,3,7),true,(66263/500000)⟩, ⟨areaIndex (4,7,8),true,(108277/500000)⟩, ⟨areaIndex (0,2,7),true,(22431/200000)⟩,
   ⟨areaIndex (1,2,8),true,(336681/1000000)⟩, ⟨areaIndex (0,2,8),true,(363357/1000000)⟩, ⟨areaIndex (1,5,7),true,(184/625)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 31,[2, 213, 6],⟨areaIndex (1,2,3),true,(352191/1000000)⟩⟩, .regular ⟨.polynomial 26,[3, 4, 201],⟨areaIndex (1,2,8),true,(168343/500000)⟩⟩,
   .regular ⟨.polynomial 16,[1],⟨areaIndex (1,2,5),true,(352191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[188, 24, 221, 4, 233, 1, 219],⟨areaIndex (1,2,7),true,(63333/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[184, 8, 207, 10, 1, 218, 214],⟨areaIndex (1,5,7),true,(294407/1000000)⟩⟩, .regular ⟨.polynomial 26,[1, 8, 205],⟨areaIndex (1,2,8),true,(336687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[193, 201, 225, 228, 6, 219, 1],⟨areaIndex (1,7,8),true,(58511/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(58511/500000)⟩, ⟨areaIndex (1,2,8),true,(336687/1000000)⟩, ⟨areaIndex (1,5,7),true,(294407/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(63333/500000)⟩, ⟨areaIndex (1,2,5),true,(352191/1000000)⟩, ⟨areaIndex (1,2,8),true,(168343/500000)⟩,
   ⟨areaIndex (1,2,3),true,(352191/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (1,2,4),false,(46447/80000)⟩, ⟨areaIndex (1,2,8),true,(336687/1000000)⟩, ⟨areaIndex (1,7,8),true,(58511/500000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state15.contains) = true := by decide +kernel
  intro e he
  exact hb16 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhhlStage1
