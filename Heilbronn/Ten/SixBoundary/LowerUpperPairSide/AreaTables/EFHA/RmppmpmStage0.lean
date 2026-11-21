module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmppmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmppmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((62571/500000),(593731/1000000)), ((53151/500000),(121913/250000)), ((347/500),(423449/500000)), ((214539/500000),(181517/250000)), ((347/500),(423449/500000)), ((141247/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((372039/1000000),(87333/125000)), ((70293/125000),(838441/1000000)), ((7137/62500),(227491/500000)), ((88771/250000),(208857/250000)), ((873223/1000000),(1)), ((125157/1000000),(6698/15625))]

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
   Bracket.fact (2,4,7) true, Bracket.fact (3,5,7) false, Bracket.fact (1,4,7) true,
   Bracket.fact (5,8,9) false, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (1,5,7) false, Bracket.fact (4,7,9) true,
   Bracket.fact (1,5,8) false, Bracket.fact (5,7,9) false, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(403751997119/500000000000)⟩, ⟨areaIndex (3,5,9),false,(158909819291/250000000000)⟩, ⟨areaIndex (3,4,5),false,(27505695359/50000000000)⟩,
   ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (2,4,5),false,(423449/500000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (1,4,5),false,(423449/500000)⟩, ⟨areaIndex (0,4,9),false,(87484759/100000000)⟩, ⟨areaIndex (0,4,5),false,(185228872621/250000000000)⟩,
   ⟨areaIndex (0,3,4),false,(41495401/62500000)⟩, ⟨areaIndex (0,2,4),false,(423449/500000)⟩, ⟨areaIndex (0,2,3),false,(352903470313/500000000000)⟩,
   ⟨areaIndex (0,1,4),false,(350473743413/500000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,5,9),true,(60434261043/500000000000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(22494304641/50000000000)⟩, ⟨areaIndex (2,3,4),true,(76551/500000)⟩,
   ⟨areaIndex (1,5,9),true,(34859506189/125000000000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,5),true,(12467780417/25000000000)⟩, ⟨areaIndex (1,3,4),true,(31438871909/125000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(51587/250000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(54643641333/500000000000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(21004599/62500000)⟩,
   ⟨areaIndex (0,1,7),true,(46516575771/500000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (403751997119/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (158909819291/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (27505695359/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (153/500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (423449/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (153/500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (423449/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (87484759/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (185228872621/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (41495401/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (423449/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (352903470313/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (350473743413/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,9) false true
      [((-1),[2, 13]), ((-1),[5, 12]), ((1),[2, 5])] (60434261043/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (22494304641/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (76551/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (34859506189/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (12467780417/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (31438871909/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (51587/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (54643641333/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (347/500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (21004599/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (46516575771/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,4,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,1,2,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,1,2,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,1,5,7,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,1,4,7,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,1,4,8,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,3,4,8,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 0 4 3 5 8 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 3 5 0 1 4 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 3 5 1 4 7 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 5 8 0 2 4 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 7 8 0 2 3 4

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 7 8 0 3 4 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,1,4,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,4,5,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,4,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (1,5,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (2,4,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (2,5,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (3,4,5,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (3,5,8,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (4,7,8,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (5,7,8,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def terms34 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((874843/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((874843/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation39 : Relation := .fan (0,4,5) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,3,5) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,4,8) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (3,4,5) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (3,5,9) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (4,8,9) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨4,1,5,7,8⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨4,5,7,8,9⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨8,0,2,5,7⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 0 2 1 4 5 9

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 1 4 3 5 8 9

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 2 3 1 4 5 9

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 3 5 4 7 8 9

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 4 7 0 1 2 9

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 5 9 0 1 4 7

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 5 9 0 3 4 8

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 5 9 1 3 4 8

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 5 9 2 3 4 8

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (0,3,5,8)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (2,3,5,8)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (3,4,7,8)

def clause69 : Clause := [(relation69.index facts false).getD []]

def terms70 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause70 : Clause := [(terms70.index facts).getD []]

theorem clause70_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause70).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms70 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms70,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation71 : Relation := .fan (1,3,5) 8

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .fan (1,4,5) 8

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .fan (1,4,8) 7

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .fan (3,4,8) 7

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨2,3,4,8,9⟩

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .plucker ⟨3,2,4,8,9⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .plucker ⟨4,1,2,7,8⟩

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .plucker ⟨4,1,5,8,9⟩

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .plucker ⟨7,1,3,4,8⟩

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .plucker ⟨7,1,3,8,9⟩

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .plucker ⟨7,1,4,8,9⟩

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .plucker ⟨7,3,4,8,9⟩

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .plucker ⟨8,1,2,4,5⟩

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .plucker ⟨8,1,2,4,9⟩

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .plucker ⟨8,1,4,5,7⟩

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .plucker ⟨8,1,4,5,9⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .plucker ⟨8,1,4,7,9⟩

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .plucker ⟨9,1,2,4,5⟩

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .plucker ⟨9,1,2,4,8⟩

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .six 1 2 4 5 8 9

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .six 1 2 4 7 8 9

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .six 1 4 2 3 5 9

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .six 1 4 2 3 8 9

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .six 1 5 4 7 8 9

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .six 1 7 2 3 4 8

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .six 1 7 2 3 8 9

def clause104 : Clause := [(relation104.index facts false).getD []]

def relation105 : Relation := .six 1 7 3 4 5 9

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .six 1 7 3 4 8 9

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .six 1 8 2 4 5 9

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .six 1 9 2 3 4 8

def clause108 : Clause := [(relation108.index facts false).getD []]

def relation109 : Relation := .six 1 9 3 4 7 8

def clause109 : Clause := [(relation109.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   clause34_holds S hbox hs,
   clause35_holds S hbox hs,
   clause36_holds S hbox hs,
   clause37_holds S hs,
   clause38_holds S hs,
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   clause70_holds S hs,
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[51, 45, 35],⟨areaIndex (0,1,4),true,(279033/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 36, 19],⟨areaIndex (1,5,7),false,(330449/500000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 30, 19],⟨areaIndex (2,4,8),false,(330449/500000)⟩⟩, .regular ⟨.polynomial 3,[56, 39, 55, 43, 15],⟨areaIndex (1,2,5),true,(23891/200000)⟩⟩,
   .regular ⟨.polynomial 4,[53, 34, 52, 36, 15],⟨areaIndex (2,4,9),true,(2303/20000)⟩⟩, .regular ⟨.polynomial 5,[45, 35, 44, 37, 8],⟨areaIndex (1,2,3),true,(27311/250000)⟩⟩,
   .regular ⟨.polynomial 6,[55, 41, 51, 46, 18],⟨areaIndex (2,4,7),true,(23891/200000)⟩⟩, .regular ⟨.polynomial 7,[53, 42, 52, 43, 19],⟨areaIndex (4,5,7),true,(25819/200000)⟩⟩,
   .regular ⟨.polynomial 8,[57, 32, 52, 40, 5],⟨areaIndex (0,3,4),true,(157259/500000)⟩⟩, .regular ⟨.polynomial 9,[58, 25, 55, 4, 13],⟨areaIndex (0,4,9),true,(7583/12500)⟩⟩,
   .regular ⟨.polynomial 10,[50, 26, 46, 5, 14],⟨areaIndex (1,4,9),true,(52691/200000)⟩⟩, .regular ⟨.polynomial 11,[46, 27, 0, 3, 17],⟨areaIndex (4,7,9),true,(116369/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(116369/1000000)⟩, ⟨areaIndex (1,4,9),true,(52691/200000)⟩, ⟨areaIndex (0,4,9),true,(7583/12500)⟩,
   ⟨areaIndex (0,3,4),true,(157259/500000)⟩, ⟨areaIndex (4,5,7),true,(25819/200000)⟩, ⟨areaIndex (2,4,7),true,(23891/200000)⟩,
   ⟨areaIndex (1,2,3),true,(27311/250000)⟩, ⟨areaIndex (2,4,9),true,(2303/20000)⟩, ⟨areaIndex (1,2,5),true,(23891/200000)⟩,
   ⟨areaIndex (2,4,8),false,(330449/500000)⟩, ⟨areaIndex (1,5,7),false,(330449/500000)⟩, ⟨areaIndex (0,1,4),true,(279033/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[49, 25, 45, 33, 13],⟨areaIndex (1,5,8),true,(14221/125000)⟩⟩, .regular ⟨.polynomial 13,[49, 27, 0, 5, 11],⟨areaIndex (4,5,8),true,(2997/25000)⟩⟩,
   .regular ⟨.polynomial 14,[50, 27, 47, 0, 14],⟨areaIndex (1,5,8),true,(121329/1000000)⟩⟩, .regular ⟨.polynomial 15,[41, 28, 36, 31, 16],⟨areaIndex (4,5,8),true,(142359/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[64, 39, 6, 46, 19],⟨areaIndex (0,3,9),true,(43517/200000)⟩⟩, .regular ⟨.polynomial 17,[47, 33, 44, 40, 18],⟨areaIndex (2,4,9),true,(59611/500000)⟩⟩,
   .regular ⟨.polynomial 18,[39, 8, 31, 9, 38, 62, 26],⟨areaIndex (3,8,9),true,(37661/250000)⟩⟩, .regular ⟨.polynomial 19,[18, 41, 54, 66, 64, 56, 21],⟨areaIndex (0,1,7),true,(22331/125000)⟩⟩,
   .regular ⟨.polynomial 20,[55, 41, 35, 57, 54, 42, 22],⟨areaIndex (1,7,8),true,(73599/500000)⟩⟩, .regular ⟨.polynomial 21,[70, 34, 3, 63, 69, 5, 28],⟨areaIndex (2,5,8),true,(13029/125000)⟩⟩,
   .regular ⟨.polynomial 22,[72, 37, 54, 63, 71, 41, 31],⟨areaIndex (2,7,8),true,(82867/500000)⟩⟩, .regular ⟨.polynomial 23,[46, 64, 13, 42, 6, 38, 32],⟨areaIndex (7,8,9),true,(803/6250)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(803/6250)⟩, ⟨areaIndex (2,7,8),true,(82867/500000)⟩, ⟨areaIndex (2,5,8),true,(13029/125000)⟩,
   ⟨areaIndex (1,7,8),true,(73599/500000)⟩, ⟨areaIndex (0,1,7),true,(22331/125000)⟩, ⟨areaIndex (3,8,9),true,(37661/250000)⟩,
   ⟨areaIndex (2,4,9),true,(59611/500000)⟩, ⟨areaIndex (0,3,9),true,(43517/200000)⟩, ⟨areaIndex (4,5,8),true,(142359/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(121329/1000000)⟩, ⟨areaIndex (4,5,8),true,(2997/25000)⟩, ⟨areaIndex (1,5,8),true,(14221/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[4, 69, 59],⟨areaIndex (0,1,4),true,(45581/125000)⟩⟩, .regular ⟨.polynomial 25,[69, 67, 9],⟨areaIndex (0,4,5),true,(328359/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[61, 5, 41],⟨areaIndex (1,4,8),true,(166599/500000)⟩⟩, .regular ⟨.polynomial 27,[12, 6, 41],⟨areaIndex (1,5,7),true,(361527/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[21, 5, 43],⟨areaIndex (2,4,8),true,(378189/1000000)⟩⟩, .regular ⟨.polynomial 29,[7, 6, 43],⟨areaIndex (2,5,7),true,(181483/500000)⟩⟩,
   .regular ⟨.polynomial 30,[55, 52, 22],⟨areaIndex (3,4,5),true,(63019/200000)⟩⟩, .regular ⟨.polynomial 31,[52, 12, 44],⟨areaIndex (3,5,9),true,(84161/250000)⟩⟩,
   .regular ⟨.polynomial 32,[47, 20, 8],⟨areaIndex (4,8,9),true,(337849/1000000)⟩⟩, .regular ⟨.polynomial 33,[47, 46, 9],⟨areaIndex (5,7,9),true,(3931/12500)⟩⟩,
   .regular ⟨.polynomial 34,[50],⟨areaIndex (2,5,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 35,[51],⟨areaIndex (3,4,9),false,(180843/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(180843/1000000)⟩, ⟨areaIndex (2,5,9),false,(153/500)⟩, ⟨areaIndex (5,7,9),true,(3931/12500)⟩,
   ⟨areaIndex (4,8,9),true,(337849/1000000)⟩, ⟨areaIndex (3,5,9),true,(84161/250000)⟩, ⟨areaIndex (3,4,5),true,(63019/200000)⟩,
   ⟨areaIndex (2,5,7),true,(181483/500000)⟩, ⟨areaIndex (2,4,8),true,(378189/1000000)⟩, ⟨areaIndex (1,5,7),true,(361527/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(166599/500000)⟩, ⟨areaIndex (0,4,5),true,(328359/1000000)⟩, ⟨areaIndex (0,1,4),true,(45581/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[59],⟨areaIndex (4,5,9),false,(781843/1000000)⟩⟩, .regular ⟨.polynomial 36,[6],⟨areaIndex (3,5,9),false,(139937/250000)⟩⟩,
   .regular ⟨.polynomial 36,[6],⟨areaIndex (3,4,5),false,(538199/1000000)⟩⟩, .regular ⟨.polynomial 37,[13],⟨areaIndex (0,2,5),true,(328359/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[9],⟨areaIndex (2,3,5),false,(136981/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,5, false⟩,[53, 76, 86, 21, 1, 37, 45],⟨areaIndex (2,5,7),false,(112551/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,4,5, false⟩,[54, 77, 87, 22, 16, 78],⟨areaIndex (4,5,7),true,(33911/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,4,9, true⟩,[49, 0, 15, 78, 32, 59],⟨areaIndex (4,7,9),true,(59203/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[50, 28, 29, 17, 38, 76, 75],⟨areaIndex (2,3,8),true,(249547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[49, 2, 15, 38, 98, 20, 97],⟨areaIndex (0,1,7),true,(209423/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[50, 30, 24, 17, 76, 69, 14],⟨areaIndex (3,8,9),true,(201801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[5, 61, 24, 25, 7, 90],⟨areaIndex (0,5,8),true,(105939/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(105939/1000000)⟩, ⟨areaIndex (3,8,9),true,(201801/1000000)⟩, ⟨areaIndex (0,1,7),true,(209423/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(249547/1000000)⟩, ⟨areaIndex (4,7,9),true,(59203/500000)⟩, ⟨areaIndex (4,5,7),true,(33911/250000)⟩,
   ⟨areaIndex (2,5,7),false,(112551/200000)⟩, ⟨areaIndex (2,3,5),false,(136981/200000)⟩, ⟨areaIndex (0,2,5),true,(328359/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(538199/1000000)⟩, ⟨areaIndex (3,5,9),false,(139937/250000)⟩, ⟨areaIndex (4,5,9),false,(781843/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,1,4, true⟩,[10, 61, 1, 69, 86, 54, 37],⟨areaIndex (1,4,8),false,(479921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[11, 62, 2, 70, 81, 53, 31],⟨areaIndex (2,4,8),false,(104047/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[12, 63, 3, 71, 19, 66],⟨areaIndex (4,5,8),true,(167657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,9, false⟩,[13, 64, 4, 72, 74, 14],⟨areaIndex (4,8,9),false,(506591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[15, 65, 19, 1, 101, 12, 100],⟨areaIndex (0,2,8),true,(273503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,5, true⟩,[16, 66, 20, 2, 89, 86],⟨areaIndex (1,5,8),true,(8897/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[17, 67, 21, 3, 83, 81],⟨areaIndex (2,5,8),true,(108469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,4,5, false⟩,[3, 31, 11, 70, 4, 71],⟨areaIndex (4,5,7),true,(166591/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[10, 101, 91],⟨areaIndex (0,1,4),true,(395423/1000000)⟩⟩, .regular ⟨.polynomial 39,[101, 9, 6],⟨areaIndex (0,4,5),true,(91649/250000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 3, 79],⟨areaIndex (2,3,5),true,(56377/125000)⟩⟩, .regular ⟨.polynomial 41,[9, 36, 74],⟨areaIndex (2,4,7),false,(261501/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(261501/1000000)⟩, ⟨areaIndex (2,3,5),true,(56377/125000)⟩, ⟨areaIndex (0,4,5),true,(91649/250000)⟩,
   ⟨areaIndex (0,1,4),true,(395423/1000000)⟩, ⟨areaIndex (4,5,7),true,(166591/1000000)⟩, ⟨areaIndex (2,5,8),true,(108469/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(8897/62500)⟩, ⟨areaIndex (0,2,8),true,(273503/1000000)⟩, ⟨areaIndex (4,8,9),false,(506591/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(167657/1000000)⟩, ⟨areaIndex (2,4,8),false,(104047/200000)⟩, ⟨areaIndex (1,4,8),false,(479921/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 41,[10, 53, 75],⟨areaIndex (2,7,8),false,(15389/50000)⟩⟩, .regular ⟨.polynomial 42,[86, 83, 5],⟨areaIndex (3,4,5),true,(352591/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[83, 15, 75],⟨areaIndex (3,5,9),true,(387801/1000000)⟩⟩, .regular ⟨.polynomial 44,[78, 19, 39],⟨areaIndex (4,8,9),true,(169943/500000)⟩⟩,
   .regular ⟨.polynomial 45,[117, 93, 24, 104, 74],⟨areaIndex (1,2,5),true,(31243/200000)⟩⟩, .regular ⟨.polynomial 46,[25, 47, 113, 94, 75],⟨areaIndex (2,5,9),true,(135781/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[1, 96, 105, 7, 31],⟨areaIndex (1,2,3),true,(3691/20000)⟩⟩, .regular ⟨.polynomial 48,[2, 49, 106, 96, 32],⟨areaIndex (1,2,4),true,(54357/200000)⟩⟩,
   .regular ⟨.polynomial 49,[100, 2, 98, 97, 27],⟨areaIndex (2,4,9),true,(124587/1000000)⟩⟩, .regular ⟨.polynomial 8,[118, 93, 113, 101, 19],⟨areaIndex (0,3,4),true,(199779/500000)⟩⟩,
   .regular ⟨.polynomial 9,[119, 86, 12, 1, 74],⟨areaIndex (0,4,9),true,(124527/200000)⟩⟩, .regular ⟨.polynomial 50,[3, 15, 106, 100, 77],⟨areaIndex (2,4,7),true,(129671/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(129671/1000000)⟩, ⟨areaIndex (0,4,9),true,(124527/200000)⟩, ⟨areaIndex (0,3,4),true,(199779/500000)⟩,
   ⟨areaIndex (2,4,9),true,(124587/1000000)⟩, ⟨areaIndex (1,2,4),true,(54357/200000)⟩, ⟨areaIndex (1,2,3),true,(3691/20000)⟩,
   ⟨areaIndex (2,5,9),true,(135781/1000000)⟩, ⟨areaIndex (1,2,5),true,(31243/200000)⟩, ⟨areaIndex (4,8,9),true,(169943/500000)⟩,
   ⟨areaIndex (3,5,9),true,(387801/1000000)⟩, ⟨areaIndex (3,4,5),true,(352591/1000000)⟩, ⟨areaIndex (2,7,8),false,(15389/50000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 10,[4, 88, 108, 3, 76],⟨areaIndex (1,4,9),true,(324811/1000000)⟩⟩, .regular ⟨.polynomial 51,[111, 88, 108, 97, 24],⟨areaIndex (3,4,7),true,(102803/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[110, 89, 109, 23, 25],⟨areaIndex (4,5,7),true,(166973/1000000)⟩⟩, .regular ⟨.polynomial 11,[110, 91, 2, 0, 81],⟨areaIndex (4,7,9),true,(140249/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[25, 0, 92, 91, 24],⟨areaIndex (4,5,7),true,(8691/50000)⟩⟩, .regular ⟨.polynomial 54,[37, 93, 19, 11, 81],⟨areaIndex (0,5,9),true,(81963/250000)⟩⟩,
   .regular ⟨.polynomial 55,[107, 91, 12, 27, 41],⟨areaIndex (2,5,8),true,(111667/1000000)⟩⟩, .regular ⟨.polynomial 15,[17, 92, 100, 95, 41],⟨areaIndex (4,5,8),true,(173887/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[27, 94, 121, 1, 19],⟨areaIndex (0,5,8),true,(3637/31250)⟩⟩, .regular ⟨.polynomial 57,[120, 18, 114, 111, 46],⟨areaIndex (1,3,9),true,(202617/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[112, 98, 16, 105, 44],⟨areaIndex (2,4,9),true,(17233/125000)⟩⟩, .regular ⟨.polynomial 58,[119, 131, 99, 136, 10, 43, 93],⟨areaIndex (1,5,9),true,(145851/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(145851/500000)⟩, ⟨areaIndex (2,4,9),true,(17233/125000)⟩, ⟨areaIndex (1,3,9),true,(202617/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(3637/31250)⟩, ⟨areaIndex (4,5,8),true,(173887/1000000)⟩, ⟨areaIndex (2,5,8),true,(111667/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(81963/250000)⟩, ⟨areaIndex (4,5,7),true,(8691/50000)⟩, ⟨areaIndex (4,7,9),true,(140249/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(166973/1000000)⟩, ⟨areaIndex (3,4,7),true,(102803/1000000)⟩, ⟨areaIndex (1,4,9),true,(324811/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 59,[105, 11, 97, 122, 21, 57, 90],⟨areaIndex (3,8,9),true,(215861/1000000)⟩⟩, .regular ⟨.polynomial 60,[121, 115, 101, 18, 1, 117, 44],⟨areaIndex (1,4,9),true,(173221/500000)⟩⟩,
   .regular ⟨.polynomial 20,[121, 107, 101, 123, 59, 108, 47],⟨areaIndex (1,7,8),true,(79911/500000)⟩⟩, .regular ⟨.polynomial 61,[102, 24, 23, 109, 11, 108, 48],⟨areaIndex (7,8,9),true,(74989/500000)⟩⟩,
   .regular ⟨.polynomial 62,[141, 12, 127, 133, 136, 123, 28],⟨areaIndex (0,1,9),true,(121819/1000000)⟩⟩, .regular ⟨.polynomial 21,[138, 102, 6, 8, 137, 9, 96],⟨areaIndex (2,5,8),true,(113837/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[33, 56, 125, 12, 135, 6, 53],⟨areaIndex (0,1,7),true,(116373/500000)⟩⟩, .regular ⟨.polynomial 64,[21, 104, 115, 13, 135, 28, 54],⟨areaIndex (0,3,8),true,(210649/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[130, 105, 116, 8, 65, 29, 55],⟨areaIndex (1,3,8),true,(299279/1000000)⟩⟩, .regular ⟨.polynomial 66,[125, 106, 117, 27, 64, 30, 56],⟨areaIndex (2,3,8),true,(254249/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[3, 139, 129],⟨areaIndex (0,1,4),true,(209373/500000)⟩⟩, .regular ⟨.polynomial 67,[3, 14, 116],⟨areaIndex (0,3,5),true,(420033/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(420033/1000000)⟩, ⟨areaIndex (0,1,4),true,(209373/500000)⟩, ⟨areaIndex (2,3,8),true,(254249/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(299279/1000000)⟩, ⟨areaIndex (0,3,8),true,(210649/1000000)⟩, ⟨areaIndex (0,1,7),true,(116373/500000)⟩,
   ⟨areaIndex (2,5,8),true,(113837/1000000)⟩, ⟨areaIndex (0,1,9),true,(121819/1000000)⟩, ⟨areaIndex (7,8,9),true,(74989/500000)⟩,
   ⟨areaIndex (1,7,8),true,(79911/500000)⟩, ⟨areaIndex (1,4,9),true,(173221/500000)⟩, ⟨areaIndex (3,8,9),true,(215861/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 25,[140, 15, 16],⟨areaIndex (0,4,5),true,(383271/1000000)⟩⟩, .regular ⟨.polynomial 26,[132, 10, 112],⟨areaIndex (1,4,8),true,(172911/500000)⟩⟩,
   .regular ⟨.polynomial 27,[44, 11, 112],⟨areaIndex (1,5,7),true,(197587/500000)⟩⟩, .regular ⟨.polynomial 68,[5, 9, 120],⟨areaIndex (2,3,5),true,(230543/500000)⟩⟩,
   .regular ⟨.polynomial 28,[28, 77, 115],⟨areaIndex (2,4,8),true,(77681/200000)⟩⟩, .regular ⟨.polynomial 30,[27, 123, 24],⟨areaIndex (3,4,5),true,(369623/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[28, 121, 117],⟨areaIndex (3,4,8),true,(288803/1000000)⟩⟩, .regular ⟨.polynomial 31,[124, 18, 116],⟨areaIndex (3,5,9),true,(401861/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[119, 28, 16],⟨areaIndex (4,8,9),true,(383227/1000000)⟩⟩, .regular ⟨.polynomial 33,[119, 118, 17],⟨areaIndex (5,7,9),true,(167989/500000)⟩⟩,
   .regular ⟨.polynomial 36,[4],⟨areaIndex (3,5,9),false,(25261/50000)⟩⟩, .regular ⟨.polynomial 36,[3],⟨areaIndex (3,4,5),false,(236491/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(236491/500000)⟩, ⟨areaIndex (3,5,9),false,(25261/50000)⟩, ⟨areaIndex (5,7,9),true,(167989/500000)⟩,
   ⟨areaIndex (4,8,9),true,(383227/1000000)⟩, ⟨areaIndex (3,5,9),true,(401861/1000000)⟩, ⟨areaIndex (3,4,8),true,(288803/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(369623/1000000)⟩, ⟨areaIndex (2,4,8),true,(77681/200000)⟩, ⟨areaIndex (2,3,5),true,(230543/500000)⟩,
   ⟨areaIndex (1,5,7),true,(197587/500000)⟩, ⟨areaIndex (1,4,8),true,(172911/500000)⟩, ⟨areaIndex (0,4,5),true,(383271/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 70,[41],⟨areaIndex (1,2,5),true,(3691/20000)⟩⟩, .regular ⟨.polynomial 37,[12],⟨areaIndex (0,2,5),true,(383271/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[8],⟨areaIndex (2,3,5),false,(630377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[117, 34, 12, 146, 44, 143, 11],⟨areaIndex (2,3,7),true,(6043/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[118, 35, 13, 147, 44, 141],⟨areaIndex (2,4,7),true,(131991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,3,9, true⟩,[119, 36, 14, 148, 31, 136, 9],⟨areaIndex (3,7,9),true,(74707/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,4,9, true⟩,[120, 37, 15, 149, 28, 130],⟨areaIndex (4,7,9),true,(73657/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[121, 35, 61, 17, 48, 147, 15],⟨areaIndex (2,3,8),true,(285321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[122, 36, 62, 18, 155, 33, 50],⟨areaIndex (2,8,9),true,(11801/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[123, 37, 63, 19, 35, 140, 13],⟨areaIndex (3,8,9),true,(120813/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,3,4, false⟩,[69, 133, 31, 153, 156, 15],⟨areaIndex (3,4,7),true,(104703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[8, 140, 29, 3, 124, 11],⟨areaIndex (3,4,8),false,(181467/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(181467/500000)⟩, ⟨areaIndex (3,4,7),true,(104703/1000000)⟩, ⟨areaIndex (3,8,9),true,(120813/500000)⟩,
   ⟨areaIndex (2,8,9),true,(11801/100000)⟩, ⟨areaIndex (2,3,8),true,(285321/1000000)⟩, ⟨areaIndex (4,7,9),true,(73657/500000)⟩,
   ⟨areaIndex (3,7,9),true,(74707/500000)⟩, ⟨areaIndex (2,4,7),true,(131991/1000000)⟩, ⟨areaIndex (2,3,7),true,(6043/31250)⟩,
   ⟨areaIndex (2,3,5),false,(630377/1000000)⟩, ⟨areaIndex (0,2,5),true,(383271/1000000)⟩, ⟨areaIndex (1,2,5),true,(3691/20000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[12, 43, 142, 1, 53, 52, 11],⟨areaIndex (1,2,7),true,(100851/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[13, 44, 143, 2, 39, 35, 37],⟨areaIndex (1,7,9),true,(250617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,1,8, true⟩,[2, 137, 141, 3, 29, 24],⟨areaIndex (1,7,8),true,(165303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,2,8, true⟩,[3, 138, 142, 4, 7, 22],⟨areaIndex (2,7,8),true,(86319/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,8,9, false⟩,[4, 139, 143, 5, 6, 19],⟨areaIndex (7,8,9),true,(32023/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,5, true⟩,[18, 138, 7, 146, 29, 47],⟨areaIndex (0,5,8),true,(137669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,4, true⟩,[19, 139, 8, 147, 164, 132, 40],⟨areaIndex (1,4,8),false,(425037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[20, 140, 9, 148, 16, 157],⟨areaIndex (2,3,8),false,(381181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[21, 141, 10, 149, 160, 132, 45],⟨areaIndex (2,4,8),false,(481547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[22, 142, 11, 150, 21, 93],⟨areaIndex (3,4,8),false,(16607/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[23, 143, 12, 151, 23],⟨areaIndex (3,8,9),false,(15961/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[24, 144, 13, 152, 29, 147],⟨areaIndex (4,5,8),true,(195789/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(195789/1000000)⟩, ⟨areaIndex (3,8,9),false,(15961/50000)⟩, ⟨areaIndex (3,4,8),false,(16607/50000)⟩,
   ⟨areaIndex (2,4,8),false,(481547/1000000)⟩, ⟨areaIndex (2,3,8),false,(381181/1000000)⟩, ⟨areaIndex (1,4,8),false,(425037/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(137669/1000000)⟩, ⟨areaIndex (7,8,9),true,(32023/200000)⟩, ⟨areaIndex (2,7,8),true,(86319/500000)⟩,
   ⟨areaIndex (1,7,8),true,(165303/1000000)⟩, ⟨areaIndex (1,7,9),true,(250617/1000000)⟩, ⟨areaIndex (1,2,7),true,(100851/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,4,9, false⟩,[25, 145, 14, 153, 155, 95],⟨areaIndex (4,8,9),false,(119221/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,1, false⟩,[96, 27, 18, 56, 38, 185, 44],⟨areaIndex (0,1,7),true,(59847/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[97, 147, 29, 2, 66, 25, 173],⟨areaIndex (1,2,8),true,(7957/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,5, true⟩,[98, 148, 30, 3, 171, 51],⟨areaIndex (1,5,8),true,(155599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[99, 149, 31, 4, 165, 70],⟨areaIndex (2,5,8),true,(116553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,3,4, false⟩,[4, 12, 22, 152, 34, 160],⟨areaIndex (3,4,7),true,(2147/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,4,5, false⟩,[5, 13, 23, 153, 6, 154],⟨areaIndex (4,5,7),true,(97911/500000)⟩⟩, .regular ⟨.polynomial 0,[5, 184, 174],⟨areaIndex (0,1,4),true,(106347/250000)⟩⟩,
   .regular ⟨.polynomial 39,[184, 14, 8],⟨areaIndex (0,4,5),true,(213229/500000)⟩⟩, .regular ⟨.polynomial 71,[48, 5, 162],⟨areaIndex (1,3,5),true,(273939/500000)⟩⟩,
   .regular ⟨.polynomial 72,[44, 6, 10],⟨areaIndex (1,4,5),true,(69721/100000)⟩⟩, .regular ⟨.polynomial 73,[178, 20, 158],⟨areaIndex (1,4,8),true,(351303/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(351303/1000000)⟩, ⟨areaIndex (1,4,5),true,(69721/100000)⟩, ⟨areaIndex (1,3,5),true,(273939/500000)⟩,
   ⟨areaIndex (0,4,5),true,(213229/500000)⟩, ⟨areaIndex (0,1,4),true,(106347/250000)⟩, ⟨areaIndex (4,5,7),true,(97911/500000)⟩,
   ⟨areaIndex (3,4,7),true,(2147/20000)⟩, ⟨areaIndex (2,5,8),true,(116553/1000000)⟩, ⟨areaIndex (1,5,8),true,(155599/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(7957/50000)⟩, ⟨areaIndex (0,1,7),true,(59847/250000)⟩, ⟨areaIndex (4,8,9),false,(119221/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 73,[17, 179, 159],⟨areaIndex (1,7,8),false,(239037/1000000)⟩⟩, .regular ⟨.polynomial 40,[29, 8, 166],⟨areaIndex (2,3,5),true,(247437/500000)⟩⟩,
   .regular ⟨.polynomial 2,[45, 9, 14],⟨areaIndex (2,4,5),true,(700747/1000000)⟩⟩, .regular ⟨.polynomial 41,[34, 23, 162],⟨areaIndex (2,4,8),true,(397629/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 170, 9],⟨areaIndex (3,4,5),true,(99043/250000)⟩⟩, .regular ⟨.polynomial 74,[11, 168, 164],⟨areaIndex (3,4,8),true,(5867/20000)⟩⟩,
   .regular ⟨.polynomial 74,[20, 169, 165],⟨areaIndex (3,4,7),false,(7307/50000)⟩⟩, .regular ⟨.polynomial 43,[172, 33, 164],⟨areaIndex (3,5,9),true,(213813/500000)⟩⟩,
   .regular ⟨.polynomial 44,[167, 37, 27],⟨areaIndex (4,8,9),true,(400429/1000000)⟩⟩, .regular ⟨.polynomial 75,[206, 82, 13, 201, 163],⟨areaIndex (0,1,9),true,(61633/500000)⟩⟩,
   .regular ⟨.polynomial 45,[207, 7, 44, 86, 164],⟨areaIndex (1,2,5),true,(199949/1000000)⟩⟩, .regular ⟨.polynomial 46,[45, 72, 203, 8, 165],⟨areaIndex (2,5,9),true,(76409/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(76409/500000)⟩, ⟨areaIndex (1,2,5),true,(199949/1000000)⟩, ⟨areaIndex (0,1,9),true,(61633/500000)⟩,
   ⟨areaIndex (4,8,9),true,(400429/1000000)⟩, ⟨areaIndex (3,5,9),true,(213813/500000)⟩, ⟨areaIndex (3,4,7),false,(7307/50000)⟩,
   ⟨areaIndex (3,4,8),true,(5867/20000)⟩, ⟨areaIndex (3,4,5),true,(99043/250000)⟩, ⟨areaIndex (2,4,8),true,(397629/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(700747/1000000)⟩, ⟨areaIndex (2,3,5),true,(247437/500000)⟩, ⟨areaIndex (1,7,8),false,(239037/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 47,[1, 186, 195, 10, 121],⟨areaIndex (1,2,3),true,(211171/1000000)⟩⟩, .regular ⟨.polynomial 48,[2, 74, 196, 10, 122],⟨areaIndex (1,2,4),true,(18941/62500)⟩⟩,
   .regular ⟨.polynomial 76,[190, 41, 188, 10, 30],⟨areaIndex (2,4,9),true,(144411/1000000)⟩⟩, .regular ⟨.polynomial 77,[2, 7, 17, 189, 48],⟨areaIndex (1,3,9),true,(224079/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[44, 183, 190, 10, 29],⟨areaIndex (2,3,4),true,(168587/1000000)⟩⟩, .regular ⟨.polynomial 9,[210, 177, 20, 2, 165],⟨areaIndex (0,4,9),true,(40089/62500)⟩⟩,
   .regular ⟨.polynomial 79,[4, 12, 18, 1, 33],⟨areaIndex (1,3,4),true,(61521/200000)⟩⟩, .regular ⟨.polynomial 10,[5, 179, 20, 4, 167],⟨areaIndex (1,4,9),true,(367229/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[6, 179, 199, 16, 37],⟨areaIndex (2,4,7),true,(153313/1000000)⟩⟩, .regular ⟨.polynomial 51,[2, 180, 200, 15, 14],⟨areaIndex (1,4,8),true,(382433/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[3, 181, 201, 16, 39],⟨areaIndex (3,4,7),true,(131491/1000000)⟩⟩, .regular ⟨.polynomial 51,[40, 16, 202, 17, 182],⟨areaIndex (1,3,4),false,(374553/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(374553/1000000)⟩, ⟨areaIndex (3,4,7),true,(131491/1000000)⟩, ⟨areaIndex (1,4,8),true,(382433/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(153313/1000000)⟩, ⟨areaIndex (1,4,9),true,(367229/1000000)⟩, ⟨areaIndex (1,3,4),true,(61521/200000)⟩,
   ⟨areaIndex (0,4,9),true,(40089/62500)⟩, ⟨areaIndex (2,3,4),true,(168587/1000000)⟩, ⟨areaIndex (1,3,9),true,(224079/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(144411/1000000)⟩, ⟨areaIndex (1,2,4),true,(18941/62500)⟩, ⟨areaIndex (1,2,3),true,(211171/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 81,[0, 35, 2, 191, 18],⟨areaIndex (1,4,9),false,(9753/20000)⟩⟩, .regular ⟨.polynomial 82,[3, 185, 5, 37, 36],⟨areaIndex (1,4,5),true,(176829/250000)⟩⟩,
   .regular ⟨.polynomial 83,[9, 185, 5, 20, 19],⟨areaIndex (2,4,8),true,(415033/1000000)⟩⟩, .regular ⟨.polynomial 83,[42, 20, 10, 186, 21],⟨areaIndex (2,4,7),false,(186449/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[1, 195, 13, 22, 39],⟨areaIndex (2,3,4),true,(16977/100000)⟩⟩, .regular ⟨.polynomial 55,[26, 186, 17, 41, 136],⟨areaIndex (2,5,8),true,(60811/500000)⟩⟩,
   .regular ⟨.polynomial 15,[25, 187, 195, 190, 67],⟨areaIndex (4,5,8),true,(50169/250000)⟩⟩, .regular ⟨.polynomial 85,[54, 8, 210, 63, 3],⟨areaIndex (1,3,7),true,(238703/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[0, 191, 211, 195, 25],⟨areaIndex (1,7,8),true,(211087/1000000)⟩⟩, .regular ⟨.polynomial 86,[32, 26, 212, 196, 192],⟨areaIndex (1,3,7),false,(282623/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[1, 64, 56, 197, 0],⟨areaIndex (7,8,9),true,(194063/1000000)⟩⟩, .regular ⟨.polynomial 88,[214, 0, 57, 194, 34],⟨areaIndex (4,7,9),true,(173007/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(173007/1000000)⟩, ⟨areaIndex (7,8,9),true,(194063/1000000)⟩, ⟨areaIndex (1,3,7),false,(282623/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(211087/1000000)⟩, ⟨areaIndex (1,3,7),true,(238703/1000000)⟩, ⟨areaIndex (4,5,8),true,(50169/250000)⟩,
   ⟨areaIndex (2,5,8),true,(60811/500000)⟩, ⟨areaIndex (2,3,4),true,(16977/100000)⟩, ⟨areaIndex (2,4,7),false,(186449/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(415033/1000000)⟩, ⟨areaIndex (1,4,5),true,(176829/250000)⟩, ⟨areaIndex (1,4,9),false,(9753/20000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 89,[199, 0, 66, 195, 29],⟨areaIndex (7,8,9),true,(205181/1000000)⟩⟩, .regular ⟨.polynomial 90,[46, 6, 15, 7, 52],⟨areaIndex (1,5,8),true,(162907/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[47, 29, 16, 65, 53],⟨areaIndex (1,8,9),true,(226053/1000000)⟩⟩, .regular ⟨.polynomial 92,[17, 197, 1, 198, 38],⟨areaIndex (4,5,8),true,(21217/100000)⟩⟩,
   .regular ⟨.polynomial 93,[18, 197, 1, 0, 51],⟨areaIndex (1,5,8),true,(175153/1000000)⟩⟩, .regular ⟨.polynomial 94,[19, 4, 2, 200, 40],⟨areaIndex (4,8,9),true,(83243/200000)⟩⟩,
   .regular ⟨.polynomial 95,[32, 27, 24, 225, 17],⟨areaIndex (0,2,9),true,(158829/1000000)⟩⟩, .regular ⟨.polynomial 96,[226, 203, 103, 28, 18],⟨areaIndex (2,5,9),true,(13671/62500)⟩⟩,
   .regular ⟨.polynomial 97,[227, 2, 5, 29, 19],⟨areaIndex (2,8,9),true,(146319/1000000)⟩⟩, .regular ⟨.polynomial 17,[219, 205, 1, 212, 82],⟨areaIndex (2,4,9),true,(84007/500000)⟩⟩,
   .regular ⟨.polynomial 58,[20, 3, 206, 243, 26, 80, 200],⟨areaIndex (1,5,9),true,(187527/500000)⟩⟩, .regular ⟨.polynomial 98,[7, 230, 204, 33, 5, 36, 154],⟨areaIndex (1,2,8),true,(167729/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(167729/1000000)⟩, ⟨areaIndex (1,5,9),true,(187527/500000)⟩, ⟨areaIndex (2,4,9),true,(84007/500000)⟩,
   ⟨areaIndex (2,8,9),true,(146319/1000000)⟩, ⟨areaIndex (2,5,9),true,(13671/62500)⟩, ⟨areaIndex (0,2,9),true,(158829/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(83243/200000)⟩, ⟨areaIndex (1,5,8),true,(175153/1000000)⟩, ⟨areaIndex (4,5,8),true,(21217/100000)⟩,
   ⟨areaIndex (1,8,9),true,(226053/1000000)⟩, ⟨areaIndex (1,5,8),true,(162907/1000000)⟩, ⟨areaIndex (7,8,9),true,(205181/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 99,[207, 231, 11, 34, 12, 0, 59],⟨areaIndex (1,2,7),true,(209377/1000000)⟩⟩, .regular ⟨.polynomial 100,[41, 35, 5, 30, 223, 23, 82],⟨areaIndex (1,4,9),true,(41667/100000)⟩⟩,
   .regular ⟨.polynomial 101,[76, 36, 5, 31, 224, 28, 25],⟨areaIndex (2,3,8),true,(4928/15625)⟩⟩, .regular ⟨.polynomial 59,[216, 1, 208, 32, 43, 29, 201],⟨areaIndex (3,8,9),true,(272637/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[217, 2, 209, 33, 44, 30, 65],⟨areaIndex (1,4,5),true,(45207/62500)⟩⟩, .regular ⟨.polynomial 102,[212, 6, 16, 0, 17, 12, 64],⟨areaIndex (1,5,7),true,(111973/250000)⟩⟩,
   .regular ⟨.polynomial 103,[25, 21, 48, 5, 3, 233, 20],⟨areaIndex (2,4,8),true,(89581/200000)⟩⟩, .regular ⟨.polynomial 103,[26, 22, 49, 6, 4, 234, 70],⟨areaIndex (1,3,7),true,(131439/500000)⟩⟩,
   .regular ⟨.polynomial 104,[4, 7, 11, 0, 230, 23, 72],⟨areaIndex (1,7,9),true,(302163/1000000)⟩⟩, .regular ⟨.polynomial 105,[52, 0, 49, 236, 224, 3, 23],⟨areaIndex (4,5,9),true,(35583/50000)⟩⟩,
   .regular ⟨.polynomial 106,[69, 24, 6, 237, 225, 25, 1],⟨areaIndex (3,4,8),false,(59433/200000)⟩⟩, .regular ⟨.polynomial 106,[70, 25, 7, 238, 226, 26, 53],⟨areaIndex (1,7,9),false,(76523/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,7,9),false,(76523/250000)⟩, ⟨areaIndex (3,4,8),false,(59433/200000)⟩, ⟨areaIndex (4,5,9),true,(35583/50000)⟩,
   ⟨areaIndex (1,7,9),true,(302163/1000000)⟩, ⟨areaIndex (1,3,7),true,(131439/500000)⟩, ⟨areaIndex (2,4,8),true,(89581/200000)⟩,
   ⟨areaIndex (1,5,7),true,(111973/250000)⟩, ⟨areaIndex (1,4,5),true,(45207/62500)⟩, ⟨areaIndex (3,8,9),true,(272637/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(4928/15625)⟩, ⟨areaIndex (1,4,9),true,(41667/100000)⟩, ⟨areaIndex (1,2,7),true,(209377/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 107,[2, 12, 16, 38, 14, 19, 208],⟨areaIndex (1,8,9),true,(274467/1000000)⟩⟩, .regular ⟨.polynomial 108,[32, 0, 55, 244, 6, 45, 77],⟨areaIndex (1,4,9),true,(91423/200000)⟩⟩,
   .regular ⟨.polynomial 109,[3, 2, 221, 46, 225, 0, 1],⟨areaIndex (3,4,7),false,(100591/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(100591/1000000)⟩, ⟨areaIndex (1,4,9),true,(91423/200000)⟩, ⟨areaIndex (1,8,9),true,(274467/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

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
  have hb15 := replay_sound hs hx hr hb14 steps14_checked
  have hb16 := replay_sound hs hx hr hb15 steps15_checked
  have hb17 := replay_sound hs hx hr hb16 steps16_checked
  have hb18 := replay_sound hs hx hr hb17 steps17_checked
  exact false_of_endpoints (l := 40) (u := 0)
    (index := areaIndex (3,4,7)) (low := (131491/1000000))
    (high := (100591/1000000)) hb18
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmppmpmStage0
