module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmpmpmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(632191/1000000)), ((21139/200000),(533749/1000000)), ((453523/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((60959/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((419827/1000000),(907/1000)), ((194899/1000000),(788443/1000000)), ((39739/200000),(636141/1000000)), ((16981/62500),(833227/1000000)), ((71/100),(1)), ((119863/1000000),(272853/500000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,3,5),false,(957822361/1000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,3),false,(874456293793/1000000000000)⟩,
   ⟨areaIndex (0,1,3),false,(778870028941/1000000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(149929434059/1000000000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (957822361/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (874456293793/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (778870028941/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (149929434059/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (3,5,9) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,3,4,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,5,7,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,0,1,3,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨8,1,2,3,4⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 2 1 3 5 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 3 0 5 7 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 4 3 5 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 4 7 2 3 5 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 5 7 1 3 4 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 5 9 0 1 3 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 5 9 0 2 3 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,1,3,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,2,3,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,3,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,3,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,2,4,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,5,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (2,3,4,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (3,4,7,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (3,5,7,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def terms28 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[(1,3,5),(3,5,9)]), ((-105741/100000),[(1,3,5)]), ((-105741/100000),[(1,5,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 5 1 2 9 3 7 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms33 : SignedPoly := [((1),[(0,5,7),(5,7,9)]), ((1023/1000),[(0,5,7)]), ((-1023/1000),[(0,5,9)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 9) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[(1,3,4),(3,4,9)]), ((-20164/15625),[(1,3,4)]), ((-20164/15625),[(1,4,9)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 4) (b := 1)
        (c := 2) (d := 9) (e := 3) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (38/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation38 : Relation := .fan (0,1,3) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,2,3) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,2,4) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,3,4) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,3,5) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (0,5,7) 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (1,2,4) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (2,3,8) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (5,7,9) 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 4 8 2 3 5 9

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 4 9 1 3 7 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (1,3,7,8)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (3,5,8,9)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (4,5,8,9)

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 0 3 1 2 4 8

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 0 3 1 4 5 8

def clause64 : Clause := [(relation64.index facts false).getD []]

def terms65 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause65 : Clause := [(terms65.index facts).getD []]

theorem clause65_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause65).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms65 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms65,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation66 : Relation := .six 1 8 2 3 5 9

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (1,4,8,9)

def clause67 : Clause := [(relation67.index facts true).getD []]

def terms68 : SignedPoly := [((-1),[(0,1,7),(0,7,9)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,1,9)])]

def clause68 : Clause := [(terms68.index facts).getD []]

theorem clause68_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause68).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms68 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms68,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation69 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .affine (0,3,7,9)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (1,4,7,8)

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .affine (3,7,8,9)

def clause72 : Clause := [(relation72.index facts true).getD []]

def terms73 : SignedPoly := [((-1),[(1,2,4),(1,4,7)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,7)])]

def clause73 : Clause := [(terms73.index facts).getD []]

theorem clause73_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause73).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms73 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms73,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   clause28_holds S hbox hs,
   clause29_holds S hbox hs,
   clause30_holds S hbox hs,
   clause31_holds S hbox hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   clause65_holds S hs,
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   clause68_holds S hs,
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   clause73_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 40, 25],⟨areaIndex (1,4,7),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 1,[6, 40, 37],⟨areaIndex (3,4,8),false,(104461/200000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 42, 26],⟨areaIndex (1,5,7),false,(804171/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 26, 13],⟨areaIndex (3,8,9),false,(628107/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[48, 42, 47, 46, 6],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 5,[46, 41, 44, 42, 10],⟨areaIndex (1,5,8),true,(13143/125000)⟩⟩,
   .regular ⟨.polynomial 6,[59, 46, 57, 48, 15],⟨areaIndex (3,4,7),true,(116179/1000000)⟩⟩, .regular ⟨.polynomial 7,[2, 29, 48, 37, 8],⟨areaIndex (1,3,9),true,(140697/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[31, 28, 30, 29, 4],⟨areaIndex (3,5,7),true,(58263/500000)⟩⟩, .regular ⟨.polynomial 9,[68, 31, 61, 44, 13],⟨areaIndex (0,5,9),true,(26857/250000)⟩⟩,
   .regular ⟨.polynomial 10,[49, 39, 46, 41, 8],⟨areaIndex (1,2,8),true,(19871/200000)⟩⟩, .regular ⟨.polynomial 11,[54, 33, 46, 41, 14],⟨areaIndex (2,5,9),true,(55747/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(55747/500000)⟩, ⟨areaIndex (1,2,8),true,(19871/200000)⟩, ⟨areaIndex (0,5,9),true,(26857/250000)⟩,
   ⟨areaIndex (3,5,7),true,(58263/500000)⟩, ⟨areaIndex (1,3,9),true,(140697/1000000)⟩, ⟨areaIndex (3,4,7),true,(116179/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(13143/125000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (3,8,9),false,(628107/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(804171/1000000)⟩, ⟨areaIndex (3,4,8),false,(104461/200000)⟩, ⟨areaIndex (1,4,7),false,(141661/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[53, 66, 34, 74, 4, 67, 20],⟨areaIndex (1,5,9),true,(162579/1000000)⟩⟩, .regular ⟨.polynomial 13,[60, 5, 24, 74, 3, 53, 17],⟨areaIndex (0,7,9),true,(128347/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 50, 26, 56, 35, 51, 13],⟨areaIndex (3,5,8),true,(120299/1000000)⟩⟩, .regular ⟨.polynomial 15,[48, 29, 3, 8, 45, 33, 15],⟨areaIndex (2,4,7),true,(52907/500000)⟩⟩,
   .regular ⟨.polynomial 16,[58, 28, 52, 7, 55, 34, 13],⟨areaIndex (3,4,8),true,(63/500)⟩⟩, .regular ⟨.polynomial 17,[78, 28, 57, 7, 68, 4, 17],⟨areaIndex (0,1,7),true,(126459/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[75, 29, 50, 8, 69, 6, 18],⟨areaIndex (0,2,7),true,(120623/1000000)⟩⟩, .regular ⟨.polynomial 19,[1, 70, 59],⟨areaIndex (0,1,3),true,(312459/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[1, 71, 52],⟨areaIndex (0,2,3),true,(306623/1000000)⟩⟩, .regular ⟨.polynomial 21,[71, 69, 4],⟨areaIndex (0,3,4),true,(39/125)⟩⟩,
   .regular ⟨.polynomial 22,[72, 68, 7],⟨areaIndex (0,3,5),true,(306299/1000000)⟩⟩, .regular ⟨.polynomial 23,[12, 59, 52],⟨areaIndex (1,2,4),true,(57071/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(57071/200000)⟩, ⟨areaIndex (0,3,5),true,(306299/1000000)⟩, ⟨areaIndex (0,3,4),true,(39/125)⟩,
   ⟨areaIndex (0,2,3),true,(306623/1000000)⟩, ⟨areaIndex (0,1,3),true,(312459/1000000)⟩, ⟨areaIndex (0,2,7),true,(120623/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(126459/1000000)⟩, ⟨areaIndex (3,4,8),true,(63/500)⟩, ⟨areaIndex (2,4,7),true,(52907/500000)⟩,
   ⟨areaIndex (3,5,8),true,(120299/1000000)⟩, ⟨areaIndex (0,7,9),true,(128347/1000000)⟩, ⟨areaIndex (1,5,9),true,(162579/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[18, 58, 36],⟨areaIndex (1,5,7),true,(36393/125000)⟩⟩, .regular ⟨.polynomial 25,[57, 9, 18],⟨areaIndex (2,3,4),true,(314993/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[19, 46, 40],⟨areaIndex (3,4,9),true,(302179/1000000)⟩⟩, .regular ⟨.polynomial 27,[18, 27, 47],⟨areaIndex (5,7,9),false,(604581/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[6],⟨areaIndex (0,1,3),false,(86/125)⟩⟩, .regular ⟨.polynomial 28,[9],⟨areaIndex (0,3,4),false,(687541/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[72],⟨areaIndex (0,1,4),false,(153/500)⟩⟩, .regular ⟨.polynomial 30,[47],⟨areaIndex (3,4,9),false,(601137/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[5],⟨areaIndex (4,5,9),false,(288979/500000)⟩⟩, .regular ⟨.polynomial 31,[59],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[56],⟨areaIndex (3,4,5),false,(186137/1000000)⟩⟩, .support 32 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (105741/100000)⟩ [76, 1] ⟨areaIndex (1,5,9),true,(35477/200000)⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(35477/200000)⟩, ⟨areaIndex (3,4,5),false,(186137/1000000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(288979/500000)⟩, ⟨areaIndex (3,4,9),false,(601137/1000000)⟩, ⟨areaIndex (0,1,4),false,(153/500)⟩,
   ⟨areaIndex (0,3,4),false,(687541/1000000)⟩, ⟨areaIndex (0,1,3),false,(86/125)⟩, ⟨areaIndex (5,7,9),false,(604581/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(302179/1000000)⟩, ⟨areaIndex (2,3,4),true,(314993/1000000)⟩, ⟨areaIndex (1,5,7),true,(36393/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.support 33 ⟨areaIndex (0,5,7), areaIndex (5,7,9), areaIndex (0,5,9), (1023/1000)⟩ [83, 8] ⟨areaIndex (0,5,9),true,(57057/500000)⟩, .regular ⟨.polynomial 34,[32],⟨areaIndex (1,2,5),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[64],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 36,[13],⟨areaIndex (2,4,5),false,(685007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[11, 80, 91, 22, 9, 10],⟨areaIndex (0,4,7),false,(543029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[12, 81, 92, 23, 101, 46],⟨areaIndex (1,4,7),false,(159561/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[13, 82, 93, 24, 101, 46],⟨areaIndex (1,5,7),false,(177477/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[14, 83, 94, 25, 98, 5, 4],⟨areaIndex (2,5,7),false,(317773/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[15, 84, 95, 26, 22, 86],⟨areaIndex (3,4,7),true,(27197/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[16, 85, 96, 27, 22, 86],⟨areaIndex (3,5,7),true,(67607/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[17, 86, 97, 28, 9, 10, 12],⟨areaIndex (5,7,9),false,(534933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[54, 67, 33, 98, 109, 42, 90],⟨areaIndex (1,2,7),true,(47167/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(47167/500000)⟩, ⟨areaIndex (5,7,9),false,(534933/1000000)⟩, ⟨areaIndex (3,5,7),true,(67607/500000)⟩,
   ⟨areaIndex (3,4,7),true,(27197/200000)⟩, ⟨areaIndex (2,5,7),false,(317773/500000)⟩, ⟨areaIndex (1,5,7),false,(177477/250000)⟩,
   ⟨areaIndex (1,4,7),false,(159561/250000)⟩, ⟨areaIndex (0,4,7),false,(543029/1000000)⟩, ⟨areaIndex (2,4,5),false,(685007/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(101183/1000000)⟩, ⟨areaIndex (0,5,9),true,(57057/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[7, 63, 93, 96, 110, 24, 0],⟨areaIndex (1,2,8),true,(126171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[53, 3, 24, 89, 92, 79, 37],⟨areaIndex (2,7,9),true,(94737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[54, 35, 44, 89, 93, 80, 38],⟨areaIndex (2,8,9),true,(98211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[9, 66, 85, 87, 110, 100, 98],⟨areaIndex (0,5,8),true,(60051/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[9, 64, 86, 46, 94, 78, 7],⟨areaIndex (3,4,8),true,(178099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[13, 70, 81, 82, 3, 67, 64],⟨areaIndex (7,8,9),true,(14811/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[10, 66, 81, 82, 87, 8],⟨areaIndex (3,5,8),true,(121339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[23, 69, 75, 10, 50, 31, 98],⟨areaIndex (1,2,7),true,(15503/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[24, 70, 76, 11, 87, 85, 5],⟨areaIndex (2,7,8),true,(61477/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[23, 68, 77, 11, 37, 116, 115],⟨areaIndex (0,1,7),true,(170787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[24, 69, 78, 12, 37, 113, 112],⟨areaIndex (0,2,7),true,(84359/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[25, 69, 78, 4, 24, 27],⟨areaIndex (3,4,8),false,(383017/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(383017/1000000)⟩, ⟨areaIndex (0,2,7),true,(84359/500000)⟩, ⟨areaIndex (0,1,7),true,(170787/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(61477/500000)⟩, ⟨areaIndex (1,2,7),true,(15503/125000)⟩, ⟨areaIndex (3,5,8),true,(121339/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(14811/125000)⟩, ⟨areaIndex (3,4,8),true,(178099/1000000)⟩, ⟨areaIndex (0,5,8),true,(60051/500000)⟩,
   ⟨areaIndex (2,8,9),true,(98211/1000000)⟩, ⟨areaIndex (2,7,9),true,(94737/1000000)⟩, ⟨areaIndex (1,2,8),true,(126171/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[27, 70, 73, 77, 116, 115, 114],⟨areaIndex (0,2,8),true,(122929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[14, 7, 71, 73, 15, 83],⟨areaIndex (3,5,8),true,(144161/1000000)⟩⟩,
   .support 37 ⟨areaIndex (1,3,4), areaIndex (3,4,9), areaIndex (1,4,9), (20164/15625)⟩ [104, 30] ⟨areaIndex (1,4,9),true,(370721/1000000)⟩, .regular ⟨.polynomial 38,[5, 114, 103],⟨areaIndex (0,1,3),true,(356787/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 115, 96],⟨areaIndex (0,2,3),true,(177359/500000)⟩⟩, .regular ⟨.polynomial 40,[4, 113, 94],⟨areaIndex (0,2,4),true,(308929/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[116, 114, 13],⟨areaIndex (0,3,4),true,(364099/1000000)⟩⟩, .regular ⟨.polynomial 42,[117, 15, 5],⟨areaIndex (0,3,5),true,(357263/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[16, 113, 80],⟨areaIndex (0,5,7),true,(153051/500000)⟩⟩, .regular ⟨.polynomial 44,[20, 105, 98],⟨areaIndex (1,2,4),true,(312171/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[102, 13, 91],⟨areaIndex (2,3,8),true,(154477/500000)⟩⟩, .regular ⟨.polynomial 46,[83, 81, 17],⟨areaIndex (5,7,9),true,(38061/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(38061/125000)⟩, ⟨areaIndex (2,3,8),true,(154477/500000)⟩, ⟨areaIndex (1,2,4),true,(312171/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(153051/500000)⟩, ⟨areaIndex (0,3,5),true,(357263/1000000)⟩, ⟨areaIndex (0,3,4),true,(364099/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(308929/1000000)⟩, ⟨areaIndex (0,2,3),true,(177359/500000)⟩, ⟨areaIndex (0,1,3),true,(356787/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(370721/1000000)⟩, ⟨areaIndex (3,5,8),true,(144161/1000000)⟩, ⟨areaIndex (0,2,8),true,(122929/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 47,[134, 121, 131, 6, 41],⟨areaIndex (0,2,5),true,(61077/500000)⟩⟩, .regular ⟨.polynomial 48,[135, 110, 132, 3, 42],⟨areaIndex (1,2,5),true,(63499/500000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 66, 117, 116, 76],⟨areaIndex (1,2,3),true,(60641/500000)⟩⟩, .regular ⟨.polynomial 49,[7, 115, 126, 116, 46],⟨areaIndex (3,5,7),true,(142103/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[118, 109, 82, 41, 80],⟨areaIndex (2,3,4),true,(71191/200000)⟩⟩, .regular ⟨.polynomial 7,[2, 99, 118, 107, 38],⟨areaIndex (1,3,9),true,(163959/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[138, 104, 127, 120, 48],⟨areaIndex (1,4,5),true,(10817/100000)⟩⟩, .regular ⟨.polynomial 52,[6, 101, 11, 67, 40],⟨areaIndex (0,5,9),true,(17173/125000)⟩⟩,
   .regular ⟨.polynomial 53,[6, 102, 121, 68, 41],⟨areaIndex (1,5,9),true,(45621/250000)⟩⟩, .regular ⟨.polynomial 54,[122, 91, 0, 19, 47],⟨areaIndex (1,5,8),true,(115417/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[115, 92, 70, 20, 48],⟨areaIndex (2,5,8),true,(20483/200000)⟩⟩, .regular ⟨.polynomial 56,[7, 93, 105, 95, 36],⟨areaIndex (3,5,8),true,(145359/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(145359/1000000)⟩, ⟨areaIndex (2,5,8),true,(20483/200000)⟩, ⟨areaIndex (1,5,8),true,(115417/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(45621/250000)⟩, ⟨areaIndex (0,5,9),true,(17173/125000)⟩, ⟨areaIndex (1,4,5),true,(10817/100000)⟩,
   ⟨areaIndex (1,3,9),true,(163959/1000000)⟩, ⟨areaIndex (2,3,4),true,(71191/200000)⟩, ⟨areaIndex (3,5,7),true,(142103/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(60641/500000)⟩, ⟨areaIndex (1,2,5),true,(63499/500000)⟩, ⟨areaIndex (0,2,5),true,(61077/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 10,[123, 113, 120, 13, 24],⟨areaIndex (1,2,8),true,(3569/25000)⟩⟩, .regular ⟨.polynomial 11,[128, 107, 4, 115, 88],⟨areaIndex (2,5,9),true,(23159/200000)⟩⟩,
   .regular ⟨.polynomial 57,[108, 115, 0, 33, 116, 103, 47],⟨areaIndex (4,8,9),true,(103433/1000000)⟩⟩, .regular ⟨.polynomial 58,[127, 0, 108, 24, 126, 101, 55],⟨areaIndex (1,7,8),true,(58259/500000)⟩⟩,
   .regular ⟨.polynomial 17,[24, 16, 128, 8, 139, 7, 54],⟨areaIndex (0,1,7),true,(2747/15625)⟩⟩, .regular ⟨.polynomial 19,[0, 140, 129],⟨areaIndex (0,1,3),true,(22613/62500)⟩⟩,
   .regular ⟨.polynomial 22,[140, 38, 6],⟨areaIndex (0,3,5),true,(358461/1000000)⟩⟩, .regular ⟨.polynomial 23,[6, 127, 120],⟨areaIndex (1,2,4),true,(8219/25000)⟩⟩,
   .regular ⟨.polynomial 59,[132, 4, 113],⟨areaIndex (1,3,8),true,(151259/500000)⟩⟩, .regular ⟨.polynomial 24,[11, 5, 105],⟨areaIndex (1,5,7),true,(64987/200000)⟩⟩,
   .regular ⟨.polynomial 60,[10, 60, 104],⟨areaIndex (3,8,9),false,(274389/500000)⟩⟩, .regular ⟨.polynomial 61,[112, 8, 105],⟨areaIndex (4,5,9),true,(289433/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(289433/1000000)⟩, ⟨areaIndex (3,8,9),false,(274389/500000)⟩, ⟨areaIndex (1,5,7),true,(64987/200000)⟩,
   ⟨areaIndex (1,3,8),true,(151259/500000)⟩, ⟨areaIndex (1,2,4),true,(8219/25000)⟩, ⟨areaIndex (0,3,5),true,(358461/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(22613/62500)⟩, ⟨areaIndex (0,1,7),true,(2747/15625)⟩, ⟨areaIndex (1,7,8),true,(58259/500000)⟩,
   ⟨areaIndex (4,8,9),true,(103433/1000000)⟩, ⟨areaIndex (2,5,9),true,(23159/200000)⟩, ⟨areaIndex (1,2,8),true,(3569/25000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 28,[29],⟨areaIndex (0,1,3),false,(635901/1000000)⟩⟩, .regular ⟨.polynomial 28,[7],⟨areaIndex (0,3,4),false,(39887/62500)⟩⟩,
   .regular ⟨.polynomial 30,[2],⟨areaIndex (3,4,9),false,(36919/62500)⟩⟩, .support 33 ⟨areaIndex (0,5,7), areaIndex (5,7,9), areaIndex (0,5,9), (1023/1000)⟩ [30, 52] ⟨areaIndex (0,5,9),true,(146039/1000000)⟩,
   .regular ⟨.polynomial 36,[23],⟨areaIndex (2,4,5),false,(128809/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[4, 141, 152, 12, 70, 3],⟨areaIndex (0,4,7),false,(19851/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[5, 142, 153, 13, 162, 107],⟨areaIndex (1,4,7),false,(123453/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[6, 143, 154, 14, 162, 107],⟨areaIndex (1,5,7),false,(343473/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[7, 144, 155, 15, 31, 30, 65],⟨areaIndex (2,5,7),false,(302633/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[8, 145, 156, 16, 38, 147],⟨areaIndex (3,4,7),true,(77373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[9, 146, 157, 17, 15, 147],⟨areaIndex (3,5,7),true,(153921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[10, 147, 158, 18, 7, 26, 73],⟨areaIndex (5,7,9),false,(101771/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(101771/200000)⟩, ⟨areaIndex (3,5,7),true,(153921/1000000)⟩, ⟨areaIndex (3,4,7),true,(77373/500000)⟩,
   ⟨areaIndex (2,5,7),false,(302633/500000)⟩, ⟨areaIndex (1,5,7),false,(343473/500000)⟩, ⟨areaIndex (1,4,7),false,(123453/200000)⟩,
   ⟨areaIndex (0,4,7),false,(19851/40000)⟩, ⟨areaIndex (2,4,5),false,(128809/200000)⟩, ⟨areaIndex (0,5,9),true,(146039/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(36919/62500)⟩, ⟨areaIndex (0,3,4),false,(39887/62500)⟩, ⟨areaIndex (0,1,3),false,(635901/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[6, 123, 153, 156, 170, 16, 52],⟨areaIndex (1,2,8),true,(71497/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[113, 2, 15, 149, 152, 139, 23],⟨areaIndex (2,7,9),true,(4757/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[7, 125, 22, 146, 169, 159, 41],⟨areaIndex (0,5,8),true,(62553/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[7, 123, 23, 29, 153, 137, 5],⟨areaIndex (3,4,8),true,(92369/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[11, 129, 29, 141, 2, 126, 40],⟨areaIndex (7,8,9),true,(123847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[79, 41, 133, 6, 23, 172, 171],⟨areaIndex (0,1,7),true,(98491/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[80, 42, 134, 7, 49, 41, 168],⟨areaIndex (0,2,7),true,(49421/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[20, 2, 135, 136, 141, 132, 19],⟨areaIndex (4,5,7),true,(7893/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[8, 3, 126, 128, 9, 138],⟨areaIndex (3,5,8),true,(19371/125000)⟩⟩, .support 37 ⟨areaIndex (1,3,4), areaIndex (3,4,9), areaIndex (1,4,9), (20164/15625)⟩ [159, 18] ⟨areaIndex (1,4,9),true,(94083/250000)⟩,
   .regular ⟨.polynomial 38,[4, 169, 158],⟨areaIndex (0,1,3),true,(191491/500000)⟩⟩, .regular ⟨.polynomial 39,[4, 170, 151],⟨areaIndex (0,2,3),true,(95921/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(95921/250000)⟩, ⟨areaIndex (0,1,3),true,(191491/500000)⟩, ⟨areaIndex (1,4,9),true,(94083/250000)⟩,
   ⟨areaIndex (3,5,8),true,(19371/125000)⟩, ⟨areaIndex (4,5,7),true,(7893/62500)⟩, ⟨areaIndex (0,2,7),true,(49421/250000)⟩,
   ⟨areaIndex (0,1,7),true,(98491/500000)⟩, ⟨areaIndex (7,8,9),true,(123847/1000000)⟩, ⟨areaIndex (3,4,8),true,(92369/500000)⟩,
   ⟨areaIndex (0,5,8),true,(62553/500000)⟩, ⟨areaIndex (2,7,9),true,(4757/50000)⟩, ⟨areaIndex (1,2,8),true,(71497/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 41,[170, 168, 8],⟨areaIndex (0,3,4),true,(185369/500000)⟩⟩, .regular ⟨.polynomial 42,[171, 10, 4],⟨areaIndex (0,3,5),true,(186537/500000)⟩⟩,
   .regular ⟨.polynomial 43,[11, 167, 134],⟨areaIndex (0,5,7),true,(155553/500000)⟩⟩, .regular ⟨.polynomial 44,[14, 159, 152],⟨areaIndex (1,2,4),true,(164497/500000)⟩⟩,
   .regular ⟨.polynomial 46,[136, 134, 11],⟨areaIndex (5,7,9),true,(309847/1000000)⟩⟩, .regular ⟨.polynomial 48,[187, 46, 184, 1, 94],⟨areaIndex (1,2,5),true,(132863/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[7, 47, 185, 168, 130],⟨areaIndex (0,1,4),true,(107021/1000000)⟩⟩, .regular ⟨.polynomial 4,[3, 49, 170, 169, 129],⟨areaIndex (1,2,3),true,(66243/500000)⟩⟩,
   .regular ⟨.polynomial 6,[7, 168, 179, 170, 31],⟨areaIndex (3,4,7),true,(155717/1000000)⟩⟩, .regular ⟨.polynomial 49,[7, 169, 180, 170, 32],⟨areaIndex (3,5,7),true,(78029/500000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 152, 171, 160, 91],⟨areaIndex (1,3,9),true,(43133/250000)⟩⟩, .regular ⟨.polynomial 51,[4, 157, 180, 173, 33],⟨areaIndex (1,4,5),true,(14591/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(14591/125000)⟩, ⟨areaIndex (1,3,9),true,(43133/250000)⟩, ⟨areaIndex (3,5,7),true,(78029/500000)⟩,
   ⟨areaIndex (3,4,7),true,(155717/1000000)⟩, ⟨areaIndex (1,2,3),true,(66243/500000)⟩, ⟨areaIndex (0,1,4),true,(107021/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(132863/1000000)⟩, ⟨areaIndex (5,7,9),true,(309847/1000000)⟩, ⟨areaIndex (1,2,4),true,(164497/500000)⟩,
   ⟨areaIndex (0,5,7),true,(155553/500000)⟩, ⟨areaIndex (0,3,5),true,(186537/500000)⟩, ⟨areaIndex (0,3,4),true,(185369/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 53,[6, 154, 173, 46, 93],⟨areaIndex (1,5,9),true,(190263/1000000)⟩⟩, .regular ⟨.polynomial 55,[166, 143, 47, 16, 99],⟨areaIndex (2,5,8),true,(104793/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[4, 144, 156, 146, 26],⟨areaIndex (3,5,8),true,(155359/1000000)⟩⟩, .regular ⟨.polynomial 11,[178, 157, 2, 165, 138],⟨areaIndex (2,5,9),true,(116823/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[12, 186, 165, 17, 172, 16, 38],⟨areaIndex (1,2,8),true,(9979/62500)⟩⟩, .regular ⟨.polynomial 64,[5, 187, 154, 18, 173, 15, 39],⟨areaIndex (1,5,8),true,(25437/200000)⟩⟩,
   .regular ⟨.polynomial 15,[171, 152, 2, 9, 168, 22, 104],⟨areaIndex (2,4,7),true,(120027/1000000)⟩⟩, .regular ⟨.polynomial 57,[161, 168, 3, 27, 169, 156, 100],⟨areaIndex (4,8,9),true,(10449/100000)⟩⟩,
   .regular ⟨.polynomial 58,[180, 0, 161, 22, 47, 154, 41],⟨areaIndex (1,7,8),true,(1927/15625)⟩⟩, .regular ⟨.polynomial 22,[191, 30, 6],⟨areaIndex (0,3,5),true,(74693/200000)⟩⟩,
   .regular ⟨.polynomial 23,[5, 178, 171],⟨areaIndex (1,2,4),true,(5401/15625)⟩⟩, .regular ⟨.polynomial 59,[183, 2, 164],⟨areaIndex (1,3,8),true,(19333/62500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(19333/62500)⟩, ⟨areaIndex (1,2,4),true,(5401/15625)⟩, ⟨areaIndex (0,3,5),true,(74693/200000)⟩,
   ⟨areaIndex (1,7,8),true,(1927/15625)⟩, ⟨areaIndex (4,8,9),true,(10449/100000)⟩, ⟨areaIndex (2,4,7),true,(120027/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(25437/200000)⟩, ⟨areaIndex (1,2,8),true,(9979/62500)⟩, ⟨areaIndex (2,5,9),true,(116823/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(155359/1000000)⟩, ⟨areaIndex (2,5,8),true,(104793/1000000)⟩, ⟨areaIndex (1,5,9),true,(190263/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 24,[6, 3, 156],⟨areaIndex (1,5,7),true,(343513/1000000)⟩⟩, .regular ⟨.polynomial 25,[177, 6, 16],⟨areaIndex (2,3,4),true,(46093/125000)⟩⟩,
   .regular ⟨.polynomial 60,[11, 112, 156],⟨areaIndex (3,8,9),false,(269389/500000)⟩⟩, .regular ⟨.polynomial 61,[164, 7, 157],⟨areaIndex (4,5,9),true,(29049/100000)⟩⟩,
   .regular ⟨.polynomial 28,[27],⟨areaIndex (0,1,3),false,(314631/500000)⟩⟩, .regular ⟨.polynomial 28,[30],⟨areaIndex (0,3,4),false,(308509/500000)⟩⟩,
   .regular ⟨.polynomial 29,[23],⟨areaIndex (1,3,4),false,(892979/1000000)⟩⟩, .regular ⟨.polynomial 30,[3],⟨areaIndex (3,4,9),false,(589647/1000000)⟩⟩,
   .support 65 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [29, 47] ⟨areaIndex (0,2,5),true,(127037/1000000)⟩, .support 33 ⟨areaIndex (0,5,7), areaIndex (5,7,9), areaIndex (0,5,9), (1023/1000)⟩ [30, 45] ⟨areaIndex (0,5,9),true,(156357/1000000)⟩,
   .regular ⟨.polynomial 36,[8],⟨areaIndex (2,4,5),false,(78907/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[6, 195, 206, 41, 213, 162],⟨areaIndex (0,7,9),false,(540727/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,7,9),false,(540727/1000000)⟩, ⟨areaIndex (2,4,5),false,(78907/125000)⟩, ⟨areaIndex (0,5,9),true,(156357/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(127037/1000000)⟩, ⟨areaIndex (3,4,9),false,(589647/1000000)⟩, ⟨areaIndex (1,3,4),false,(892979/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(308509/500000)⟩, ⟨areaIndex (0,1,3),false,(314631/500000)⟩, ⟨areaIndex (4,5,9),true,(29049/100000)⟩,
   ⟨areaIndex (3,8,9),false,(269389/500000)⟩, ⟨areaIndex (2,3,4),true,(46093/125000)⟩, ⟨areaIndex (1,5,7),true,(343513/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[7, 196, 207, 42, 29, 5],⟨areaIndex (1,4,7),false,(153303/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[8, 197, 208, 43, 216, 161],⟨areaIndex (1,5,7),false,(683747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[9, 198, 209, 44, 5, 32, 119],⟨areaIndex (2,5,7),false,(300247/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[10, 199, 210, 45, 38, 201],⟨areaIndex (3,4,7),true,(157359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[11, 200, 211, 46, 18, 201],⟨areaIndex (3,5,7),true,(78881/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[12, 201, 212, 47, 7, 28, 127],⟨areaIndex (5,7,9),false,(125811/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[166, 1, 17, 202, 205, 192, 26],⟨areaIndex (2,7,9),true,(95237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[6, 178, 22, 199, 222, 212, 40],⟨areaIndex (0,5,8),true,(63039/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[6, 176, 23, 26, 206, 190, 4],⟨areaIndex (3,4,8),true,(46679/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[10, 182, 31, 194, 2, 179, 40],⟨areaIndex (7,8,9),true,(31319/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[132, 41, 186, 5, 47, 225, 224],⟨areaIndex (0,1,7),true,(207147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[133, 42, 187, 6, 47, 14, 221],⟨areaIndex (0,2,7),true,(42289/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(42289/200000)⟩, ⟨areaIndex (0,1,7),true,(207147/1000000)⟩, ⟨areaIndex (7,8,9),true,(31319/250000)⟩,
   ⟨areaIndex (3,4,8),true,(46679/250000)⟩, ⟨areaIndex (0,5,8),true,(63039/500000)⟩, ⟨areaIndex (2,7,9),true,(95237/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(125811/250000)⟩, ⟨areaIndex (3,5,7),true,(78881/500000)⟩, ⟨areaIndex (3,4,7),true,(157359/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(300247/500000)⟩, ⟨areaIndex (1,5,7),false,(683747/1000000)⟩, ⟨areaIndex (1,4,7),false,(153303/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[21, 2, 188, 189, 194, 185, 20],⟨areaIndex (4,5,7),true,(127089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[7, 3, 179, 181, 8, 191],⟨areaIndex (3,5,8),true,(78703/500000)⟩⟩,
   .support 37 ⟨areaIndex (1,3,4), areaIndex (3,4,9), areaIndex (1,4,9), (20164/15625)⟩ [212, 18] ⟨areaIndex (1,4,9),true,(3769/10000)⟩, .regular ⟨.polynomial 38,[4, 222, 211],⟨areaIndex (0,1,3),true,(393147/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 223, 204],⟨areaIndex (0,2,3),true,(79489/200000)⟩⟩, .regular ⟨.polynomial 41,[223, 221, 8],⟨areaIndex (0,3,4),true,(93179/250000)⟩⟩,
   .regular ⟨.polynomial 42,[224, 10, 4],⟨areaIndex (0,3,5),true,(94121/250000)⟩⟩, .regular ⟨.polynomial 43,[11, 220, 187],⟨areaIndex (0,5,7),true,(156039/500000)⟩⟩,
   .regular ⟨.polynomial 46,[188, 186, 10],⟨areaIndex (5,7,9),true,(77819/250000)⟩⟩, .regular ⟨.polynomial 48,[239, 45, 236, 34, 146],⟨areaIndex (1,2,5),true,(14053/100000)⟩⟩,
   .regular ⟨.polynomial 62,[6, 46, 237, 220, 182],⟨areaIndex (0,1,4),true,(111529/1000000)⟩⟩, .regular ⟨.polynomial 4,[36, 48, 222, 221, 181],⟨areaIndex (1,2,3),true,(17357/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(17357/125000)⟩, ⟨areaIndex (0,1,4),true,(111529/1000000)⟩, ⟨areaIndex (1,2,5),true,(14053/100000)⟩,
   ⟨areaIndex (5,7,9),true,(77819/250000)⟩, ⟨areaIndex (0,5,7),true,(156039/500000)⟩, ⟨areaIndex (0,3,5),true,(94121/250000)⟩,
   ⟨areaIndex (0,3,4),true,(93179/250000)⟩, ⟨areaIndex (0,2,3),true,(79489/200000)⟩, ⟨areaIndex (0,1,3),true,(393147/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(3769/10000)⟩, ⟨areaIndex (3,5,8),true,(78703/500000)⟩, ⟨areaIndex (4,5,7),true,(127089/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 6,[6, 220, 231, 222, 31],⟨areaIndex (3,4,7),true,(39413/250000)⟩⟩, .regular ⟨.polynomial 49,[6, 221, 232, 222, 32],⟨areaIndex (3,5,7),true,(158209/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 204, 223, 212, 143],⟨areaIndex (1,3,9),true,(88703/500000)⟩⟩, .regular ⟨.polynomial 51,[4, 209, 232, 225, 33],⟨areaIndex (1,4,5),true,(121413/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[6, 206, 225, 48, 145],⟨areaIndex (1,5,9),true,(49229/250000)⟩⟩, .regular ⟨.polynomial 55,[218, 195, 49, 15, 151],⟨areaIndex (2,5,8),true,(105357/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[4, 196, 208, 198, 24],⟨areaIndex (3,5,8),true,(157489/1000000)⟩⟩, .regular ⟨.polynomial 11,[230, 209, 2, 217, 190],⟨areaIndex (2,5,9),true,(117701/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[45, 238, 217, 16, 224, 15, 38],⟨areaIndex (1,2,8),true,(85631/500000)⟩⟩, .regular ⟨.polynomial 64,[5, 239, 206, 17, 225, 14, 39],⟨areaIndex (1,5,8),true,(67151/500000)⟩⟩,
   .regular ⟨.polynomial 66,[212, 1, 2, 46, 220, 0, 151],⟨areaIndex (1,8,9),true,(92477/500000)⟩⟩, .regular ⟨.polynomial 15,[224, 205, 3, 10, 221, 22, 157],⟨areaIndex (2,4,7),true,(24117/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(24117/200000)⟩, ⟨areaIndex (1,8,9),true,(92477/500000)⟩, ⟨areaIndex (1,5,8),true,(67151/500000)⟩,
   ⟨areaIndex (1,2,8),true,(85631/500000)⟩, ⟨areaIndex (2,5,9),true,(117701/1000000)⟩, ⟨areaIndex (3,5,8),true,(157489/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(105357/1000000)⟩, ⟨areaIndex (1,5,9),true,(49229/250000)⟩, ⟨areaIndex (1,4,5),true,(121413/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(88703/500000)⟩, ⟨areaIndex (3,5,7),true,(158209/1000000)⟩, ⟨areaIndex (3,4,7),true,(39413/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 57,[214, 221, 4, 27, 222, 209, 153],⟨areaIndex (4,8,9),true,(4197/40000)⟩⟩, .regular ⟨.polynomial 58,[233, 0, 214, 22, 49, 207, 41],⟨areaIndex (1,7,8),true,(124781/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[244, 30, 7],⟨areaIndex (0,3,5),true,(376567/1000000)⟩⟩, .regular ⟨.polynomial 23,[6, 231, 224],⟨areaIndex (1,2,4),true,(178631/500000)⟩⟩,
   .regular ⟨.polynomial 59,[236, 2, 217],⟨areaIndex (1,3,8),true,(310781/1000000)⟩⟩, .regular ⟨.polynomial 67,[233, 6, 4],⟨areaIndex (1,4,9),true,(382879/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[8, 4, 210],⟨areaIndex (1,5,7),true,(352083/1000000)⟩⟩, .regular ⟨.polynomial 25,[231, 7, 18],⟨areaIndex (2,3,4),true,(371237/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[13, 166, 210],⟨areaIndex (3,8,9),false,(67081/125000)⟩⟩, .regular ⟨.polynomial 61,[218, 8, 211],⟨areaIndex (4,5,9),true,(11637/40000)⟩⟩,
   .regular ⟨.polynomial 28,[28],⟨areaIndex (0,1,3),false,(156821/250000)⟩⟩, .regular ⟨.polynomial 28,[31],⟨areaIndex (0,3,4),false,(606853/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(606853/1000000)⟩, ⟨areaIndex (0,1,3),false,(156821/250000)⟩, ⟨areaIndex (4,5,9),true,(11637/40000)⟩,
   ⟨areaIndex (3,8,9),false,(67081/125000)⟩, ⟨areaIndex (2,3,4),true,(371237/1000000)⟩, ⟨areaIndex (1,5,7),true,(352083/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(382879/1000000)⟩, ⟨areaIndex (1,3,8),true,(310781/1000000)⟩, ⟨areaIndex (1,2,4),true,(178631/500000)⟩,
   ⟨areaIndex (0,3,5),true,(376567/1000000)⟩, ⟨areaIndex (1,7,8),true,(124781/1000000)⟩, ⟨areaIndex (4,8,9),true,(4197/40000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 29,[25],⟨areaIndex (1,3,4),false,(888471/1000000)⟩⟩, .regular ⟨.polynomial 30,[3],⟨areaIndex (3,4,9),false,(147303/250000)⟩⟩,
   .support 65 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [30, 47] ⟨areaIndex (0,2,5),true,(12889/100000)⟩, .support 68 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [40, 51] ⟨areaIndex (0,1,9),true,(19531/200000)⟩,
   .support 33 ⟨areaIndex (0,5,7), areaIndex (5,7,9), areaIndex (0,5,9), (1023/1000)⟩ [32, 46] ⟨areaIndex (0,5,9),true,(158557/1000000)⟩, .regular ⟨.polynomial 36,[9],⟨areaIndex (2,4,5),false,(628763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[7, 250, 261, 43, 2, 217],⟨areaIndex (0,7,9),false,(26963/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[8, 251, 262, 44, 32, 6],⟨areaIndex (1,4,7),false,(60849/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[9, 252, 263, 45, 271, 216],⟨areaIndex (1,5,7),false,(682781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[10, 253, 264, 46, 6, 35, 174],⟨areaIndex (2,5,7),false,(149529/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[11, 254, 265, 47, 40, 256],⟨areaIndex (3,4,7),true,(158149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[12, 255, 266, 48, 20, 256],⟨areaIndex (3,5,7),true,(496/3125)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(496/3125)⟩, ⟨areaIndex (3,4,7),true,(158149/1000000)⟩, ⟨areaIndex (2,5,7),false,(149529/250000)⟩,
   ⟨areaIndex (1,5,7),false,(682781/1000000)⟩, ⟨areaIndex (1,4,7),false,(60849/100000)⟩, ⟨areaIndex (0,7,9),false,(26963/50000)⟩,
   ⟨areaIndex (2,4,5),false,(628763/1000000)⟩, ⟨areaIndex (0,5,9),true,(158557/1000000)⟩, ⟨areaIndex (0,1,9),true,(19531/200000)⟩,
   ⟨areaIndex (0,2,5),true,(12889/100000)⟩, ⟨areaIndex (3,4,9),false,(147303/250000)⟩, ⟨areaIndex (1,3,4),false,(888471/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[13, 256, 267, 49, 7, 31, 182],⟨areaIndex (5,7,9),false,(501037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[221, 1, 18, 257, 260, 247, 29],⟨areaIndex (2,7,9),true,(95319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[222, 2, 19, 258, 35, 240],⟨areaIndex (3,7,9),true,(4681/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[7, 234, 25, 255, 278, 268, 43],⟨areaIndex (0,5,8),true,(126483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[7, 232, 26, 30, 262, 246, 5],⟨areaIndex (3,4,8),true,(7507/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[11, 238, 35, 250, 3, 235, 44],⟨areaIndex (7,8,9),true,(31407/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[188, 45, 3, 6, 50, 281, 14],⟨areaIndex (0,1,7),true,(26579/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[189, 46, 4, 7, 50, 16, 277],⟨areaIndex (0,2,7),true,(108831/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[23, 2, 5, 245, 250, 241, 22],⟨areaIndex (4,5,7),true,(127299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[8, 3, 235, 237, 9, 247],⟨areaIndex (3,5,8),true,(158277/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[3, 277, 266],⟨areaIndex (0,1,3),true,(49829/125000)⟩⟩, .regular ⟨.polynomial 39,[3, 278, 259],⟨areaIndex (0,2,3),true,(201831/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(201831/500000)⟩, ⟨areaIndex (0,1,3),true,(49829/125000)⟩, ⟨areaIndex (3,5,8),true,(158277/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(127299/1000000)⟩, ⟨areaIndex (0,2,7),true,(108831/500000)⟩, ⟨areaIndex (0,1,7),true,(26579/125000)⟩,
   ⟨areaIndex (7,8,9),true,(31407/250000)⟩, ⟨areaIndex (3,4,8),true,(7507/40000)⟩, ⟨areaIndex (0,5,8),true,(126483/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(4681/50000)⟩, ⟨areaIndex (2,7,9),true,(95319/1000000)⟩, ⟨areaIndex (5,7,9),false,(501037/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 41,[278, 276, 7],⟨areaIndex (0,3,4),true,(14947/40000)⟩⟩, .regular ⟨.polynomial 42,[279, 9, 3],⟨areaIndex (0,3,5),true,(2361/6250)⟩⟩,
   .regular ⟨.polynomial 43,[10, 275, 242],⟨areaIndex (0,5,7),true,(312483/1000000)⟩⟩, .regular ⟨.polynomial 46,[243, 241, 9],⟨areaIndex (5,7,9),true,(77907/250000)⟩⟩,
   .regular ⟨.polynomial 48,[294, 48, 291, 36, 201],⟨areaIndex (1,2,5),true,(145479/1000000)⟩⟩, .regular ⟨.polynomial 62,[6, 49, 292, 275, 237],⟨areaIndex (0,1,4),true,(57031/500000)⟩⟩,
   .regular ⟨.polynomial 4,[38, 51, 277, 276, 236],⟨areaIndex (1,2,3),true,(143041/1000000)⟩⟩, .regular ⟨.polynomial 6,[6, 275, 286, 277, 32],⟨areaIndex (3,4,7),true,(158291/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[6, 276, 287, 277, 33],⟨areaIndex (3,5,7),true,(158897/1000000)⟩⟩, .regular ⟨.polynomial 7,[2, 259, 278, 267, 198],⟨areaIndex (1,3,9),true,(180609/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[4, 264, 287, 280, 34],⟨areaIndex (1,4,5),true,(24767/200000)⟩⟩, .regular ⟨.polynomial 53,[6, 261, 280, 51, 200],⟨areaIndex (1,5,9),true,(100687/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(100687/500000)⟩, ⟨areaIndex (1,4,5),true,(24767/200000)⟩, ⟨areaIndex (1,3,9),true,(180609/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(158897/1000000)⟩, ⟨areaIndex (3,4,7),true,(158291/1000000)⟩, ⟨areaIndex (1,2,3),true,(143041/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(57031/500000)⟩, ⟨areaIndex (1,2,5),true,(145479/1000000)⟩, ⟨areaIndex (5,7,9),true,(77907/250000)⟩,
   ⟨areaIndex (0,5,7),true,(312483/1000000)⟩, ⟨areaIndex (0,3,5),true,(2361/6250)⟩, ⟨areaIndex (0,3,4),true,(14947/40000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 55,[273, 250, 52, 14, 206],⟨areaIndex (2,5,8),true,(105663/1000000)⟩⟩, .regular ⟨.polynomial 56,[4, 251, 263, 253, 24],⟨areaIndex (3,5,8),true,(15831/100000)⟩⟩,
   .regular ⟨.polynomial 11,[285, 264, 2, 272, 245],⟨areaIndex (2,5,9),true,(11829/100000)⟩⟩, .regular ⟨.polynomial 63,[47, 293, 272, 16, 279, 15, 39],⟨areaIndex (1,2,8),true,(177701/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[5, 294, 261, 17, 280, 14, 40],⟨areaIndex (1,5,8),true,(137959/1000000)⟩⟩, .regular ⟨.polynomial 66,[267, 1, 2, 48, 275, 0, 206],⟨areaIndex (1,8,9),true,(190647/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[279, 260, 3, 10, 276, 21, 212],⟨areaIndex (2,4,7),true,(15103/125000)⟩⟩, .regular ⟨.polynomial 57,[269, 276, 4, 26, 277, 264, 208],⟨areaIndex (4,8,9),true,(26293/250000)⟩⟩,
   .regular ⟨.polynomial 58,[288, 0, 269, 50, 51, 262, 42],⟨areaIndex (1,7,8),true,(25217/200000)⟩⟩, .regular ⟨.polynomial 22,[299, 29, 7],⟨areaIndex (0,3,5),true,(377793/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[6, 286, 279],⟨areaIndex (1,2,4),true,(363701/1000000)⟩⟩, .regular ⟨.polynomial 59,[291, 2, 272],⟨areaIndex (1,3,8),true,(62417/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(62417/200000)⟩, ⟨areaIndex (1,2,4),true,(363701/1000000)⟩, ⟨areaIndex (0,3,5),true,(377793/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(25217/200000)⟩, ⟨areaIndex (4,8,9),true,(26293/250000)⟩, ⟨areaIndex (2,4,7),true,(15103/125000)⟩,
   ⟨areaIndex (1,8,9),true,(190647/1000000)⟩, ⟨areaIndex (1,5,8),true,(137959/1000000)⟩, ⟨areaIndex (1,2,8),true,(177701/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(11829/100000)⟩, ⟨areaIndex (3,5,8),true,(15831/100000)⟩, ⟨areaIndex (2,5,8),true,(105663/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 67,[288, 6, 4],⟨areaIndex (1,4,9),true,(388819/1000000)⟩⟩, .regular ⟨.polynomial 24,[8, 4, 265],⟨areaIndex (1,5,7),true,(89261/250000)⟩⟩,
   .regular ⟨.polynomial 25,[286, 7, 18],⟨areaIndex (2,3,4),true,(74423/200000)⟩⟩, .regular ⟨.polynomial 60,[13, 221, 265],⟨areaIndex (3,8,9),false,(535827/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[273, 8, 266],⟨areaIndex (4,5,9),true,(72793/250000)⟩⟩, .regular ⟨.polynomial 28,[28],⟨areaIndex (0,1,3),false,(25053/40000)⟩⟩,
   .regular ⟨.polynomial 28,[31],⟨areaIndex (0,3,4),false,(75171/125000)⟩⟩, .regular ⟨.polynomial 29,[25],⟨areaIndex (1,3,4),false,(442969/500000)⟩⟩,
   .regular ⟨.polynomial 30,[3],⟨areaIndex (3,4,9),false,(117793/200000)⟩⟩, .support 65 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [30, 47] ⟨areaIndex (0,2,5),true,(129783/1000000)⟩,
   .support 68 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [39, 51] ⟨areaIndex (0,1,9),true,(50273/500000)⟩, .support 33 ⟨areaIndex (0,5,7), areaIndex (5,7,9), areaIndex (0,5,9), (1023/1000)⟩ [32, 46] ⟨areaIndex (0,5,9),true,(159437/1000000)⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(159437/1000000)⟩, ⟨areaIndex (0,1,9),true,(50273/500000)⟩, ⟨areaIndex (0,2,5),true,(129783/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(117793/200000)⟩, ⟨areaIndex (1,3,4),false,(442969/500000)⟩, ⟨areaIndex (0,3,4),false,(75171/125000)⟩,
   ⟨areaIndex (0,1,3),false,(25053/40000)⟩, ⟨areaIndex (4,5,9),true,(72793/250000)⟩, ⟨areaIndex (3,8,9),false,(535827/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(74423/200000)⟩, ⟨areaIndex (1,5,7),true,(89261/250000)⟩, ⟨areaIndex (1,4,9),true,(388819/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 36,[9],⟨areaIndex (2,4,5),false,(125577/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[7, 305, 316, 42, 2, 272],⟨areaIndex (0,7,9),false,(538451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[8, 306, 317, 43, 32, 6],⟨areaIndex (1,4,7),false,(121181/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[9, 307, 318, 44, 326, 271],⟨areaIndex (1,5,7),false,(68231/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[10, 308, 319, 45, 6, 35, 229],⟨areaIndex (2,5,7),false,(74597/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[11, 309, 320, 46, 40, 311],⟨areaIndex (3,4,7),true,(158533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[12, 310, 321, 47, 20, 311],⟨areaIndex (3,5,7),true,(31829/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[13, 311, 322, 48, 7, 31, 237],⟨areaIndex (5,7,9),false,(249903/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[276, 1, 18, 312, 315, 302, 29],⟨areaIndex (2,7,9),true,(763/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[277, 2, 19, 313, 35, 295],⟨areaIndex (3,7,9),true,(94211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[7, 289, 25, 310, 333, 323, 43],⟨areaIndex (0,5,8),true,(3959/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[7, 287, 26, 30, 317, 301, 5],⟨areaIndex (3,4,8),true,(188167/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(188167/1000000)⟩, ⟨areaIndex (0,5,8),true,(3959/31250)⟩, ⟨areaIndex (3,7,9),true,(94211/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(763/8000)⟩, ⟨areaIndex (5,7,9),false,(249903/500000)⟩, ⟨areaIndex (3,5,7),true,(31829/200000)⟩,
   ⟨areaIndex (3,4,7),true,(158533/1000000)⟩, ⟨areaIndex (2,5,7),false,(74597/125000)⟩, ⟨areaIndex (1,5,7),false,(68231/100000)⟩,
   ⟨areaIndex (1,4,7),false,(121181/200000)⟩, ⟨areaIndex (0,7,9),false,(538451/1000000)⟩, ⟨areaIndex (2,4,5),false,(125577/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[11, 293, 35, 305, 3, 290, 44],⟨areaIndex (7,8,9),true,(62867/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[243, 45, 3, 6, 50, 336, 14],⟨areaIndex (0,1,7),true,(8621/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[244, 46, 4, 7, 50, 16, 332],⟨areaIndex (0,2,7),true,(220393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[23, 2, 5, 300, 305, 296, 22],⟨areaIndex (4,5,7),true,(25479/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[8, 3, 290, 292, 9, 302],⟨areaIndex (3,5,8),true,(79373/500000)⟩⟩, .regular ⟨.polynomial 38,[3, 332, 321],⟨areaIndex (0,1,3),true,(16061/40000)⟩⟩,
   .regular ⟨.polynomial 39,[3, 333, 314],⟨areaIndex (0,2,3),true,(406393/1000000)⟩⟩, .regular ⟨.polynomial 41,[333, 331, 7],⟨areaIndex (0,3,4),true,(374167/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[334, 9, 3],⟨areaIndex (0,3,5),true,(189217/500000)⟩⟩, .regular ⟨.polynomial 43,[10, 330, 297],⟨areaIndex (0,5,7),true,(19543/62500)⟩⟩,
   .regular ⟨.polynomial 46,[298, 296, 9],⟨areaIndex (5,7,9),true,(155867/500000)⟩⟩, .regular ⟨.polynomial 48,[349, 48, 346, 36, 256],⟨areaIndex (1,2,5),true,(37043/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(37043/250000)⟩, ⟨areaIndex (5,7,9),true,(155867/500000)⟩, ⟨areaIndex (0,5,7),true,(19543/62500)⟩,
   ⟨areaIndex (0,3,5),true,(189217/500000)⟩, ⟨areaIndex (0,3,4),true,(374167/1000000)⟩, ⟨areaIndex (0,2,3),true,(406393/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(16061/40000)⟩, ⟨areaIndex (3,5,8),true,(79373/500000)⟩, ⟨areaIndex (4,5,7),true,(25479/200000)⟩,
   ⟨areaIndex (0,2,7),true,(220393/1000000)⟩, ⟨areaIndex (0,1,7),true,(8621/40000)⟩, ⟨areaIndex (7,8,9),true,(62867/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 62,[6, 49, 347, 330, 292],⟨areaIndex (0,1,4),true,(115399/1000000)⟩⟩, .regular ⟨.polynomial 4,[38, 51, 332, 331, 291],⟨areaIndex (1,2,3),true,(145621/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[6, 330, 341, 332, 32],⟨areaIndex (3,4,7),true,(158607/1000000)⟩⟩, .regular ⟨.polynomial 49,[6, 331, 342, 332, 33],⟨areaIndex (3,5,7),true,(3981/25000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 314, 333, 322, 253],⟨areaIndex (1,3,9),true,(182583/1000000)⟩⟩, .regular ⟨.polynomial 51,[4, 319, 342, 335, 34],⟨areaIndex (1,4,5),true,(125171/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[6, 316, 335, 51, 255],⟨areaIndex (1,5,9),true,(101943/500000)⟩⟩, .regular ⟨.polynomial 55,[328, 305, 52, 14, 261],⟨areaIndex (2,5,8),true,(26463/250000)⟩⟩,
   .regular ⟨.polynomial 56,[4, 306, 318, 308, 24],⟨areaIndex (3,5,8),true,(39691/250000)⟩⟩, .regular ⟨.polynomial 11,[340, 319, 2, 327, 300],⟨areaIndex (2,5,9),true,(59311/500000)⟩⟩,
   .regular ⟨.polynomial 63,[47, 348, 327, 16, 334, 15, 39],⟨areaIndex (1,2,8),true,(181187/1000000)⟩⟩, .regular ⟨.polynomial 64,[5, 349, 316, 17, 335, 14, 40],⟨areaIndex (1,5,8),true,(17497/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(17497/125000)⟩, ⟨areaIndex (1,2,8),true,(181187/1000000)⟩, ⟨areaIndex (2,5,9),true,(59311/500000)⟩,
   ⟨areaIndex (3,5,8),true,(39691/250000)⟩, ⟨areaIndex (2,5,8),true,(26463/250000)⟩, ⟨areaIndex (1,5,9),true,(101943/500000)⟩,
   ⟨areaIndex (1,4,5),true,(125171/1000000)⟩, ⟨areaIndex (1,3,9),true,(182583/1000000)⟩, ⟨areaIndex (3,5,7),true,(3981/25000)⟩,
   ⟨areaIndex (3,4,7),true,(158607/1000000)⟩, ⟨areaIndex (1,2,3),true,(145621/1000000)⟩, ⟨areaIndex (0,1,4),true,(115399/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 66,[322, 1, 2, 48, 330, 0, 261],⟨areaIndex (1,8,9),true,(38761/200000)⟩⟩, .regular ⟨.polynomial 15,[334, 315, 3, 10, 331, 21, 267],⟨areaIndex (2,4,7),true,(120949/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[324, 331, 4, 26, 332, 319, 263],⟨areaIndex (4,8,9),true,(21061/200000)⟩⟩, .regular ⟨.polynomial 58,[343, 0, 324, 50, 51, 317, 42],⟨areaIndex (1,7,8),true,(127303/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[354, 29, 7],⟨areaIndex (0,3,5),true,(94613/250000)⟩⟩, .regular ⟨.polynomial 23,[6, 341, 334],⟨areaIndex (1,2,4),true,(367187/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[346, 2, 327],⟨areaIndex (1,3,8),true,(313303/1000000)⟩⟩, .regular ⟨.polynomial 67,[343, 6, 4],⟨areaIndex (1,4,9),true,(39211/100000)⟩⟩,
   .regular ⟨.polynomial 24,[8, 4, 320],⟨areaIndex (1,5,7),true,(360279/1000000)⟩⟩, .regular ⟨.polynomial 25,[341, 7, 18],⟨areaIndex (2,3,4),true,(93139/250000)⟩⟩,
   .regular ⟨.polynomial 60,[13, 276, 320],⟨areaIndex (3,8,9),false,(535373/1000000)⟩⟩, .regular ⟨.polynomial 61,[328, 8, 321],⟨areaIndex (4,5,9),true,(58261/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(58261/200000)⟩, ⟨areaIndex (3,8,9),false,(535373/1000000)⟩, ⟨areaIndex (2,3,4),true,(93139/250000)⟩,
   ⟨areaIndex (1,5,7),true,(360279/1000000)⟩, ⟨areaIndex (1,4,9),true,(39211/100000)⟩, ⟨areaIndex (1,3,8),true,(313303/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(367187/1000000)⟩, ⟨areaIndex (0,3,5),true,(94613/250000)⟩, ⟨areaIndex (1,7,8),true,(127303/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(21061/200000)⟩, ⟨areaIndex (2,4,7),true,(120949/1000000)⟩, ⟨areaIndex (1,8,9),true,(38761/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 28,[28],⟨areaIndex (0,1,3),false,(625833/1000000)⟩⟩, .regular ⟨.polynomial 28,[31],⟨areaIndex (0,3,4),false,(23939/40000)⟩⟩,
   .regular ⟨.polynomial 29,[25],⟨areaIndex (1,3,4),false,(884601/1000000)⟩⟩, .regular ⟨.polynomial 30,[3],⟨areaIndex (3,4,9),false,(18401/31250)⟩⟩,
   .support 65 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [30, 47] ⟨areaIndex (0,2,5),true,(65139/500000)⟩, .support 68 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [39, 51] ⟨areaIndex (0,1,9),true,(25521/250000)⟩,
   .support 33 ⟨areaIndex (0,5,7), areaIndex (5,7,9), areaIndex (0,5,9), (1023/1000)⟩ [32, 46] ⟨areaIndex (0,5,9),true,(79959/500000)⟩, .regular ⟨.polynomial 36,[9],⟨areaIndex (2,4,5),false,(156861/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[7, 360, 371, 42, 2, 327],⟨areaIndex (0,7,9),false,(538027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[8, 361, 372, 43, 32, 6],⟨areaIndex (1,4,7),false,(302273/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[9, 362, 373, 44, 381, 326],⟨areaIndex (1,5,7),false,(170517/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[10, 363, 374, 45, 6, 35, 284],⟨areaIndex (2,5,7),false,(298029/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(298029/500000)⟩, ⟨areaIndex (1,5,7),false,(170517/250000)⟩, ⟨areaIndex (1,4,7),false,(302273/500000)⟩,
   ⟨areaIndex (0,7,9),false,(538027/1000000)⟩, ⟨areaIndex (2,4,5),false,(156861/250000)⟩, ⟨areaIndex (0,5,9),true,(79959/500000)⟩,
   ⟨areaIndex (0,1,9),true,(25521/250000)⟩, ⟨areaIndex (0,2,5),true,(65139/500000)⟩, ⟨areaIndex (3,4,9),false,(18401/31250)⟩,
   ⟨areaIndex (1,3,4),false,(884601/1000000)⟩, ⟨areaIndex (0,3,4),false,(23939/40000)⟩, ⟨areaIndex (0,1,3),false,(625833/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[11, 364, 375, 46, 40, 366],⟨areaIndex (3,4,7),true,(158731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[12, 365, 376, 47, 20, 366],⟨areaIndex (3,5,7),true,(19921/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[13, 366, 377, 48, 7, 31, 292],⟨areaIndex (5,7,9),false,(99827/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[331, 1, 18, 367, 370, 357, 29],⟨areaIndex (2,7,9),true,(47703/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[332, 2, 19, 368, 35, 350],⟨areaIndex (3,7,9),true,(94569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[7, 344, 25, 365, 388, 378, 43],⟨areaIndex (0,5,8),true,(25359/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[7, 342, 26, 30, 372, 356, 5],⟨areaIndex (3,4,8),true,(37687/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[11, 348, 35, 360, 3, 345, 44],⟨areaIndex (7,8,9),true,(125777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[298, 45, 3, 6, 50, 391, 14],⟨areaIndex (0,1,7),true,(8681/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[299, 46, 4, 7, 50, 16, 387],⟨areaIndex (0,2,7),true,(221593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[23, 2, 5, 355, 360, 351, 22],⟨areaIndex (4,5,7),true,(127447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[8, 3, 345, 347, 9, 357],⟨areaIndex (3,5,8),true,(159001/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(159001/1000000)⟩, ⟨areaIndex (4,5,7),true,(127447/1000000)⟩, ⟨areaIndex (0,2,7),true,(221593/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(8681/40000)⟩, ⟨areaIndex (7,8,9),true,(125777/1000000)⟩, ⟨areaIndex (3,4,8),true,(37687/200000)⟩,
   ⟨areaIndex (0,5,8),true,(25359/200000)⟩, ⟨areaIndex (3,7,9),true,(94569/1000000)⟩, ⟨areaIndex (2,7,9),true,(47703/500000)⟩,
   ⟨areaIndex (5,7,9),false,(99827/200000)⟩, ⟨areaIndex (3,5,7),true,(19921/125000)⟩, ⟨areaIndex (3,4,7),true,(158731/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 38,[3, 387, 376],⟨areaIndex (0,1,3),true,(16121/40000)⟩⟩, .regular ⟨.polynomial 39,[3, 388, 369],⟨areaIndex (0,2,3),true,(407593/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[388, 386, 7],⟨areaIndex (0,3,4),true,(74887/200000)⟩⟩, .regular ⟨.polynomial 42,[389, 9, 3],⟨areaIndex (0,3,5),true,(94699/250000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 385, 352],⟨areaIndex (0,5,7),true,(62559/200000)⟩⟩, .regular ⟨.polynomial 46,[353, 351, 9],⟨areaIndex (5,7,9),true,(311777/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[404, 48, 401, 36, 311],⟨areaIndex (1,2,5),true,(74819/500000)⟩⟩, .regular ⟨.polynomial 62,[6, 49, 402, 385, 347],⟨areaIndex (0,1,4),true,(11613/100000)⟩⟩,
   .regular ⟨.polynomial 4,[38, 51, 387, 386, 346],⟨areaIndex (1,2,3),true,(29427/200000)⟩⟩, .regular ⟨.polynomial 6,[6, 385, 396, 387, 32],⟨areaIndex (3,4,7),true,(158771/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[6, 386, 397, 387, 33],⟨areaIndex (3,5,7),true,(159419/1000000)⟩⟩, .regular ⟨.polynomial 7,[2, 369, 388, 377, 308],⟨areaIndex (1,3,9),true,(183741/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(183741/1000000)⟩, ⟨areaIndex (3,5,7),true,(159419/1000000)⟩, ⟨areaIndex (3,4,7),true,(158771/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(29427/200000)⟩, ⟨areaIndex (0,1,4),true,(11613/100000)⟩, ⟨areaIndex (1,2,5),true,(74819/500000)⟩,
   ⟨areaIndex (5,7,9),true,(311777/1000000)⟩, ⟨areaIndex (0,5,7),true,(62559/200000)⟩, ⟨areaIndex (0,3,5),true,(94699/250000)⟩,
   ⟨areaIndex (0,3,4),true,(74887/200000)⟩, ⟨areaIndex (0,2,3),true,(407593/1000000)⟩, ⟨areaIndex (0,1,3),true,(16121/40000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 51,[4, 374, 397, 390, 34],⟨areaIndex (1,4,5),true,(12589/100000)⟩⟩, .regular ⟨.polynomial 53,[6, 371, 390, 51, 310],⟨areaIndex (1,5,9),true,(205261/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[383, 360, 52, 14, 316],⟨areaIndex (2,5,8),true,(105957/1000000)⟩⟩, .regular ⟨.polynomial 56,[4, 361, 373, 363, 24],⟨areaIndex (3,5,8),true,(159011/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[395, 374, 2, 382, 355],⟨areaIndex (2,5,9),true,(29701/250000)⟩⟩, .regular ⟨.polynomial 63,[47, 403, 382, 16, 389, 15, 39],⟨areaIndex (1,2,8),true,(11439/62500)⟩⟩,
   .regular ⟨.polynomial 64,[5, 404, 371, 17, 390, 14, 40],⟨areaIndex (1,5,8),true,(141053/1000000)⟩⟩, .regular ⟨.polynomial 66,[377, 1, 2, 48, 385, 0, 316],⟨areaIndex (1,8,9),true,(195543/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[389, 370, 3, 10, 386, 21, 322],⟨areaIndex (2,4,7),true,(121017/1000000)⟩⟩, .regular ⟨.polynomial 57,[379, 386, 4, 26, 387, 374, 318],⟨areaIndex (4,8,9),true,(105377/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[398, 0, 379, 50, 51, 372, 42],⟨areaIndex (1,7,8),true,(25611/200000)⟩⟩, .regular ⟨.polynomial 22,[409, 29, 7],⟨areaIndex (0,3,5),true,(189403/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(189403/500000)⟩, ⟨areaIndex (1,7,8),true,(25611/200000)⟩, ⟨areaIndex (4,8,9),true,(105377/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(121017/1000000)⟩, ⟨areaIndex (1,8,9),true,(195543/1000000)⟩, ⟨areaIndex (1,5,8),true,(141053/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(11439/62500)⟩, ⟨areaIndex (2,5,9),true,(29701/250000)⟩, ⟨areaIndex (3,5,8),true,(159011/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(105957/1000000)⟩, ⟨areaIndex (1,5,9),true,(205261/1000000)⟩, ⟨areaIndex (1,4,5),true,(12589/100000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 23,[6, 396, 389],⟨areaIndex (1,2,4),true,(5766/15625)⟩⟩, .regular ⟨.polynomial 59,[401, 2, 382],⟨areaIndex (1,3,8),true,(62811/200000)⟩⟩,
   .regular ⟨.polynomial 67,[398, 6, 4],⟨areaIndex (1,4,9),true,(1231/3125)⟩⟩, .regular ⟨.polynomial 24,[8, 4, 375],⟨areaIndex (1,5,7),true,(90527/250000)⟩⟩,
   .regular ⟨.polynomial 25,[396, 7, 18],⟨areaIndex (2,3,4),true,(93197/250000)⟩⟩, .regular ⟨.polynomial 60,[13, 331, 375],⟨areaIndex (3,8,9),false,(267563/500000)⟩⟩,
   .regular ⟨.polynomial 61,[383, 8, 376],⟨areaIndex (4,5,9),true,(291377/1000000)⟩⟩, .regular ⟨.polynomial 28,[28],⟨areaIndex (0,1,3),false,(125113/200000)⟩⟩,
   .regular ⟨.polynomial 28,[31],⟨areaIndex (0,3,4),false,(23879/40000)⟩⟩, .regular ⟨.polynomial 29,[25],⟨areaIndex (1,3,4),false,(88387/100000)⟩⟩,
   .regular ⟨.polynomial 30,[3],⟨areaIndex (3,4,9),false,(14719/25000)⟩⟩, .support 65 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [30, 47] ⟨areaIndex (0,2,5),true,(65271/500000)⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(65271/500000)⟩, ⟨areaIndex (3,4,9),false,(14719/25000)⟩, ⟨areaIndex (1,3,4),false,(88387/100000)⟩,
   ⟨areaIndex (0,3,4),false,(23879/40000)⟩, ⟨areaIndex (0,1,3),false,(125113/200000)⟩, ⟨areaIndex (4,5,9),true,(291377/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(267563/500000)⟩, ⟨areaIndex (2,3,4),true,(93197/250000)⟩, ⟨areaIndex (1,5,7),true,(90527/250000)⟩,
   ⟨areaIndex (1,4,9),true,(1231/3125)⟩, ⟨areaIndex (1,3,8),true,(62811/200000)⟩, ⟨areaIndex (1,2,4),true,(5766/15625)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.support 68 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [39, 51] ⟨areaIndex (0,1,9),true,(25721/250000)⟩, .support 33 ⟨areaIndex (0,5,7), areaIndex (5,7,9), areaIndex (0,5,9), (1023/1000)⟩ [32, 46] ⟨areaIndex (0,5,9),true,(80089/500000)⟩,
   .regular ⟨.polynomial 36,[9],⟨areaIndex (2,4,5),false,(156803/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[7, 415, 426, 42, 2, 382],⟨areaIndex (0,7,9),false,(268901/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[8, 416, 427, 43, 32, 6],⟨areaIndex (1,4,7),false,(150951/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[9, 417, 428, 44, 436, 381],⟨areaIndex (1,5,7),false,(42621/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[10, 418, 429, 45, 6, 35, 339],⟨areaIndex (2,5,7),false,(148917/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[11, 419, 430, 46, 40, 421],⟨areaIndex (3,4,7),true,(158839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[12, 420, 431, 47, 20, 421],⟨areaIndex (3,5,7),true,(159489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[13, 421, 432, 48, 7, 31, 347],⟨areaIndex (5,7,9),false,(498769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[386, 1, 18, 422, 425, 412, 29],⟨areaIndex (2,7,9),true,(95423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[387, 2, 19, 423, 35, 405],⟨areaIndex (3,7,9),true,(47389/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(47389/500000)⟩, ⟨areaIndex (2,7,9),true,(95423/1000000)⟩, ⟨areaIndex (5,7,9),false,(498769/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(159489/1000000)⟩, ⟨areaIndex (3,4,7),true,(158839/1000000)⟩, ⟨areaIndex (2,5,7),false,(148917/250000)⟩,
   ⟨areaIndex (1,5,7),false,(42621/62500)⟩, ⟨areaIndex (1,4,7),false,(150951/250000)⟩, ⟨areaIndex (0,7,9),false,(268901/500000)⟩,
   ⟨areaIndex (2,4,5),false,(156803/250000)⟩, ⟨areaIndex (0,5,9),true,(80089/500000)⟩, ⟨areaIndex (0,1,9),true,(25721/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[7, 399, 25, 420, 443, 433, 43],⟨areaIndex (0,5,8),true,(126853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[7, 397, 26, 30, 427, 411, 5],⟨areaIndex (3,4,8),true,(9429/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[11, 403, 35, 415, 3, 400, 44],⟨areaIndex (7,8,9),true,(62899/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[353, 45, 3, 6, 50, 446, 14],⟨areaIndex (0,1,7),true,(1089/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[354, 46, 4, 7, 50, 16, 442],⟨areaIndex (0,2,7),true,(222127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[23, 2, 5, 410, 415, 406, 22],⟨areaIndex (4,5,7),true,(31869/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[8, 3, 400, 402, 9, 412],⟨areaIndex (3,5,8),true,(7957/50000)⟩⟩, .regular ⟨.polynomial 38,[3, 442, 431],⟨areaIndex (0,1,3),true,(2019/5000)⟩⟩,
   .regular ⟨.polynomial 39,[3, 443, 424],⟨areaIndex (0,2,3),true,(408127/1000000)⟩⟩, .regular ⟨.polynomial 41,[443, 441, 7],⟨areaIndex (0,3,4),true,(18729/50000)⟩⟩,
   .regular ⟨.polynomial 42,[444, 9, 3],⟨areaIndex (0,3,5),true,(378993/1000000)⟩⟩, .regular ⟨.polynomial 43,[10, 440, 407],⟨areaIndex (0,5,7),true,(312853/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(312853/1000000)⟩, ⟨areaIndex (0,3,5),true,(378993/1000000)⟩, ⟨areaIndex (0,3,4),true,(18729/50000)⟩,
   ⟨areaIndex (0,2,3),true,(408127/1000000)⟩, ⟨areaIndex (0,1,3),true,(2019/5000)⟩, ⟨areaIndex (3,5,8),true,(7957/50000)⟩,
   ⟨areaIndex (4,5,7),true,(31869/250000)⟩, ⟨areaIndex (0,2,7),true,(222127/1000000)⟩, ⟨areaIndex (0,1,7),true,(1089/5000)⟩,
   ⟨areaIndex (7,8,9),true,(62899/500000)⟩, ⟨areaIndex (3,4,8),true,(9429/50000)⟩, ⟨areaIndex (0,5,8),true,(126853/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 46,[408, 406, 9],⟨areaIndex (5,7,9),true,(155899/500000)⟩⟩, .regular ⟨.polynomial 48,[459, 48, 456, 36, 366],⟨areaIndex (1,2,5),true,(30083/200000)⟩⟩,
   .regular ⟨.polynomial 62,[6, 49, 457, 440, 402],⟨areaIndex (0,1,4),true,(116521/1000000)⟩⟩, .regular ⟨.polynomial 4,[38, 51, 442, 441, 401],⟨areaIndex (1,2,3),true,(36997/250000)⟩⟩,
   .regular ⟨.polynomial 6,[6, 440, 451, 442, 32],⟨areaIndex (3,4,7),true,(158861/1000000)⟩⟩, .regular ⟨.polynomial 49,[6, 441, 452, 442, 33],⟨areaIndex (3,5,7),true,(159517/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 424, 443, 432, 363],⟨areaIndex (1,3,9),true,(92197/500000)⟩⟩, .regular ⟨.polynomial 51,[4, 429, 452, 445, 34],⟨areaIndex (1,4,5),true,(126267/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[6, 426, 445, 51, 365],⟨areaIndex (1,5,9),true,(41199/200000)⟩⟩, .regular ⟨.polynomial 55,[438, 415, 52, 14, 371],⟨areaIndex (2,5,8),true,(21203/200000)⟩⟩,
   .regular ⟨.polynomial 56,[4, 416, 428, 418, 24],⟨areaIndex (3,5,8),true,(31829/200000)⟩⟩, .regular ⟨.polynomial 11,[450, 429, 2, 437, 410],⟨areaIndex (2,5,9),true,(118901/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(118901/1000000)⟩, ⟨areaIndex (3,5,8),true,(31829/200000)⟩, ⟨areaIndex (2,5,8),true,(21203/200000)⟩,
   ⟨areaIndex (1,5,9),true,(41199/200000)⟩, ⟨areaIndex (1,4,5),true,(126267/1000000)⟩, ⟨areaIndex (1,3,9),true,(92197/500000)⟩,
   ⟨areaIndex (3,5,7),true,(159517/1000000)⟩, ⟨areaIndex (3,4,7),true,(158861/1000000)⟩, ⟨areaIndex (1,2,3),true,(36997/250000)⟩,
   ⟨areaIndex (0,1,4),true,(116521/1000000)⟩, ⟨areaIndex (1,2,5),true,(30083/200000)⟩, ⟨areaIndex (5,7,9),true,(155899/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 63,[47, 458, 437, 16, 444, 15, 39],⟨areaIndex (1,2,8),true,(91987/500000)⟩⟩, .regular ⟨.polynomial 64,[5, 459, 426, 17, 445, 14, 40],⟨areaIndex (1,5,8),true,(70809/500000)⟩⟩,
   .regular ⟨.polynomial 66,[432, 1, 2, 48, 440, 0, 371],⟨areaIndex (1,8,9),true,(9823/50000)⟩⟩, .regular ⟨.polynomial 15,[444, 425, 3, 10, 441, 21, 377],⟨areaIndex (2,4,7),true,(121053/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[434, 441, 4, 26, 442, 429, 373],⟨areaIndex (4,8,9),true,(105417/1000000)⟩⟩, .regular ⟨.polynomial 58,[453, 0, 434, 50, 51, 427, 42],⟨areaIndex (1,7,8),true,(64241/500000)⟩⟩,
   .regular ⟨.polynomial 22,[464, 29, 7],⟨areaIndex (0,3,5),true,(189499/500000)⟩⟩, .regular ⟨.polynomial 23,[6, 451, 444],⟨areaIndex (1,2,4),true,(184987/500000)⟩⟩,
   .regular ⟨.polynomial 59,[456, 2, 437],⟨areaIndex (1,3,8),true,(157241/500000)⟩⟩, .regular ⟨.polynomial 67,[453, 6, 4],⟨areaIndex (1,4,9),true,(394877/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[8, 4, 430],⟨areaIndex (1,5,7),true,(3631/10000)⟩⟩, .regular ⟨.polynomial 25,[451, 7, 18],⟨areaIndex (2,3,4),true,(186457/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(186457/500000)⟩, ⟨areaIndex (1,5,7),true,(3631/10000)⟩, ⟨areaIndex (1,4,9),true,(394877/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(157241/500000)⟩, ⟨areaIndex (1,2,4),true,(184987/500000)⟩, ⟨areaIndex (0,3,5),true,(189499/500000)⟩,
   ⟨areaIndex (1,7,8),true,(64241/500000)⟩, ⟨areaIndex (4,8,9),true,(105417/1000000)⟩, ⟨areaIndex (2,4,7),true,(121053/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(9823/50000)⟩, ⟨areaIndex (1,5,8),true,(70809/500000)⟩, ⟨areaIndex (1,2,8),true,(91987/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 60,[13, 386, 430],⟨areaIndex (3,8,9),false,(33437/62500)⟩⟩, .regular ⟨.polynomial 61,[438, 8, 431],⟨areaIndex (4,5,9),true,(291417/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[28],⟨areaIndex (0,1,3),false,(31271/50000)⟩⟩, .regular ⟨.polynomial 28,[31],⟨areaIndex (0,3,4),false,(2981/5000)⟩⟩,
   .regular ⟨.polynomial 29,[25],⟨areaIndex (1,3,4),false,(883479/1000000)⟩⟩, .regular ⟨.polynomial 30,[3],⟨areaIndex (3,4,9),false,(7359/12500)⟩⟩,
   .support 65 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [30, 47] ⟨areaIndex (0,2,5),true,(65343/500000)⟩, .support 68 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [39, 51] ⟨areaIndex (0,1,9),true,(1033/10000)⟩,
   .support 33 ⟨areaIndex (0,5,7), areaIndex (5,7,9), areaIndex (0,5,9), (1023/1000)⟩ [32, 46] ⟨areaIndex (0,5,9),true,(160319/1000000)⟩, .regular ⟨.polynomial 36,[9],⟨areaIndex (2,4,5),false,(313543/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[7, 470, 481, 42, 2, 437],⟨areaIndex (0,7,9),false,(268841/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[8, 471, 482, 43, 32, 6],⟨areaIndex (1,4,7),false,(301703/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(301703/500000)⟩, ⟨areaIndex (0,7,9),false,(268841/500000)⟩, ⟨areaIndex (2,4,5),false,(313543/500000)⟩,
   ⟨areaIndex (0,5,9),true,(160319/1000000)⟩, ⟨areaIndex (0,1,9),true,(1033/10000)⟩, ⟨areaIndex (0,2,5),true,(65343/500000)⟩,
   ⟨areaIndex (3,4,9),false,(7359/12500)⟩, ⟨areaIndex (1,3,4),false,(883479/1000000)⟩, ⟨areaIndex (0,3,4),false,(2981/5000)⟩,
   ⟨areaIndex (0,1,3),false,(31271/50000)⟩, ⟨areaIndex (4,5,9),true,(291417/1000000)⟩, ⟨areaIndex (3,8,9),false,(33437/62500)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[9, 472, 483, 44, 491, 436],⟨areaIndex (1,5,7),false,(136373/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[10, 473, 484, 45, 6, 35, 394],⟨areaIndex (2,5,7),false,(595459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[11, 474, 485, 46, 40, 476],⟨areaIndex (3,4,7),true,(158897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[12, 475, 486, 47, 20, 476],⟨areaIndex (3,5,7),true,(79777/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[13, 476, 487, 48, 7, 31, 402],⟨areaIndex (5,7,9),false,(124643/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[441, 1, 18, 477, 480, 467, 29],⟨areaIndex (2,7,9),true,(11929/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[442, 2, 19, 478, 35, 460],⟨areaIndex (3,7,9),true,(18979/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[7, 454, 25, 475, 498, 488, 43],⟨areaIndex (0,5,8),true,(31721/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[7, 452, 26, 30, 482, 466, 5],⟨areaIndex (3,4,8),true,(188657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[11, 458, 35, 470, 3, 455, 44],⟨areaIndex (7,8,9),true,(125809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[408, 45, 3, 6, 50, 501, 14],⟨areaIndex (0,1,7),true,(1091/5000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[409, 46, 4, 7, 50, 16, 497],⟨areaIndex (0,2,7),true,(22237/100000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(22237/100000)⟩, ⟨areaIndex (0,1,7),true,(1091/5000)⟩, ⟨areaIndex (7,8,9),true,(125809/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(188657/1000000)⟩, ⟨areaIndex (0,5,8),true,(31721/250000)⟩, ⟨areaIndex (3,7,9),true,(18979/200000)⟩,
   ⟨areaIndex (2,7,9),true,(11929/125000)⟩, ⟨areaIndex (5,7,9),false,(124643/250000)⟩, ⟨areaIndex (3,5,7),true,(79777/500000)⟩,
   ⟨areaIndex (3,4,7),true,(158897/1000000)⟩, ⟨areaIndex (2,5,7),false,(595459/1000000)⟩, ⟨areaIndex (1,5,7),false,(136373/200000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[23, 2, 5, 465, 470, 461, 22],⟨areaIndex (4,5,7),true,(127491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[8, 3, 455, 457, 9, 467],⟨areaIndex (3,5,8),true,(31843/200000)⟩⟩,
   .regular ⟨.polynomial 38,[3, 497, 486],⟨areaIndex (0,1,3),true,(2021/5000)⟩⟩, .regular ⟨.polynomial 39,[3, 498, 479],⟨areaIndex (0,2,3),true,(40837/100000)⟩⟩,
   .regular ⟨.polynomial 41,[498, 496, 7],⟨areaIndex (0,3,4),true,(374657/1000000)⟩⟩, .regular ⟨.polynomial 42,[499, 9, 3],⟨areaIndex (0,3,5),true,(379099/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 495, 462],⟨areaIndex (0,5,7),true,(78221/250000)⟩⟩, .regular ⟨.polynomial 46,[463, 461, 9],⟨areaIndex (5,7,9),true,(311809/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[514, 48, 511, 36, 421],⟨areaIndex (1,2,5),true,(75409/500000)⟩⟩, .regular ⟨.polynomial 62,[6, 49, 512, 495, 457],⟨areaIndex (0,1,4),true,(58363/500000)⟩⟩,
   .regular ⟨.polynomial 4,[38, 51, 497, 496, 456],⟨areaIndex (1,2,3),true,(148453/1000000)⟩⟩, .regular ⟨.polynomial 6,[6, 495, 506, 497, 32],⟨areaIndex (3,4,7),true,(158909/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(158909/1000000)⟩, ⟨areaIndex (1,2,3),true,(148453/1000000)⟩, ⟨areaIndex (0,1,4),true,(58363/500000)⟩,
   ⟨areaIndex (1,2,5),true,(75409/500000)⟩, ⟨areaIndex (5,7,9),true,(311809/1000000)⟩, ⟨areaIndex (0,5,7),true,(78221/250000)⟩,
   ⟨areaIndex (0,3,5),true,(379099/1000000)⟩, ⟨areaIndex (0,3,4),true,(374657/1000000)⟩, ⟨areaIndex (0,2,3),true,(40837/100000)⟩,
   ⟨areaIndex (0,1,3),true,(2021/5000)⟩, ⟨areaIndex (3,5,8),true,(31843/200000)⟩, ⟨areaIndex (4,5,7),true,(127491/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 49,[6, 496, 507, 497, 33],⟨areaIndex (3,5,7),true,(159569/1000000)⟩⟩, .regular ⟨.polynomial 7,[2, 479, 498, 487, 418],⟨areaIndex (1,3,9),true,(739/4000)⟩⟩,
   .regular ⟨.polynomial 51,[4, 484, 507, 500, 34],⟨areaIndex (1,4,5),true,(126463/1000000)⟩⟩, .regular ⟨.polynomial 53,[6, 481, 500, 51, 420],⟨areaIndex (1,5,9),true,(103189/500000)⟩⟩,
   .regular ⟨.polynomial 55,[493, 470, 52, 14, 426],⟨areaIndex (2,5,8),true,(53023/500000)⟩⟩, .regular ⟨.polynomial 56,[4, 471, 483, 473, 24],⟨areaIndex (3,5,8),true,(79609/500000)⟩⟩,
   .regular ⟨.polynomial 11,[505, 484, 2, 492, 465],⟨areaIndex (2,5,9),true,(14869/125000)⟩⟩, .regular ⟨.polynomial 63,[47, 513, 492, 16, 499, 15, 39],⟨areaIndex (1,2,8),true,(92231/500000)⟩⟩,
   .regular ⟨.polynomial 64,[5, 514, 481, 17, 500, 14, 40],⟨areaIndex (1,5,8),true,(141911/1000000)⟩⟩, .regular ⟨.polynomial 66,[487, 1, 2, 48, 495, 0, 426],⟨areaIndex (1,8,9),true,(196937/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[499, 480, 3, 10, 496, 21, 432],⟨areaIndex (2,4,7),true,(121073/1000000)⟩⟩, .regular ⟨.polynomial 57,[489, 496, 4, 26, 497, 484, 428],⟨areaIndex (4,8,9),true,(105437/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(105437/1000000)⟩, ⟨areaIndex (2,4,7),true,(121073/1000000)⟩, ⟨areaIndex (1,8,9),true,(196937/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(141911/1000000)⟩, ⟨areaIndex (1,2,8),true,(92231/500000)⟩, ⟨areaIndex (2,5,9),true,(14869/125000)⟩,
   ⟨areaIndex (3,5,8),true,(79609/500000)⟩, ⟨areaIndex (2,5,8),true,(53023/500000)⟩, ⟨areaIndex (1,5,9),true,(103189/500000)⟩,
   ⟨areaIndex (1,4,5),true,(126463/1000000)⟩, ⟨areaIndex (1,3,9),true,(739/4000)⟩, ⟨areaIndex (3,5,7),true,(159569/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 58,[508, 0, 489, 50, 51, 482, 42],⟨areaIndex (1,7,8),true,(128713/1000000)⟩⟩, .regular ⟨.polynomial 22,[519, 29, 7],⟨areaIndex (0,3,5),true,(189551/500000)⟩⟩,
   .regular ⟨.polynomial 23,[6, 506, 499],⟨areaIndex (1,2,4),true,(185231/500000)⟩⟩, .regular ⟨.polynomial 59,[511, 2, 492],⟨areaIndex (1,3,8),true,(314713/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[508, 6, 4],⟨areaIndex (1,4,9),true,(197687/500000)⟩⟩, .regular ⟨.polynomial 24,[8, 4, 485],⟨areaIndex (1,5,7),true,(45453/125000)⟩⟩,
   .regular ⟨.polynomial 25,[506, 7, 18],⟨areaIndex (2,3,4),true,(186491/500000)⟩⟩, .regular ⟨.polynomial 61,[492, 7, 485],⟨areaIndex (4,5,9),true,(291437/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[27],⟨areaIndex (0,1,3),false,(625343/1000000)⟩⟩, .regular ⟨.polynomial 28,[30],⟨areaIndex (0,3,4),false,(2979/5000)⟩⟩,
   .regular ⟨.polynomial 29,[24],⟨areaIndex (1,3,4),false,(441637/500000)⟩⟩, .regular ⟨.polynomial 30,[3],⟨areaIndex (3,4,9),false,(5887/10000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(5887/10000)⟩, ⟨areaIndex (1,3,4),false,(441637/500000)⟩, ⟨areaIndex (0,3,4),false,(2979/5000)⟩,
   ⟨areaIndex (0,1,3),false,(625343/1000000)⟩, ⟨areaIndex (4,5,9),true,(291437/1000000)⟩, ⟨areaIndex (2,3,4),true,(186491/500000)⟩,
   ⟨areaIndex (1,5,7),true,(45453/125000)⟩, ⟨areaIndex (1,4,9),true,(197687/500000)⟩, ⟨areaIndex (1,3,8),true,(314713/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(185231/500000)⟩, ⟨areaIndex (0,3,5),true,(189551/500000)⟩, ⟨areaIndex (1,7,8),true,(128713/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.support 65 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [29, 46] ⟨areaIndex (0,2,5),true,(130763/1000000)⟩, .support 68 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [38, 50] ⟨areaIndex (0,1,9),true,(20703/200000)⟩,
   .support 33 ⟨areaIndex (0,5,7), areaIndex (5,7,9), areaIndex (0,5,9), (1023/1000)⟩ [31, 45] ⟨areaIndex (0,5,9),true,(40099/250000)⟩, .regular ⟨.polynomial 36,[8],⟨areaIndex (2,4,5),false,(313509/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[7, 524, 535, 41, 30, 5],⟨areaIndex (1,4,7),false,(603197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[8, 525, 536, 42, 544, 489],⟨areaIndex (1,5,7),false,(681827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[9, 526, 537, 43, 37, 528],⟨areaIndex (3,4,7),true,(9933/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[10, 527, 538, 44, 17, 528],⟨areaIndex (3,5,7),true,(159589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[11, 528, 539, 45, 5, 28, 454],⟨areaIndex (5,7,9),false,(124617/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[493, 1, 15, 529, 532, 519, 26],⟨areaIndex (2,7,9),true,(95437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[494, 2, 16, 530, 32, 512],⟨areaIndex (3,7,9),true,(94959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[6, 506, 22, 527, 550, 540, 40],⟨areaIndex (0,5,8),true,(126901/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(126901/1000000)⟩, ⟨areaIndex (3,7,9),true,(94959/1000000)⟩, ⟨areaIndex (2,7,9),true,(95437/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(124617/250000)⟩, ⟨areaIndex (3,5,7),true,(159589/1000000)⟩, ⟨areaIndex (3,4,7),true,(9933/62500)⟩,
   ⟨areaIndex (1,5,7),false,(681827/1000000)⟩, ⟨areaIndex (1,4,7),false,(603197/1000000)⟩, ⟨areaIndex (2,4,5),false,(313509/500000)⟩,
   ⟨areaIndex (0,5,9),true,(40099/250000)⟩, ⟨areaIndex (0,1,9),true,(20703/200000)⟩, ⟨areaIndex (0,2,5),true,(130763/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[6, 504, 23, 27, 534, 518, 5],⟨areaIndex (3,4,8),true,(188697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[9, 510, 32, 522, 3, 507, 41],⟨areaIndex (7,8,9),true,(25163/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[460, 42, 3, 6, 47, 553, 12],⟨areaIndex (0,1,7),true,(218407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[461, 43, 4, 7, 47, 14, 549],⟨areaIndex (0,2,7),true,(222483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[7, 2, 506, 508, 8, 518],⟨areaIndex (3,5,8),true,(31851/200000)⟩⟩, .regular ⟨.polynomial 38,[2, 548, 537],⟨areaIndex (0,1,3),true,(404407/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[2, 549, 530],⟨areaIndex (0,2,3),true,(408483/1000000)⟩⟩, .regular ⟨.polynomial 41,[549, 547, 6],⟨areaIndex (0,3,4),true,(374697/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[550, 8, 3],⟨areaIndex (0,3,5),true,(94789/250000)⟩⟩, .regular ⟨.polynomial 43,[9, 546, 513],⟨areaIndex (0,5,7),true,(312901/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[514, 512, 8],⟨areaIndex (5,7,9),true,(62363/200000)⟩⟩, .regular ⟨.polynomial 48,[565, 44, 562, 32, 472],⟨areaIndex (1,2,5),true,(75513/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(75513/500000)⟩, ⟨areaIndex (5,7,9),true,(62363/200000)⟩, ⟨areaIndex (0,5,7),true,(312901/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(94789/250000)⟩, ⟨areaIndex (0,3,4),true,(374697/1000000)⟩, ⟨areaIndex (0,2,3),true,(408483/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(404407/1000000)⟩, ⟨areaIndex (3,5,8),true,(31851/200000)⟩, ⟨areaIndex (0,2,7),true,(222483/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(218407/1000000)⟩, ⟨areaIndex (7,8,9),true,(25163/200000)⟩, ⟨areaIndex (3,4,8),true,(188697/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 62,[6, 45, 563, 546, 508],⟨areaIndex (0,1,4),true,(3651/31250)⟩⟩, .regular ⟨.polynomial 4,[34, 47, 548, 547, 507],⟨areaIndex (1,2,3),true,(148701/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[5, 546, 557, 547, 29],⟨areaIndex (3,5,7),true,(79799/500000)⟩⟩, .regular ⟨.polynomial 7,[1, 529, 548, 537, 468],⟨areaIndex (1,3,9),true,(184939/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[548, 530, 0, 1, 512],⟨areaIndex (3,7,9),true,(94991/1000000)⟩⟩, .regular ⟨.polynomial 51,[4, 535, 558, 551, 31],⟨areaIndex (1,4,5),true,(31641/250000)⟩⟩,
   .regular ⟨.polynomial 53,[6, 532, 551, 47, 471],⟨areaIndex (1,5,9),true,(12911/62500)⟩⟩, .regular ⟨.polynomial 56,[4, 521, 533, 523, 22],⟨areaIndex (3,5,8),true,(159257/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[555, 534, 1, 542, 515],⟨areaIndex (2,5,9),true,(59489/500000)⟩⟩, .regular ⟨.polynomial 63,[42, 563, 542, 15, 549, 14, 35],⟨areaIndex (1,2,8),true,(23089/125000)⟩⟩,
   .regular ⟨.polynomial 64,[4, 564, 531, 16, 550, 13, 36],⟨areaIndex (1,5,8),true,(8879/62500)⟩⟩, .regular ⟨.polynomial 13,[13, 7, 12, 17, 32, 555, 519],⟨areaIndex (0,7,9),true,(100429/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(100429/500000)⟩, ⟨areaIndex (1,5,8),true,(8879/62500)⟩, ⟨areaIndex (1,2,8),true,(23089/125000)⟩,
   ⟨areaIndex (2,5,9),true,(59489/500000)⟩, ⟨areaIndex (3,5,8),true,(159257/1000000)⟩, ⟨areaIndex (1,5,9),true,(12911/62500)⟩,
   ⟨areaIndex (1,4,5),true,(31641/250000)⟩, ⟨areaIndex (3,7,9),true,(94991/1000000)⟩, ⟨areaIndex (1,3,9),true,(184939/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(79799/500000)⟩, ⟨areaIndex (1,2,3),true,(148701/1000000)⟩, ⟨areaIndex (0,1,4),true,(3651/31250)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 57,[538, 545, 3, 23, 546, 533, 477],⟨areaIndex (4,8,9),true,(13181/125000)⟩⟩, .regular ⟨.polynomial 58,[557, 0, 538, 44, 45, 531, 37],⟨areaIndex (1,7,8),true,(64417/500000)⟩⟩,
   .regular ⟨.polynomial 22,[568, 26, 6],⟨areaIndex (0,3,5),true,(189579/500000)⟩⟩, .regular ⟨.polynomial 70,[570, 3, 10],⟨areaIndex (0,3,9),true,(388849/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[6, 556, 549],⟨areaIndex (1,2,4),true,(46339/125000)⟩⟩, .regular ⟨.polynomial 71,[557, 3, 536],⟨areaIndex (1,4,7),true,(157417/500000)⟩⟩,
   .regular ⟨.polynomial 24,[7, 4, 534],⟨areaIndex (1,5,7),true,(181949/500000)⟩⟩, .regular ⟨.polynomial 72,[544, 14, 29],⟨areaIndex (3,8,9),true,(156903/500000)⟩⟩,
   .regular ⟨.polynomial 28,[24],⟨areaIndex (0,1,3),false,(625303/1000000)⟩⟩, .support 73 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [4, 40] ⟨areaIndex (1,2,7),true,(152127/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[1, 566, 577, 31, 585, 530],⟨areaIndex (1,5,7),false,(681807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[2, 567, 578, 32, 27, 569],⟨areaIndex (3,4,7),true,(31789/200000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(31789/200000)⟩, ⟨areaIndex (1,5,7),false,(681807/1000000)⟩, ⟨areaIndex (1,2,7),true,(152127/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(625303/1000000)⟩, ⟨areaIndex (3,8,9),true,(156903/500000)⟩, ⟨areaIndex (1,5,7),true,(181949/500000)⟩,
   ⟨areaIndex (1,4,7),true,(157417/500000)⟩, ⟨areaIndex (1,2,4),true,(46339/125000)⟩, ⟨areaIndex (0,3,9),true,(388849/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(189579/500000)⟩, ⟨areaIndex (1,7,8),true,(64417/500000)⟩, ⟨areaIndex (4,8,9),true,(13181/125000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[3, 568, 579, 33, 9, 569],⟨areaIndex (3,5,7),true,(19951/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[533, 0, 6, 569, 572, 559, 16],⟨areaIndex (2,7,9),true,(95439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[534, 1, 7, 570, 22, 552],⟨areaIndex (3,7,9),true,(94993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[4, 543, 13, 16, 573, 557, 3],⟨areaIndex (3,4,8),true,(94359/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[498, 29, 1, 3, 498],⟨areaIndex (3,5,7),false,(380329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,5, true⟩,[499, 543, 9, 21, 499],⟨areaIndex (3,5,8),false,(380331/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(380331/1000000)⟩, ⟨areaIndex (3,5,7),false,(380329/1000000)⟩, ⟨areaIndex (3,4,8),true,(94359/500000)⟩,
   ⟨areaIndex (3,7,9),true,(94993/1000000)⟩, ⟨areaIndex (2,7,9),true,(95439/1000000)⟩, ⟨areaIndex (3,5,7),true,(19951/125000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(625303/1000000)⟩, ⟨areaIndex (0,3,5),true,(189579/500000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(388849/1000000)⟩, ⟨areaIndex (1,2,4),true,(46339/125000)⟩, ⟨areaIndex (1,2,7),true,(152127/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,4,7),true,(157417/500000)⟩,
   ⟨areaIndex (1,5,7),false,(681807/1000000)⟩, ⟨areaIndex (2,7,9),true,(95439/1000000)⟩, ⟨areaIndex (3,4,5),false,(186137/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(94359/500000)⟩, ⟨areaIndex (3,5,7),false,(380329/1000000)⟩, ⟨areaIndex (3,5,8),false,(380331/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(94993/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(156903/500000)⟩, ⟨areaIndex (5,7,9),true,(62363/200000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state44.contains) = true := by decide +kernel
  intro e he
  exact hb45 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpmmmStage0
