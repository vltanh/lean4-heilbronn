module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpmpmpmmpHH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmphhStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(317757/500000)), ((21139/200000),(201211/500000)), ((256583/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((78551/200000),(135963/200000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((209057/500000),(74563/100000)), ((212863/1000000),(136257/250000)), ((150123/250000),(907/1000)), ((504821/1000000),(168911/200000)), ((71/100),(1)), ((119863/1000000),(261759/500000))]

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
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,7) true, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(100991001513/200000000000)⟩, ⟨areaIndex (3,4,7),false,(95125324113/200000000000)⟩,
   ⟨areaIndex (2,4,5),false,(379648460259/500000000000)⟩, ⟨areaIndex (2,3,4),false,(596046777/1000000000)⟩, ⟨areaIndex (1,5,9),false,(94963823501/100000000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(68918030451/100000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(78551/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(47585531699/500000000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(345982549/1000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(218321561873/500000000000)⟩,
   ⟨areaIndex (0,2,3),true,(92340820717/250000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(7005143639/50000000000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (100991001513/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,7) true false
      [((1),[4, 9]), ((-1),[3, 4]), ((-1),[9]), ((-1),[8]), ((1),[]), ((1),[3, 8])] (95125324113/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (379648460259/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (596046777/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (94963823501/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (68918030451/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (78551/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (47585531699/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (345982549/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (218321561873/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (92340820717/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (7005143639/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 1 3 0 5 7 9

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 1 3 2 4 5 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 1 3 2 5 7 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 2 4 0 3 5 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 3 7 0 1 2 4

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 4 8 1 3 5 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 4 8 2 3 5 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 8 9 2 3 4 5

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .affine (0,3,4,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,3,5,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,5,7,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,2,3,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,3,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (3,5,7,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (3,5,8,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def terms19 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[(3,4,7),(3,4,9)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(4,7,9)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms21 : SignedPoly := [((1),[(3,4,9),(3,4,7)]), ((-1023/1000),[(3,4,9)]), ((1023/1000),[(3,7,9)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 7) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms22 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (0,3,4) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,3,5) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,4,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (1,3,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (2,3,4) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (3,4,7) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (3,5,7) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨4,0,3,8,9⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 2 4 0 1 3 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 2 5 1 3 4 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 4 7 2 3 5 9

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,4,7,9)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,2,4) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,2,8) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 3 5 1 2 4 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (1,2,4,7)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (1,3,4,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (1,2,3) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   clause19_holds S hbox hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[36, 35, 13],⟨areaIndex (1,5,9),true,(281171/1000000)⟩⟩, .regular ⟨.polynomial 1,[35, 29, 34, 31, 4],⟨areaIndex (2,3,7),true,(59587/500000)⟩⟩,
   .regular ⟨.polynomial 2,[53, 20, 49, 35, 13],⟨areaIndex (2,3,8),true,(2809/25000)⟩⟩, .regular ⟨.polynomial 3,[53, 23, 52, 32, 7],⟨areaIndex (0,4,8),true,(5583/50000)⟩⟩,
   .regular ⟨.polynomial 4,[17, 58, 48, 44, 49, 43, 10],⟨areaIndex (0,5,7),true,(139553/1000000)⟩⟩, .regular ⟨.polynomial 5,[36, 44, 33, 46, 35, 45, 13],⟨areaIndex (4,5,7),true,(18021/100000)⟩⟩,
   .regular ⟨.polynomial 6,[34, 44, 31, 46, 33, 45, 14],⟨areaIndex (5,7,8),true,(26213/200000)⟩⟩, .regular ⟨.polynomial 7,[55, 36, 25, 57, 54, 38, 11],⟨areaIndex (0,5,8),true,(172941/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[63, 29, 58, 47, 61, 6, 15],⟨areaIndex (0,3,7),true,(107299/1000000)⟩⟩, .regular ⟨.polynomial 9,[49, 23, 8, 29, 46, 24, 9],⟨areaIndex (1,4,8),true,(5329/40000)⟩⟩,
   .regular ⟨.polynomial 10,[43, 24, 36, 30, 42, 25, 10],⟨areaIndex (2,4,8),true,(4871/40000)⟩⟩, .regular ⟨.polynomial 11,[33, 34, 42, 27, 44, 25, 15],⟨areaIndex (5,8,9),true,(92037/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(92037/500000)⟩, ⟨areaIndex (2,4,8),true,(4871/40000)⟩, ⟨areaIndex (1,4,8),true,(5329/40000)⟩,
   ⟨areaIndex (0,3,7),true,(107299/1000000)⟩, ⟨areaIndex (0,5,8),true,(172941/1000000)⟩, ⟨areaIndex (5,7,8),true,(26213/200000)⟩,
   ⟨areaIndex (4,5,7),true,(18021/100000)⟩, ⟨areaIndex (0,5,7),true,(139553/1000000)⟩, ⟨areaIndex (0,4,8),true,(5583/50000)⟩,
   ⟨areaIndex (2,3,8),true,(2809/25000)⟩, ⟨areaIndex (2,3,7),true,(59587/500000)⟩, ⟨areaIndex (1,5,9),true,(281171/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[59, 8, 32],⟨areaIndex (0,3,4),true,(14883/50000)⟩⟩, .regular ⟨.polynomial 13,[60, 5, 31],⟨areaIndex (0,3,5),true,(358941/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[9, 58, 27],⟨areaIndex (0,5,9),true,(325553/1000000)⟩⟩, .regular ⟨.polynomial 15,[58, 54, 13],⟨areaIndex (1,2,3),true,(152587/500000)⟩⟩,
   .regular ⟨.polynomial 16,[13, 5, 36],⟨areaIndex (2,3,4),true,(65427/200000)⟩⟩, .regular ⟨.polynomial 17,[35, 34, 10],⟨areaIndex (3,5,7),true,(63413/200000)⟩⟩,
   .regular ⟨.polynomial 18,[36, 34, 6],⟨areaIndex (3,5,9),true,(185037/500000)⟩⟩, .regular ⟨.polynomial 19,[41],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .support 20 ⟨areaIndex (3,4,7), areaIndex (3,4,9), areaIndex (4,7,9), (1023/1000)⟩ [41, 21] ⟨areaIndex (4,7,9),true,(35321/250000)⟩, .support 21 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [40, 23] ⟨areaIndex (3,7,9),true,(149283/1000000)⟩,
   .regular ⟨.polynomial 22,[6],⟨areaIndex (1,2,5),true,(152587/500000)⟩⟩, .regular ⟨.polynomial 23,[45],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(152587/500000)⟩, ⟨areaIndex (3,7,9),true,(149283/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(35321/250000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,5,9),true,(185037/500000)⟩,
   ⟨areaIndex (3,5,7),true,(63413/200000)⟩, ⟨areaIndex (2,3,4),true,(65427/200000)⟩, ⟨areaIndex (1,2,3),true,(152587/500000)⟩,
   ⟨areaIndex (0,5,9),true,(325553/1000000)⟩, ⟨areaIndex (0,3,5),true,(358941/1000000)⟩, ⟨areaIndex (0,3,4),true,(14883/50000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[7],⟨areaIndex (2,4,5),false,(134573/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[35, 3, 69, 16, 80, 9, 67],⟨areaIndex (1,2,7),true,(29517/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[34, 24, 65, 0, 79, 76, 13],⟨areaIndex (0,4,7),true,(41329/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, true⟩,[35, 25, 66, 1, 4, 67],⟨areaIndex (1,5,7),true,(72001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[33, 41, 63, 0, 18, 43, 42],⟨areaIndex (4,7,8),true,(96939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[33, 49, 18, 26, 79, 16],⟨areaIndex (0,4,8),true,(128941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[6, 12, 58, 28, 85, 84, 82],⟨areaIndex (0,1,7),true,(101023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[7, 13, 59, 29, 8, 71],⟨areaIndex (1,5,7),true,(21103/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[7, 26, 60, 62, 15, 65],⟨areaIndex (2,3,7),true,(8821/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[8, 27, 61, 63, 9, 55],⟨areaIndex (3,5,7),false,(25737/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[9, 28, 62, 64, 66, 53, 15],⟨areaIndex (3,7,9),true,(157003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[36, 49, 51, 55, 21, 81, 20],⟨areaIndex (0,5,8),true,(18481/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(18481/100000)⟩, ⟨areaIndex (3,7,9),true,(157003/1000000)⟩, ⟨areaIndex (3,5,7),false,(25737/40000)⟩,
   ⟨areaIndex (2,3,7),true,(8821/62500)⟩, ⟨areaIndex (1,5,7),true,(21103/125000)⟩, ⟨areaIndex (0,1,7),true,(101023/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(128941/1000000)⟩, ⟨areaIndex (4,7,8),true,(96939/1000000)⟩, ⟨areaIndex (1,5,7),true,(72001/500000)⟩,
   ⟨areaIndex (0,4,7),true,(41329/200000)⟩, ⟨areaIndex (1,2,7),true,(29517/250000)⟩, ⟨areaIndex (2,4,5),false,(134573/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[37, 50, 52, 56, 69, 67, 62],⟨areaIndex (2,5,8),true,(376383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[38, 51, 53, 57, 4, 67, 61],⟨areaIndex (2,7,8),true,(20373/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[39, 52, 54, 58, 20, 32, 51],⟨areaIndex (5,7,8),true,(150329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 0, 56, 57, 72, 6],⟨areaIndex (2,3,8),true,(120709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 1, 57, 58, 72, 66, 64],⟨areaIndex (2,8,9),true,(29971/250000)⟩⟩, .regular ⟨.polynomial 25,[3, 58],⟨areaIndex (2,3,5),true,(140343/200000)⟩⟩,
   .regular ⟨.polynomial 26,[89, 12, 62],⟨areaIndex (0,3,4),true,(314941/1000000)⟩⟩, .regular ⟨.polynomial 27,[90, 7, 61],⟨areaIndex (0,3,5),true,(37081/100000)⟩⟩,
   .regular ⟨.polynomial 28,[17, 88, 23],⟨areaIndex (0,4,9),true,(440929/1000000)⟩⟩, .regular ⟨.polynomial 29,[84, 80, 10],⟨areaIndex (1,3,9),true,(343003/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[14, 81, 59],⟨areaIndex (1,5,9),true,(44353/125000)⟩⟩, .regular ⟨.polynomial 30,[7, 36, 67],⟨areaIndex (2,3,4),true,(83871/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(83871/250000)⟩, ⟨areaIndex (1,5,9),true,(44353/125000)⟩, ⟨areaIndex (1,3,9),true,(343003/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(440929/1000000)⟩, ⟨areaIndex (0,3,5),true,(37081/100000)⟩, ⟨areaIndex (0,3,4),true,(314941/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(140343/200000)⟩, ⟨areaIndex (2,8,9),true,(29971/250000)⟩, ⟨areaIndex (2,3,8),true,(120709/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(150329/1000000)⟩, ⟨areaIndex (2,7,8),true,(20373/200000)⟩, ⟨areaIndex (2,5,8),true,(376383/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[68, 65, 19],⟨areaIndex (3,4,7),true,(282939/1000000)⟩⟩, .regular ⟨.polynomial 32,[67, 66, 10],⟨areaIndex (3,5,7),true,(336329/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[2, 78, 8, 80, 25],⟨areaIndex (2,3,7),true,(35839/250000)⟩⟩, .regular ⟨.polynomial 33,[9, 68, 0, 69, 17],⟨areaIndex (2,3,8),true,(24429/200000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 66, 7, 72, 53],⟨areaIndex (0,4,8),true,(34803/250000)⟩⟩, .regular ⟨.polynomial 35,[30, 3, 93, 81, 29],⟨areaIndex (1,5,7),true,(35061/200000)⟩⟩,
   .regular ⟨.polynomial 6,[82, 92, 16, 94, 17, 93, 62],⟨areaIndex (5,7,8),true,(151857/1000000)⟩⟩, .regular ⟨.polynomial 36,[109, 85, 94, 105, 24, 7, 62],⟨areaIndex (0,3,7),true,(23309/200000)⟩⟩,
   .regular ⟨.polynomial 7,[12, 45, 74, 106, 103, 87, 60],⟨areaIndex (0,5,8),true,(205167/1000000)⟩⟩, .regular ⟨.polynomial 37,[98, 85, 8, 34, 96, 88, 33],⟨areaIndex (1,4,7),true,(85473/500000)⟩⟩,
   .regular ⟨.polynomial 38,[39, 88, 84, 9, 90, 52, 34],⟨areaIndex (4,7,9),true,(143457/1000000)⟩⟩, .regular ⟨.polynomial 9,[99, 73, 12, 79, 13, 74, 39],⟨areaIndex (1,4,8),true,(154053/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(154053/1000000)⟩, ⟨areaIndex (4,7,9),true,(143457/1000000)⟩, ⟨areaIndex (1,4,7),true,(85473/500000)⟩,
   ⟨areaIndex (0,5,8),true,(205167/1000000)⟩, ⟨areaIndex (0,3,7),true,(23309/200000)⟩, ⟨areaIndex (5,7,8),true,(151857/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(35061/200000)⟩, ⟨areaIndex (0,4,8),true,(34803/250000)⟩, ⟨areaIndex (2,3,8),true,(24429/200000)⟩,
   ⟨areaIndex (2,3,7),true,(35839/250000)⟩, ⟨areaIndex (3,5,7),true,(336329/1000000)⟩, ⟨areaIndex (3,4,7),true,(282939/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 10,[18, 74, 86, 80, 92, 75, 40],⟨areaIndex (2,4,8),true,(126859/1000000)⟩⟩, .regular ⟨.polynomial 11,[83, 20, 92, 77, 19, 75, 65],⟨areaIndex (5,8,9),true,(189473/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[109, 9, 82],⟨areaIndex (0,3,4),true,(81303/250000)⟩⟩, .regular ⟨.polynomial 13,[110, 6, 81],⟨areaIndex (0,3,5),true,(391167/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[37, 108, 5],⟨areaIndex (0,4,9),true,(221551/500000)⟩⟩, .regular ⟨.polynomial 15,[39, 104, 14],⟨areaIndex (1,2,3),true,(44303/125000)⟩⟩,
   .regular ⟨.polynomial 16,[14, 5, 86],⟨areaIndex (2,3,4),true,(85501/250000)⟩⟩, .regular ⟨.polynomial 17,[85, 84, 12],⟨areaIndex (3,5,7),true,(337857/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[86, 84, 6],⟨areaIndex (3,5,9),true,(375473/1000000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (1,2,5),true,(44303/125000)⟩⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (2,4,5),false,(164499/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[83, 91, 18, 118, 40, 110, 13],⟨areaIndex (1,7,8),true,(523/5000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(523/5000)⟩, ⟨areaIndex (2,4,5),false,(164499/250000)⟩, ⟨areaIndex (1,2,5),true,(44303/125000)⟩,
   ⟨areaIndex (3,5,9),true,(375473/1000000)⟩, ⟨areaIndex (3,5,7),true,(337857/1000000)⟩, ⟨areaIndex (2,3,4),true,(85501/250000)⟩,
   ⟨areaIndex (1,2,3),true,(44303/125000)⟩, ⟨areaIndex (0,4,9),true,(221551/500000)⟩, ⟨areaIndex (0,3,5),true,(391167/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(81303/250000)⟩, ⟨areaIndex (5,8,9),true,(189473/1000000)⟩, ⟨areaIndex (2,4,8),true,(126859/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[82, 37, 116, 16, 127, 6, 114],⟨areaIndex (1,2,7),true,(123887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[81, 22, 112, 0, 126, 123, 10],⟨areaIndex (0,4,7),true,(42577/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[79, 87, 109, 20, 14, 89, 88],⟨areaIndex (4,7,8),true,(98979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[4, 69, 103, 105, 8, 33],⟨areaIndex (2,3,7),true,(147517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[5, 70, 104, 106, 52, 98],⟨areaIndex (3,5,7),false,(159367/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[78, 91, 93, 97, 14, 12],⟨areaIndex (0,4,8),true,(2211/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[79, 92, 94, 98, 2, 108, 102],⟨areaIndex (2,7,8),true,(322/3125)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[80, 93, 95, 99, 11, 73, 92],⟨areaIndex (5,7,8),true,(77079/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 0, 97, 98, 38, 4],⟨areaIndex (2,3,8),true,(61947/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 1, 98, 99, 113, 107, 105],⟨areaIndex (2,8,9),true,(24027/200000)⟩⟩,
   .regular ⟨.polynomial 25,[3, 99],⟨areaIndex (2,3,5),true,(70289/100000)⟩⟩, .regular ⟨.polynomial 26,[130, 5, 103],⟨areaIndex (0,3,4),true,(20469/62500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(20469/62500)⟩, ⟨areaIndex (2,3,5),true,(70289/100000)⟩, ⟨areaIndex (2,8,9),true,(24027/200000)⟩,
   ⟨areaIndex (2,3,8),true,(61947/500000)⟩, ⟨areaIndex (5,7,8),true,(77079/500000)⟩, ⟨areaIndex (2,7,8),true,(322/3125)⟩,
   ⟨areaIndex (0,4,8),true,(2211/15625)⟩, ⟨areaIndex (3,5,7),false,(159367/250000)⟩, ⟨areaIndex (2,3,7),true,(147517/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(98979/1000000)⟩, ⟨areaIndex (0,4,7),true,(42577/200000)⟩, ⟨areaIndex (1,2,7),true,(123887/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 28,[10, 128, 25],⟨areaIndex (0,4,9),true,(224671/500000)⟩⟩, .regular ⟨.polynomial 40,[12, 27, 115],⟨areaIndex (1,2,4),true,(387833/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 14, 7],⟨areaIndex (1,2,8),true,(331527/1000000)⟩⟩, .regular ⟨.polynomial 30,[6, 26, 107],⟨areaIndex (2,3,4),true,(343753/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[108, 105, 13],⟨areaIndex (3,4,7),true,(284979/1000000)⟩⟩, .regular ⟨.polynomial 32,[107, 106, 9],⟨areaIndex (3,5,7),true,(170079/500000)⟩⟩,
   .regular ⟨.polynomial 1,[2, 118, 7, 120, 19],⟨areaIndex (2,3,7),true,(14793/100000)⟩⟩, .regular ⟨.polynomial 33,[8, 108, 0, 109, 14],⟨areaIndex (2,3,8),true,(993/8000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 106, 7, 112, 93],⟨areaIndex (0,4,8),true,(5723/40000)⟩⟩, .regular ⟨.polynomial 35,[23, 3, 133, 121, 69],⟨areaIndex (1,5,7),true,(24383/125000)⟩⟩,
   .regular ⟨.polynomial 7,[30, 33, 112, 144, 141, 125, 98],⟨areaIndex (0,5,8),true,(106331/500000)⟩⟩, .regular ⟨.polynomial 37,[136, 123, 6, 25, 134, 126, 71],⟨areaIndex (1,4,7),true,(93553/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(93553/500000)⟩, ⟨areaIndex (0,5,8),true,(106331/500000)⟩, ⟨areaIndex (1,5,7),true,(24383/125000)⟩,
   ⟨areaIndex (0,4,8),true,(5723/40000)⟩, ⟨areaIndex (2,3,8),true,(993/8000)⟩, ⟨areaIndex (2,3,7),true,(14793/100000)⟩,
   ⟨areaIndex (3,5,7),true,(170079/500000)⟩, ⟨areaIndex (3,4,7),true,(284979/1000000)⟩, ⟨areaIndex (2,3,4),true,(343753/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(331527/1000000)⟩, ⟨areaIndex (1,2,4),true,(387833/1000000)⟩, ⟨areaIndex (0,4,9),true,(224671/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 42,[10, 114, 35, 136, 9, 118, 72],⟨areaIndex (1,4,8),true,(158527/1000000)⟩⟩, .regular ⟨.polynomial 38,[28, 127, 123, 8, 129, 91, 73],⟨areaIndex (4,7,9),true,(144639/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 112, 124, 118, 130, 113, 78],⟨areaIndex (2,4,8),true,(126997/1000000)⟩⟩, .regular ⟨.polynomial 11,[121, 17, 130, 115, 16, 113, 103],⟨areaIndex (5,8,9),true,(37939/200000)⟩⟩,
   .regular ⟨.polynomial 12,[147, 7, 120],⟨areaIndex (0,3,4),true,(13163/40000)⟩⟩, .regular ⟨.polynomial 13,[148, 6, 119],⟨areaIndex (0,3,5),true,(199331/500000)⟩⟩,
   .regular ⟨.polynomial 39,[28, 146, 4],⟨areaIndex (0,4,9),true,(112631/250000)⟩⟩, .regular ⟨.polynomial 15,[30, 142, 12],⟨areaIndex (1,2,3),true,(364817/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[31, 8, 134],⟨areaIndex (1,2,4),true,(403993/1000000)⟩⟩, .regular ⟨.polynomial 16,[13, 6, 125],⟨areaIndex (2,3,4),true,(172061/500000)⟩⟩,
   .regular ⟨.polynomial 18,[124, 122, 6],⟨areaIndex (3,5,9),true,(75139/200000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (1,2,5),true,(364817/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(364817/1000000)⟩, ⟨areaIndex (3,5,9),true,(75139/200000)⟩, ⟨areaIndex (2,3,4),true,(172061/500000)⟩,
   ⟨areaIndex (1,2,4),true,(403993/1000000)⟩, ⟨areaIndex (1,2,3),true,(364817/1000000)⟩, ⟨areaIndex (0,4,9),true,(112631/250000)⟩,
   ⟨areaIndex (0,3,5),true,(199331/500000)⟩, ⟨areaIndex (0,3,4),true,(13163/40000)⟩, ⟨areaIndex (5,8,9),true,(37939/200000)⟩,
   ⟨areaIndex (2,4,8),true,(126997/1000000)⟩, ⟨areaIndex (4,7,9),true,(144639/1000000)⟩, ⟨areaIndex (1,4,8),true,(158527/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 24,[2],⟨areaIndex (2,4,5),false,(327939/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[121, 129, 16, 156, 78, 148, 13],⟨areaIndex (1,7,8),true,(106781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[119, 12, 154, 36, 165, 5, 152],⟨areaIndex (1,2,7),true,(125861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[119, 20, 150, 0, 164, 161, 10],⟨areaIndex (0,4,7),true,(6691/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[117, 125, 147, 18, 15, 127, 126],⟨areaIndex (4,7,8),true,(99417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[4, 107, 141, 143, 7, 30],⟨areaIndex (2,3,7),true,(7423/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[5, 108, 142, 144, 90, 136],⟨areaIndex (3,5,7),false,(318299/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[116, 129, 131, 135, 14, 12],⟨areaIndex (0,4,8),true,(71791/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[117, 130, 132, 136, 2, 146, 140],⟨areaIndex (2,7,8),true,(51607/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[118, 131, 133, 137, 27, 111, 130],⟨areaIndex (5,7,8),true,(77291/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 0, 135, 136, 35, 4],⟨areaIndex (2,3,8),true,(31093/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 1, 136, 137, 151, 145, 143],⟨areaIndex (2,8,9),true,(30043/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(30043/250000)⟩, ⟨areaIndex (2,3,8),true,(31093/250000)⟩, ⟨areaIndex (5,7,8),true,(77291/500000)⟩,
   ⟨areaIndex (2,7,8),true,(51607/500000)⟩, ⟨areaIndex (0,4,8),true,(71791/500000)⟩, ⟨areaIndex (3,5,7),false,(318299/500000)⟩,
   ⟨areaIndex (2,3,7),true,(7423/50000)⟩, ⟨areaIndex (4,7,8),true,(99417/1000000)⟩, ⟨areaIndex (0,4,7),true,(6691/31250)⟩,
   ⟨areaIndex (1,2,7),true,(125861/1000000)⟩, ⟨areaIndex (1,7,8),true,(106781/1000000)⟩, ⟨areaIndex (2,4,5),false,(327939/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 25,[3, 137],⟨areaIndex (2,3,5),true,(87883/125000)⟩⟩, .regular ⟨.polynomial 26,[168, 5, 141],⟨areaIndex (0,3,4),true,(164791/500000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 166, 24],⟨areaIndex (0,4,9),true,(451751/1000000)⟩⟩, .regular ⟨.polynomial 40,[12, 27, 153],⟨areaIndex (1,2,4),true,(405967/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 14, 7],⟨areaIndex (1,2,8),true,(20991/62500)⟩⟩, .regular ⟨.polynomial 30,[6, 26, 145],⟨areaIndex (2,3,4),true,(344369/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[146, 143, 13],⟨areaIndex (3,4,7),true,(285417/1000000)⟩⟩, .regular ⟨.polynomial 32,[145, 144, 9],⟨areaIndex (3,5,7),true,(170291/500000)⟩⟩,
   .regular ⟨.polynomial 1,[2, 156, 7, 158, 19],⟨areaIndex (2,3,7),true,(3713/25000)⟩⟩, .regular ⟨.polynomial 33,[8, 146, 0, 147, 14],⟨areaIndex (2,3,8),true,(124407/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 144, 7, 150, 131],⟨areaIndex (0,4,8),true,(143901/1000000)⟩⟩, .regular ⟨.polynomial 35,[23, 3, 171, 159, 107],⟨areaIndex (1,5,7),true,(199133/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(199133/1000000)⟩, ⟨areaIndex (0,4,8),true,(143901/1000000)⟩, ⟨areaIndex (2,3,8),true,(124407/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(3713/25000)⟩, ⟨areaIndex (3,5,7),true,(170291/500000)⟩, ⟨areaIndex (3,4,7),true,(285417/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(344369/1000000)⟩, ⟨areaIndex (1,2,8),true,(20991/62500)⟩, ⟨areaIndex (1,2,4),true,(405967/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(451751/1000000)⟩, ⟨areaIndex (0,3,4),true,(164791/500000)⟩, ⟨areaIndex (2,3,5),true,(87883/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 7,[30, 33, 150, 182, 179, 163, 136],⟨areaIndex (0,5,8),true,(4287/20000)⟩⟩, .regular ⟨.polynomial 37,[174, 161, 6, 25, 172, 164, 109],⟨areaIndex (1,4,7),true,(47637/250000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 152, 35, 174, 9, 156, 110],⟨areaIndex (1,4,8),true,(160923/1000000)⟩⟩, .regular ⟨.polynomial 38,[28, 165, 161, 8, 167, 129, 111],⟨areaIndex (4,7,9),true,(36199/250000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 150, 162, 156, 168, 151, 116],⟨areaIndex (2,4,8),true,(63509/500000)⟩⟩, .regular ⟨.polynomial 11,[159, 17, 168, 153, 16, 151, 141],⟨areaIndex (5,8,9),true,(5929/31250)⟩⟩,
   .regular ⟨.polynomial 12,[185, 7, 158],⟨areaIndex (0,3,4),true,(329901/1000000)⟩⟩, .regular ⟨.polynomial 13,[186, 6, 157],⟨areaIndex (0,3,5),true,(8007/20000)⟩⟩,
   .regular ⟨.polynomial 39,[28, 184, 4],⟨areaIndex (0,4,9),true,(112977/250000)⟩⟩, .regular ⟨.polynomial 15,[30, 180, 12],⟨areaIndex (1,2,3),true,(367381/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[31, 8, 172],⟨areaIndex (1,2,4),true,(409409/1000000)⟩⟩, .regular ⟨.polynomial 44,[181, 8, 163],⟨areaIndex (1,3,4),true,(346923/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(346923/1000000)⟩, ⟨areaIndex (1,2,4),true,(409409/1000000)⟩, ⟨areaIndex (1,2,3),true,(367381/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(112977/250000)⟩, ⟨areaIndex (0,3,5),true,(8007/20000)⟩, ⟨areaIndex (0,3,4),true,(329901/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(5929/31250)⟩, ⟨areaIndex (2,4,8),true,(63509/500000)⟩, ⟨areaIndex (4,7,9),true,(36199/250000)⟩,
   ⟨areaIndex (1,4,8),true,(160923/1000000)⟩, ⟨areaIndex (1,4,7),true,(47637/250000)⟩, ⟨areaIndex (0,5,8),true,(4287/20000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 16,[14, 7, 164],⟨areaIndex (2,3,4),true,(13777/40000)⟩⟩, .regular ⟨.polynomial 18,[163, 161, 7],⟨areaIndex (3,5,9),true,(23483/62500)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (1,2,5),true,(367381/1000000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (2,4,5),false,(26223/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[160, 168, 17, 195, 117, 187, 14],⟨areaIndex (1,7,8),true,(53623/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[158, 13, 193, 37, 204, 6, 191],⟨areaIndex (1,2,7),true,(126433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[158, 21, 189, 0, 203, 200, 11],⟨areaIndex (0,4,7),true,(107209/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[156, 164, 186, 19, 16, 166, 165],⟨areaIndex (4,7,8),true,(99651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[4, 146, 180, 182, 7, 31],⟨areaIndex (2,3,7),true,(37149/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[5, 147, 181, 183, 129, 175],⟨areaIndex (3,5,7),false,(636473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[155, 168, 170, 174, 15, 13],⟨areaIndex (0,4,8),true,(143989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[156, 169, 171, 175, 2, 185, 179],⟨areaIndex (2,7,8),true,(103239/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(103239/1000000)⟩, ⟨areaIndex (0,4,8),true,(143989/1000000)⟩, ⟨areaIndex (3,5,7),false,(636473/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(37149/250000)⟩, ⟨areaIndex (4,7,8),true,(99651/1000000)⟩, ⟨areaIndex (0,4,7),true,(107209/500000)⟩,
   ⟨areaIndex (1,2,7),true,(126433/1000000)⟩, ⟨areaIndex (1,7,8),true,(53623/500000)⟩, ⟨areaIndex (2,4,5),false,(26223/40000)⟩,
   ⟨areaIndex (1,2,5),true,(367381/1000000)⟩, ⟨areaIndex (3,5,9),true,(23483/62500)⟩, ⟨areaIndex (2,3,4),true,(13777/40000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[157, 170, 172, 176, 28, 150, 169],⟨areaIndex (5,7,8),true,(7733/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 0, 174, 175, 36, 4],⟨areaIndex (2,3,8),true,(62221/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 1, 175, 176, 190, 184, 182],⟨areaIndex (2,8,9),true,(120177/1000000)⟩⟩, .regular ⟨.polynomial 25,[3, 176],⟨areaIndex (2,3,5),true,(703089/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[207, 5, 180],⟨areaIndex (0,3,4),true,(329989/1000000)⟩⟩, .regular ⟨.polynomial 28,[10, 205, 25],⟨areaIndex (0,4,9),true,(226107/500000)⟩⟩,
   .regular ⟨.polynomial 40,[12, 28, 192],⟨areaIndex (1,2,4),true,(409981/1000000)⟩⟩, .regular ⟨.polynomial 41,[13, 14, 7],⟨areaIndex (1,2,8),true,(168459/500000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 27, 184],⟨areaIndex (2,3,4),true,(17223/50000)⟩⟩, .regular ⟨.polynomial 31,[185, 182, 13],⟨areaIndex (3,4,7),true,(285651/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[184, 183, 9],⟨areaIndex (3,5,7),true,(17033/50000)⟩⟩, .regular ⟨.polynomial 1,[2, 195, 7, 197, 19],⟨areaIndex (2,3,7),true,(29721/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(29721/200000)⟩, ⟨areaIndex (3,5,7),true,(17033/50000)⟩, ⟨areaIndex (3,4,7),true,(285651/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(17223/50000)⟩, ⟨areaIndex (1,2,8),true,(168459/500000)⟩, ⟨areaIndex (1,2,4),true,(409981/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(226107/500000)⟩, ⟨areaIndex (0,3,4),true,(329989/1000000)⟩, ⟨areaIndex (2,3,5),true,(703089/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(120177/1000000)⟩, ⟨areaIndex (2,3,8),true,(62221/500000)⟩, ⟨areaIndex (5,7,8),true,(7733/50000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 33,[8, 185, 0, 186, 14],⟨areaIndex (2,3,8),true,(124447/1000000)⟩⟩, .regular ⟨.polynomial 34,[8, 183, 7, 189, 170],⟨areaIndex (0,4,8),true,(72031/500000)⟩⟩,
   .regular ⟨.polynomial 35,[23, 3, 210, 198, 146],⟨areaIndex (1,5,7),true,(200127/1000000)⟩⟩, .regular ⟨.polynomial 5,[202, 210, 199, 27, 201, 211, 179],⟨areaIndex (4,5,7),true,(11271/62500)⟩⟩,
   .regular ⟨.polynomial 7,[32, 35, 190, 222, 219, 203, 176],⟨areaIndex (0,5,8),true,(53681/250000)⟩⟩, .regular ⟨.polynomial 37,[29, 201, 7, 26, 212, 204, 149],⟨areaIndex (1,4,7),true,(95773/500000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 192, 37, 214, 10, 196, 150],⟨areaIndex (1,4,8),true,(161457/1000000)⟩⟩, .regular ⟨.polynomial 38,[29, 205, 201, 9, 207, 3, 151],⟨areaIndex (4,7,9),true,(36221/250000)⟩⟩,
   .regular ⟨.polynomial 10,[16, 190, 202, 196, 208, 191, 156],⟨areaIndex (2,4,8),true,(127021/1000000)⟩⟩, .regular ⟨.polynomial 11,[199, 18, 208, 193, 17, 191, 181],⟨areaIndex (5,8,9),true,(189733/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[225, 8, 198],⟨areaIndex (0,3,4),true,(165031/500000)⟩⟩, .regular ⟨.polynomial 13,[226, 6, 197],⟨areaIndex (0,3,5),true,(100181/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(100181/250000)⟩, ⟨areaIndex (0,3,4),true,(165031/500000)⟩, ⟨areaIndex (5,8,9),true,(189733/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(127021/1000000)⟩, ⟨areaIndex (4,7,9),true,(36221/250000)⟩, ⟨areaIndex (1,4,8),true,(161457/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(95773/500000)⟩, ⟨areaIndex (0,5,8),true,(53681/250000)⟩, ⟨areaIndex (4,5,7),true,(11271/62500)⟩,
   ⟨areaIndex (1,5,7),true,(200127/1000000)⟩, ⟨areaIndex (0,4,8),true,(72031/500000)⟩, ⟨areaIndex (2,3,8),true,(124447/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 39,[29, 224, 4],⟨areaIndex (0,4,9),true,(226151/500000)⟩⟩, .regular ⟨.polynomial 15,[31, 220, 13],⟨areaIndex (1,2,3),true,(184019/500000)⟩⟩,
   .regular ⟨.polynomial 43,[32, 8, 212],⟨areaIndex (1,2,4),true,(410979/1000000)⟩⟩, .regular ⟨.polynomial 44,[221, 8, 203],⟨areaIndex (1,3,4),true,(347457/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[15, 7, 204],⟨areaIndex (2,3,4),true,(86117/250000)⟩⟩, .regular ⟨.polynomial 18,[203, 201, 7],⟨areaIndex (3,5,9),true,(375733/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (1,2,5),true,(184019/500000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (2,4,5),false,(163883/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[200, 208, 18, 235, 157, 227, 14],⟨areaIndex (1,7,8),true,(5369/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[198, 13, 233, 38, 244, 6, 231],⟨areaIndex (1,2,7),true,(126599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[198, 22, 229, 0, 243, 240, 11],⟨areaIndex (0,4,7),true,(214493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[196, 204, 226, 20, 16, 206, 205],⟨areaIndex (4,7,8),true,(12463/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(12463/125000)⟩, ⟨areaIndex (0,4,7),true,(214493/1000000)⟩, ⟨areaIndex (1,2,7),true,(126599/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(5369/50000)⟩, ⟨areaIndex (2,4,5),false,(163883/250000)⟩, ⟨areaIndex (1,2,5),true,(184019/500000)⟩,
   ⟨areaIndex (3,5,9),true,(375733/1000000)⟩, ⟨areaIndex (2,3,4),true,(86117/250000)⟩, ⟨areaIndex (1,3,4),true,(347457/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(410979/1000000)⟩, ⟨areaIndex (1,2,3),true,(184019/500000)⟩, ⟨areaIndex (0,4,9),true,(226151/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[4, 20, 220, 222, 7, 32],⟨areaIndex (2,3,7),true,(18577/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[5, 21, 221, 223, 169, 215],⟨areaIndex (3,5,7),false,(127291/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[195, 208, 210, 214, 15, 13],⟨areaIndex (0,4,8),true,(144091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[196, 209, 211, 215, 2, 225, 219],⟨areaIndex (2,7,8),true,(103243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[197, 210, 212, 216, 29, 24, 209],⟨areaIndex (5,7,8),true,(154697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 0, 214, 215, 37, 4],⟨areaIndex (2,3,8),true,(31113/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 1, 215, 216, 230, 224, 222],⟨areaIndex (2,8,9),true,(60089/500000)⟩⟩, .regular ⟨.polynomial 25,[3, 216],⟨areaIndex (2,3,5),true,(703093/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[247, 5, 220],⟨areaIndex (0,3,4),true,(330091/1000000)⟩⟩, .regular ⟨.polynomial 28,[10, 245, 25],⟨areaIndex (0,4,9),true,(452377/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[12, 28, 232],⟨areaIndex (1,2,4),true,(82229/200000)⟩⟩, .regular ⟨.polynomial 41,[13, 14, 7],⟨areaIndex (1,2,8),true,(168611/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(168611/500000)⟩, ⟨areaIndex (1,2,4),true,(82229/200000)⟩, ⟨areaIndex (0,4,9),true,(452377/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(330091/1000000)⟩, ⟨areaIndex (2,3,5),true,(703093/1000000)⟩, ⟨areaIndex (2,8,9),true,(60089/500000)⟩,
   ⟨areaIndex (2,3,8),true,(31113/250000)⟩, ⟨areaIndex (5,7,8),true,(154697/1000000)⟩, ⟨areaIndex (2,7,8),true,(103243/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(144091/1000000)⟩, ⟨areaIndex (3,5,7),false,(127291/200000)⟩, ⟨areaIndex (2,3,7),true,(18577/125000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 30,[6, 27, 224],⟨areaIndex (2,3,4),true,(344473/1000000)⟩⟩, .regular ⟨.polynomial 31,[225, 222, 13],⟨areaIndex (3,4,7),true,(35713/125000)⟩⟩,
   .regular ⟨.polynomial 32,[224, 223, 9],⟨areaIndex (3,5,7),true,(340697/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 235, 7, 237, 19],⟨areaIndex (2,3,7),true,(148617/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[8, 225, 0, 226, 14],⟨areaIndex (2,3,8),true,(124453/1000000)⟩⟩, .regular ⟨.polynomial 34,[8, 223, 7, 229, 210],⟨areaIndex (0,4,8),true,(14411/100000)⟩⟩,
   .regular ⟨.polynomial 35,[23, 3, 250, 238, 186],⟨areaIndex (1,5,7),true,(200389/1000000)⟩⟩, .regular ⟨.polynomial 5,[242, 250, 239, 27, 241, 251, 219],⟨areaIndex (4,5,7),true,(22551/125000)⟩⟩,
   .regular ⟨.polynomial 7,[32, 35, 230, 262, 259, 243, 216],⟨areaIndex (0,5,8),true,(42961/200000)⟩⟩, .regular ⟨.polynomial 37,[29, 241, 7, 26, 252, 244, 189],⟨areaIndex (1,4,7),true,(191829/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 232, 37, 254, 10, 236, 190],⟨areaIndex (1,4,8),true,(16161/100000)⟩⟩, .regular ⟨.polynomial 38,[29, 245, 241, 9, 247, 3, 191],⟨areaIndex (4,7,9),true,(144909/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(144909/1000000)⟩, ⟨areaIndex (1,4,8),true,(16161/100000)⟩, ⟨areaIndex (1,4,7),true,(191829/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(42961/200000)⟩, ⟨areaIndex (4,5,7),true,(22551/125000)⟩, ⟨areaIndex (1,5,7),true,(200389/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(14411/100000)⟩, ⟨areaIndex (2,3,8),true,(124453/1000000)⟩, ⟨areaIndex (2,3,7),true,(148617/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(340697/1000000)⟩, ⟨areaIndex (3,4,7),true,(35713/125000)⟩, ⟨areaIndex (2,3,4),true,(344473/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 11,[238, 17, 247, 232, 16, 230, 220],⟨areaIndex (5,8,9),true,(94867/500000)⟩⟩, .regular ⟨.polynomial 12,[264, 7, 237],⟨areaIndex (0,3,4),true,(33011/100000)⟩⟩,
   .regular ⟨.polynomial 13,[265, 5, 236],⟨areaIndex (0,3,5),true,(80161/200000)⟩⟩, .regular ⟨.polynomial 39,[28, 263, 3],⟨areaIndex (0,4,9),true,(226201/500000)⟩⟩,
   .regular ⟨.polynomial 15,[30, 259, 12],⟨areaIndex (1,2,3),true,(46027/125000)⟩⟩, .regular ⟨.polynomial 43,[31, 7, 251],⟨areaIndex (1,2,4),true,(102857/250000)⟩⟩,
   .regular ⟨.polynomial 44,[260, 7, 242],⟨areaIndex (1,3,4),true,(34761/100000)⟩⟩, .regular ⟨.polynomial 16,[14, 46, 243],⟨areaIndex (2,3,4),true,(172237/500000)⟩⟩,
   .regular ⟨.polynomial 18,[242, 240, 7],⟨areaIndex (3,5,9),true,(187867/500000)⟩⟩, .regular ⟨.polynomial 22,[4],⟨areaIndex (1,2,5),true,(46027/125000)⟩⟩,
   .regular ⟨.polynomial 24,[2],⟨areaIndex (2,4,5),false,(327763/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[239, 247, 17, 274, 196, 266, 13],⟨areaIndex (1,7,8),true,(53709/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(53709/500000)⟩, ⟨areaIndex (2,4,5),false,(327763/500000)⟩, ⟨areaIndex (1,2,5),true,(46027/125000)⟩,
   ⟨areaIndex (3,5,9),true,(187867/500000)⟩, ⟨areaIndex (2,3,4),true,(172237/500000)⟩, ⟨areaIndex (1,3,4),true,(34761/100000)⟩,
   ⟨areaIndex (1,2,4),true,(102857/250000)⟩, ⟨areaIndex (1,2,3),true,(46027/125000)⟩, ⟨areaIndex (0,4,9),true,(226201/500000)⟩,
   ⟨areaIndex (0,3,5),true,(80161/200000)⟩, ⟨areaIndex (0,3,4),true,(33011/100000)⟩, ⟨areaIndex (5,8,9),true,(94867/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[237, 12, 272, 37, 283, 6, 270],⟨areaIndex (1,2,7),true,(63323/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[237, 21, 268, 0, 282, 279, 11],⟨areaIndex (0,4,7),true,(107257/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[235, 243, 265, 19, 15, 245, 244],⟨areaIndex (4,7,8),true,(99719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[4, 19, 259, 261, 7, 31],⟨areaIndex (2,3,7),true,(148619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[5, 20, 260, 262, 264, 251, 7],⟨areaIndex (3,7,9),true,(159499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[234, 247, 249, 253, 15, 13],⟨areaIndex (0,4,8),true,(144119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[235, 248, 250, 254, 27, 22, 247],⟨areaIndex (5,7,8),true,(154717/1000000)⟩⟩, .regular ⟨.polynomial 26,[282, 1, 255],⟨areaIndex (0,3,4),true,(330119/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 280, 20],⟨areaIndex (0,4,9),true,(452423/1000000)⟩⟩, .regular ⟨.polynomial 45,[8, 276, 5],⟨areaIndex (1,2,3),true,(73653/200000)⟩⟩,
   .regular ⟨.polynomial 40,[9, 24, 268],⟨areaIndex (1,2,4),true,(16459/40000)⟩⟩, .regular ⟨.polynomial 41,[10, 11, 43],⟨areaIndex (1,2,8),true,(337307/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(337307/1000000)⟩, ⟨areaIndex (1,2,4),true,(16459/40000)⟩, ⟨areaIndex (1,2,3),true,(73653/200000)⟩,
   ⟨areaIndex (0,4,9),true,(452423/1000000)⟩, ⟨areaIndex (0,3,4),true,(330119/1000000)⟩, ⟨areaIndex (5,7,8),true,(154717/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(144119/1000000)⟩, ⟨areaIndex (3,7,9),true,(159499/1000000)⟩, ⟨areaIndex (2,3,7),true,(148619/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(99719/1000000)⟩, ⟨areaIndex (0,4,7),true,(107257/500000)⟩, ⟨areaIndex (1,2,7),true,(63323/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 29,[279, 275, 7],⟨areaIndex (1,3,9),true,(345499/1000000)⟩⟩, .regular ⟨.polynomial 31,[261, 258, 10],⟨areaIndex (3,4,7),true,(285719/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[260, 259, 7],⟨areaIndex (3,5,7),true,(340717/1000000)⟩⟩, .regular ⟨.polynomial 34,[7, 257, 6, 263, 244],⟨areaIndex (0,4,8),true,(36031/250000)⟩⟩,
   .regular ⟨.polynomial 35,[18, 1, 284, 272, 220],⟨areaIndex (1,5,7),true,(12529/62500)⟩⟩, .regular ⟨.polynomial 5,[276, 284, 273, 22, 275, 285, 253],⟨areaIndex (4,5,7),true,(45107/250000)⟩⟩,
   .regular ⟨.polynomial 7,[27, 69, 264, 296, 293, 277, 250],⟨areaIndex (0,5,8),true,(214823/1000000)⟩⟩, .regular ⟨.polynomial 37,[24, 275, 5, 21, 286, 278, 223],⟨areaIndex (1,4,7),true,(191907/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 266, 71, 288, 8, 270, 224],⟨areaIndex (1,4,8),true,(40413/250000)⟩⟩, .regular ⟨.polynomial 38,[24, 279, 275, 7, 281, 3, 225],⟨areaIndex (4,7,9),true,(28983/200000)⟩⟩,
   .regular ⟨.polynomial 12,[297, 6, 270],⟨areaIndex (0,3,4),true,(82531/250000)⟩⟩, .regular ⟨.polynomial 13,[298, 4, 269],⟨areaIndex (0,3,5),true,(400823/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(400823/1000000)⟩, ⟨areaIndex (0,3,4),true,(82531/250000)⟩, ⟨areaIndex (4,7,9),true,(28983/200000)⟩,
   ⟨areaIndex (1,4,8),true,(40413/250000)⟩, ⟨areaIndex (1,4,7),true,(191907/1000000)⟩, ⟨areaIndex (0,5,8),true,(214823/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(45107/250000)⟩, ⟨areaIndex (1,5,7),true,(12529/62500)⟩, ⟨areaIndex (0,4,8),true,(36031/250000)⟩,
   ⟨areaIndex (3,5,7),true,(340717/1000000)⟩, ⟨areaIndex (3,4,7),true,(285719/1000000)⟩, ⟨areaIndex (1,3,9),true,(345499/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 39,[22, 296, 2],⟨areaIndex (0,4,9),true,(452429/1000000)⟩⟩, .regular ⟨.polynomial 43,[24, 5, 283],⟨areaIndex (1,2,4),true,(411553/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[292, 5, 274],⟨areaIndex (1,3,4),true,(86913/250000)⟩⟩, .regular ⟨.polynomial 22,[17],⟨areaIndex (1,2,5),true,(73653/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[268, 276, 12, 303, 225, 295, 8],⟨areaIndex (1,7,8),true,(107429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[266, 7, 301, 27, 312, 3, 299],⟨areaIndex (1,2,7),true,(6333/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[266, 26, 297, 0, 311, 308, 7],⟨areaIndex (0,4,7),true,(214521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[264, 272, 294, 14, 10, 274, 273],⟨areaIndex (4,7,8),true,(99723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[261, 274, 276, 280, 9, 7],⟨areaIndex (0,4,8),true,(72063/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[262, 275, 277, 281, 18, 15, 274],⟨areaIndex (5,7,8),true,(6189/40000)⟩⟩,
   .regular ⟨.polynomial 26,[309, 1, 282],⟨areaIndex (0,3,4),true,(165063/500000)⟩⟩, .regular ⟨.polynomial 28,[4, 307, 13],⟨areaIndex (0,4,9),true,(113109/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(113109/250000)⟩, ⟨areaIndex (0,3,4),true,(165063/500000)⟩, ⟨areaIndex (5,7,8),true,(6189/40000)⟩,
   ⟨areaIndex (0,4,8),true,(72063/500000)⟩, ⟨areaIndex (4,7,8),true,(99723/1000000)⟩, ⟨areaIndex (0,4,7),true,(214521/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(6333/50000)⟩, ⟨areaIndex (1,7,8),true,(107429/1000000)⟩, ⟨areaIndex (1,2,5),true,(73653/200000)⟩,
   ⟨areaIndex (1,3,4),true,(86913/250000)⟩, ⟨areaIndex (1,2,4),true,(411553/1000000)⟩, ⟨areaIndex (0,4,9),true,(452429/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 45,[6, 303, 32],⟨areaIndex (1,2,3),true,(368279/1000000)⟩⟩, .regular ⟨.polynomial 40,[7, 17, 295],⟨areaIndex (1,2,4),true,(411567/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[8, 9, 70],⟨areaIndex (1,2,8),true,(84333/250000)⟩⟩, .regular ⟨.polynomial 31,[287, 284, 7],⟨areaIndex (3,4,7),true,(285723/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[286, 285, 6],⟨areaIndex (3,5,7),true,(13629/40000)⟩⟩, .regular ⟨.polynomial 34,[6, 283, 5, 289, 270],⟨areaIndex (0,4,8),true,(2252/15625)⟩⟩,
   .regular ⟨.polynomial 35,[14, 1, 310, 298, 246],⟨areaIndex (1,5,7),true,(40097/200000)⟩⟩, .regular ⟨.polynomial 5,[302, 310, 299, 16, 301, 311, 279],⟨areaIndex (4,5,7),true,(90217/500000)⟩⟩,
   .regular ⟨.polynomial 7,[20, 95, 290, 322, 319, 303, 276],⟨areaIndex (0,5,8),true,(214827/1000000)⟩⟩, .regular ⟨.polynomial 37,[18, 301, 5, 17, 312, 304, 249],⟨areaIndex (1,4,7),true,(191929/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[8, 292, 97, 314, 7, 296, 250],⟨areaIndex (1,4,8),true,(2526/15625)⟩⟩, .regular ⟨.polynomial 38,[50, 305, 301, 7, 307, 3, 251],⟨areaIndex (4,7,9),true,(144917/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(144917/1000000)⟩, ⟨areaIndex (1,4,8),true,(2526/15625)⟩, ⟨areaIndex (1,4,7),true,(191929/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(214827/1000000)⟩, ⟨areaIndex (4,5,7),true,(90217/500000)⟩, ⟨areaIndex (1,5,7),true,(40097/200000)⟩,
   ⟨areaIndex (0,4,8),true,(2252/15625)⟩, ⟨areaIndex (3,5,7),true,(13629/40000)⟩, ⟨areaIndex (3,4,7),true,(285723/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(84333/250000)⟩, ⟨areaIndex (1,2,4),true,(411567/1000000)⟩, ⟨areaIndex (1,2,3),true,(368279/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 12,[323, 6, 296],⟨areaIndex (0,3,4),true,(20633/62500)⟩⟩, .regular ⟨.polynomial 13,[324, 4, 295],⟨areaIndex (0,3,5),true,(400827/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[20, 4, 308],⟨areaIndex (1,2,4),true,(411589/1000000)⟩⟩, .regular ⟨.polynomial 44,[317, 4, 299],⟨areaIndex (1,3,4),true,(21729/62500)⟩⟩,
   .regular ⟨.polynomial 22,[15],⟨areaIndex (1,2,5),true,(368279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[293, 301, 11, 328, 250, 320, 7],⟨areaIndex (1,7,8),true,(13429/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[291, 6, 326, 23, 337, 3, 324],⟨areaIndex (1,2,7),true,(126663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[291, 51, 322, 0, 336, 333, 6],⟨areaIndex (0,4,7),true,(107261/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[289, 297, 319, 13, 9, 299, 298],⟨areaIndex (4,7,8),true,(24931/250000)⟩⟩, .regular ⟨.polynomial 28,[1, 329, 9],⟨areaIndex (0,4,9),true,(452439/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[3, 325, 54],⟨areaIndex (1,2,3),true,(184141/500000)⟩⟩, .regular ⟨.polynomial 40,[4, 13, 317],⟨areaIndex (1,2,4),true,(51449/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(51449/125000)⟩, ⟨areaIndex (1,2,3),true,(184141/500000)⟩, ⟨areaIndex (0,4,9),true,(452439/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(24931/250000)⟩, ⟨areaIndex (0,4,7),true,(107261/500000)⟩, ⟨areaIndex (1,2,7),true,(126663/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(13429/125000)⟩, ⟨areaIndex (1,2,5),true,(368279/1000000)⟩, ⟨areaIndex (1,3,4),true,(21729/62500)⟩,
   ⟨areaIndex (1,2,4),true,(411589/1000000)⟩, ⟨areaIndex (0,3,5),true,(400827/1000000)⟩, ⟨areaIndex (0,3,4),true,(20633/62500)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 41,[5, 6, 92],⟨areaIndex (1,2,8),true,(168669/500000)⟩⟩, .regular ⟨.polynomial 31,[309, 306, 4],⟨areaIndex (3,4,7),true,(71431/250000)⟩⟩,
   .regular ⟨.polynomial 34,[13, 304, 4, 310, 291],⟨areaIndex (0,4,8),true,(144129/1000000)⟩⟩, .regular ⟨.polynomial 5,[322, 330, 319, 11, 321, 331, 299],⟨areaIndex (4,5,7),true,(45109/250000)⟩⟩,
   .regular ⟨.polynomial 37,[12, 320, 2, 11, 331, 323, 268],⟨areaIndex (1,4,7),true,(38387/200000)⟩⟩, .regular ⟨.polynomial 42,[5, 311, 116, 333, 4, 315, 269],⟨areaIndex (1,4,8),true,(40417/250000)⟩⟩,
   .regular ⟨.polynomial 38,[69, 324, 320, 4, 326, 2, 270],⟨areaIndex (4,7,9),true,(72459/500000)⟩⟩, .regular ⟨.polynomial 43,[12, 2, 325],⟨areaIndex (1,2,4),true,(205799/500000)⟩⟩,
   .regular ⟨.polynomial 44,[334, 2, 316],⟨areaIndex (1,3,4),true,(86917/250000)⟩⟩, .regular ⟨.polynomial 22,[10],⟨areaIndex (1,2,5),true,(184141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[310, 318, 7, 345, 267, 337, 5],⟨areaIndex (1,7,8),true,(107433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[308, 4, 343, 15, 354, 3, 341],⟨areaIndex (1,2,7),true,(15833/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(15833/125000)⟩, ⟨areaIndex (1,7,8),true,(107433/1000000)⟩, ⟨areaIndex (1,2,5),true,(184141/500000)⟩,
   ⟨areaIndex (1,3,4),true,(86917/250000)⟩, ⟨areaIndex (1,2,4),true,(205799/500000)⟩, ⟨areaIndex (4,7,9),true,(72459/500000)⟩,
   ⟨areaIndex (1,4,8),true,(40417/250000)⟩, ⟨areaIndex (1,4,7),true,(38387/200000)⟩, ⟨areaIndex (4,5,7),true,(45109/250000)⟩,
   ⟨areaIndex (0,4,8),true,(144129/1000000)⟩, ⟨areaIndex (3,4,7),true,(71431/250000)⟩, ⟨areaIndex (1,2,8),true,(168669/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 41,[0, 1, 104],⟨areaIndex (1,2,8),true,(16867/50000)⟩⟩, .regular ⟨.polynomial 37,[4, 329, 11, 3, 340, 332, 277],⟨areaIndex (1,4,7),true,(2999/15625)⟩⟩,
   .regular ⟨.polynomial 43,[2, 0, 332],⟨areaIndex (1,2,4),true,(1029/2500)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(1029/2500)⟩, ⟨areaIndex (1,4,7),true,(2999/15625)⟩, ⟨areaIndex (1,2,8),true,(16867/50000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(400827/1000000)⟩, ⟨areaIndex (1,2,4),true,(1029/2500)⟩, ⟨areaIndex (1,2,8),true,(16867/50000)⟩,
   ⟨areaIndex (1,3,9),true,(345499/1000000)⟩, ⟨areaIndex (3,4,7),true,(71431/250000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩]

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
  have hsub : exported.all (state25.contains) = true := by decide +kernel
  intro e he
  exact hb26 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmphhStage0
