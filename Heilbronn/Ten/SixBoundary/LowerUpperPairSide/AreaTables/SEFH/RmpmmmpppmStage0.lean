module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_FH/rmpmmmpppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmmmpppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(44413/62500)), ((21139/200000),(201211/500000)), ((10163/20000),(881577/1000000)), ((147567/200000),(907/1000)), ((381769/1000000),(772319/1000000)), ((147567/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((260627/500000),(172317/200000)), ((252319/1000000),(632169/1000000)), ((95021/500000),(593901/1000000)), ((214729/500000),(177867/200000)), ((71/100),(1)), ((119863/1000000),(23997/100000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (3,5,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (4,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(184859129267/250000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(513602494647/1000000000000)⟩,
   ⟨areaIndex (2,3,5),false,(19054841/20000000)⟩, ⟨areaIndex (2,3,4),false,(606477567/1000000000)⟩, ⟨areaIndex (1,5,9),false,(18393372583/20000000000)⟩,
   ⟨areaIndex (1,4,5),false,(772319/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,1,3),false,(49352528839/62500000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(29015589307/100000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(381769/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(147567/200000)⟩, ⟨areaIndex (1,5,9),true,(34397165227/125000000000)⟩, ⟨areaIndex (1,5,7),true,(94608562669/500000000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(147567/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(26146415647/62500000000)⟩, ⟨areaIndex (0,2,3),true,(2169427359/5000000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (184859129267/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (513602494647/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (19054841/20000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (606477567/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (18393372583/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (772319/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (49352528839/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (29015589307/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (381769/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (147567/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (34397165227/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (94608562669/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (147567/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (26146415647/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (2169427359/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (3,4,9) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,5,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,2,5,7,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,0,1,3,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨7,3,4,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 3 4 5 7 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 4 7 2 3 5 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 4 8 1 2 3 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 4 8 1 3 5 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 4 9 2 3 5 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 5 8 3 4 7 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 5 9 0 1 4 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 5 9 1 2 3 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 5 9 1 3 4 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 7 9 1 2 3 5

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,1,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,2,3,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,3,7,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,4,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,3,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (3,4,7,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def terms25 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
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

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((-1),[(5,7,8)]), ((-1),[(7,8,9)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (0,1,4) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (1,2,3) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (1,4,5) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (3,5,7) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (4,5,7) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (4,5,9) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨5,1,3,4,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨9,2,4,5,7⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 3 5 2 4 7 9

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 3 7 0 1 2 4

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 4 9 3 5 7 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 5 7 0 1 4 8

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 5 7 0 2 4 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 7 9 0 2 3 4

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (0,2,4,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,4,8,9)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (2,4,5,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (3,5,7,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (4,5,8,9)

def clause57 : Clause := [(relation57.index facts false).getD []]

def terms58 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms59 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation60 : Relation := .fan (0,2,3) 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (0,3,5) 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (0,3,9) 7

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .fan (0,4,7) 8

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .fan (0,4,9) 8

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .fan (1,3,9) 7

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .fan (2,3,4) 7

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .fan (2,4,5) 8

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨5,0,2,3,7⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨8,0,3,4,5⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 1 8 2 3 4 5

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 1 8 2 3 5 9

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 1 8 3 4 5 9

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .six 2 3 0 4 7 9

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 2 5 1 3 8 9

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 3 5 1 2 4 9

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 3 5 1 4 8 9

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 3 5 2 4 8 9

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .six 4 8 0 1 2 9

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 4 8 0 1 3 9

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .six 4 8 0 1 7 9

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 4 9 1 2 3 5

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .six 5 8 0 1 3 7

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .six 7 9 0 1 3 4

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .six 7 9 1 3 4 5

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .affine (0,3,7,9)

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .fan (0,3,4) 8

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .fan (2,3,5) 8

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .plucker ⟨4,0,1,2,3⟩

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .plucker ⟨4,0,1,2,9⟩

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .plucker ⟨4,0,1,3,9⟩

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause94 : Clause := [(relation94.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   clause25_holds S hbox hs,
   clause26_holds S hbox hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   clause58_holds S hbox hs,
   clause59_holds S hs,
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 18, 14],⟨areaIndex (3,4,7),false,(327603/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 19, 13],⟨areaIndex (3,5,7),false,(628107/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[3, 23, 20],⟨areaIndex (5,7,9),false,(442107/1000000)⟩⟩, .regular ⟨.polynomial 2,[53, 39, 51, 41, 14],⟨areaIndex (1,2,5),true,(119757/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[40, 26, 38, 28, 5],⟨areaIndex (1,3,4),true,(71183/250000)⟩⟩, .regular ⟨.polynomial 4,[34, 24, 33, 26, 8],⟨areaIndex (3,7,9),true,(94977/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[54, 25, 48, 37, 14],⟨areaIndex (0,5,9),true,(142719/1000000)⟩⟩, .regular ⟨.polynomial 6,[43, 20, 39, 27, 5],⟨areaIndex (1,5,8),true,(68631/500000)⟩⟩,
   .regular ⟨.polynomial 7,[29, 22, 2, 25, 5],⟨areaIndex (3,4,7),true,(59313/500000)⟩⟩, .regular ⟨.polynomial 8,[46, 28, 40, 37, 16],⟨areaIndex (2,5,9),true,(128041/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[27, 38, 24, 40, 25, 39, 14],⟨areaIndex (5,7,9),true,(200419/1000000)⟩⟩, .regular ⟨.polynomial 10,[41, 25, 1, 2, 39, 28, 12],⟨areaIndex (2,4,7),true,(26963/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(26963/200000)⟩, ⟨areaIndex (5,7,9),true,(200419/1000000)⟩, ⟨areaIndex (2,5,9),true,(128041/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(59313/500000)⟩, ⟨areaIndex (1,5,8),true,(68631/500000)⟩, ⟨areaIndex (0,5,9),true,(142719/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(94977/1000000)⟩, ⟨areaIndex (1,3,4),true,(71183/250000)⟩, ⟨areaIndex (1,2,5),true,(119757/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(442107/1000000)⟩, ⟨areaIndex (3,5,7),false,(628107/1000000)⟩, ⟨areaIndex (3,4,7),false,(327603/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[50, 28, 42, 45, 8, 35, 20],⟨areaIndex (2,4,8),true,(1668/15625)⟩⟩, .regular ⟨.polynomial 12,[32, 46, 44, 36, 47, 29, 21],⟨areaIndex (4,8,9),true,(7327/62500)⟩⟩,
   .regular ⟨.polynomial 13,[44, 28, 35, 40, 43, 29, 16],⟨areaIndex (2,5,7),true,(236661/1000000)⟩⟩, .regular ⟨.polynomial 14,[29, 35, 9, 31, 37, 28, 14],⟨areaIndex (5,8,9),true,(26513/200000)⟩⟩,
   .regular ⟨.polynomial 15,[65, 0, 49, 9, 56, 47, 16],⟨areaIndex (0,1,8),true,(51289/500000)⟩⟩, .regular ⟨.polynomial 16,[55, 6, 46, 48, 52, 7, 18],⟨areaIndex (1,2,7),true,(57373/500000)⟩⟩,
   .regular ⟨.polynomial 17,[13, 2, 41, 49, 51, 37, 18],⟨areaIndex (1,3,8),true,(172941/1000000)⟩⟩, .regular ⟨.polynomial 18,[57, 8, 55, 44, 15, 13, 22],⟨areaIndex (1,7,9),true,(142651/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[3, 60, 53],⟨areaIndex (0,1,4),true,(144289/500000)⟩⟩, .regular ⟨.polynomial 20,[3, 56, 50],⟨areaIndex (1,2,3),true,(150373/500000)⟩⟩,
   .regular ⟨.polynomial 21,[57, 2, 16],⟨areaIndex (1,3,9),true,(82657/250000)⟩⟩, .regular ⟨.polynomial 22,[56, 15, 39],⟨areaIndex (1,4,5),true,(161631/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(161631/500000)⟩, ⟨areaIndex (1,3,9),true,(82657/250000)⟩, ⟨areaIndex (1,2,3),true,(150373/500000)⟩,
   ⟨areaIndex (0,1,4),true,(144289/500000)⟩, ⟨areaIndex (1,7,9),true,(142651/1000000)⟩, ⟨areaIndex (1,3,8),true,(172941/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(57373/500000)⟩, ⟨areaIndex (0,1,8),true,(51289/500000)⟩, ⟨areaIndex (5,8,9),true,(26513/200000)⟩,
   ⟨areaIndex (2,5,7),true,(236661/1000000)⟩, ⟨areaIndex (4,8,9),true,(7327/62500)⟩, ⟨areaIndex (2,4,8),true,(1668/15625)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[53, 12, 15],⟨areaIndex (2,3,4),true,(346441/1000000)⟩⟩, .regular ⟨.polynomial 24,[16, 19, 39],⟨areaIndex (3,4,9),true,(306603/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[0],⟨areaIndex (4,5,9),false,(286767/500000)⟩⟩, .regular ⟨.polynomial 26,[51],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[47],⟨areaIndex (3,4,5),false,(186137/1000000)⟩⟩, .regular ⟨.polynomial 27,[7],⟨areaIndex (1,2,5),true,(150373/500000)⟩⟩,
   .regular ⟨.polynomial 28,[54],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[39, 51, 23, 12, 68, 59, 21],⟨areaIndex (2,8,9),true,(1239/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[39, 26, 12, 67, 65, 55, 18],⟨areaIndex (4,7,8),true,(96201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[39, 49, 25, 66, 11, 8, 63],⟨areaIndex (2,3,8),true,(361499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[40, 50, 26, 67, 69, 25, 55],⟨areaIndex (3,7,8),true,(119951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[41, 51, 27, 68, 12, 9, 54],⟨areaIndex (3,8,9),true,(71229/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(71229/200000)⟩, ⟨areaIndex (3,7,8),true,(119951/1000000)⟩, ⟨areaIndex (2,3,8),true,(361499/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(96201/1000000)⟩, ⟨areaIndex (2,8,9),true,(1239/12500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(150373/500000)⟩, ⟨areaIndex (3,4,5),false,(186137/1000000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(286767/500000)⟩, ⟨areaIndex (3,4,9),true,(306603/1000000)⟩, ⟨areaIndex (2,3,4),true,(346441/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[42, 52, 28, 69, 16, 50, 25],⟨areaIndex (7,8,9),true,(111913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[41, 28, 25, 66, 7, 73, 13],⟨areaIndex (1,5,7),true,(5017/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[7, 59, 23, 67, 66, 57],⟨areaIndex (3,7,9),true,(99767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[41, 53, 0, 30, 69, 66, 29],⟨areaIndex (2,5,7),true,(57549/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[42, 54, 1, 31, 6, 27, 8],⟨areaIndex (2,7,8),true,(9257/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,3,4, true⟩,[43, 55, 2, 32, 43],⟨areaIndex (3,4,7),false,(80209/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,3,5, true⟩,[44, 56, 3, 33, 66, 14],⟨areaIndex (3,5,7),false,(473641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,4,5, true⟩,[45, 57, 4, 34, 14, 16],⟨areaIndex (4,5,7),false,(195989/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 57, 9, 64, 80, 6],⟨areaIndex (1,5,8),true,(111841/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[2, 58, 10, 65, 64, 34],⟨areaIndex (5,8,9),true,(8781/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[18, 35, 7, 67, 24, 16, 83],⟨areaIndex (1,2,7),true,(86113/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, false⟩,[19, 36, 8, 68, 71, 21],⟨areaIndex (3,4,7),true,(60231/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(60231/500000)⟩, ⟨areaIndex (1,2,7),true,(86113/500000)⟩, ⟨areaIndex (5,8,9),true,(8781/50000)⟩,
   ⟨areaIndex (1,5,8),true,(111841/500000)⟩, ⟨areaIndex (4,5,7),false,(195989/500000)⟩, ⟨areaIndex (3,5,7),false,(473641/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(80209/250000)⟩, ⟨areaIndex (2,7,8),true,(9257/62500)⟩, ⟨areaIndex (2,5,7),true,(57549/200000)⟩,
   ⟨areaIndex (3,7,9),true,(99767/1000000)⟩, ⟨areaIndex (1,5,7),true,(5017/12500)⟩, ⟨areaIndex (7,8,9),true,(111913/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[20, 2, 12, 68, 17, 76],⟨areaIndex (2,3,8),false,(73311/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[21, 3, 13, 69, 21],⟨areaIndex (3,8,9),false,(518517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,5, true⟩,[0, 13, 11, 15, 92, 89, 43],⟨areaIndex (0,5,7),true,(72323/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[7, 64, 18, 67, 22, 9],⟨areaIndex (3,4,8),false,(211657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[25, 6, 38, 68, 31, 100, 99],⟨areaIndex (0,1,8),true,(152887/1000000)⟩⟩, .regular ⟨.polynomial 29,[12, 66],⟨areaIndex (2,3,5),true,(373981/500000)⟩⟩,
   .regular ⟨.polynomial 30,[67, 17],⟨areaIndex (3,5,9),true,(711763/1000000)⟩⟩, .regular ⟨.polynomial 31,[2, 95, 88],⟨areaIndex (0,1,4),true,(338887/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 91, 85],⟨areaIndex (1,2,3),true,(179113/500000)⟩⟩, .regular ⟨.polynomial 33,[90, 12, 73],⟨areaIndex (1,4,5),true,(204841/500000)⟩⟩,
   .regular ⟨.polynomial 0,[10, 19, 72],⟨areaIndex (3,4,9),true,(313229/1000000)⟩⟩, .regular ⟨.polynomial 34,[79, 24, 72],⟨areaIndex (3,5,7),true,(305951/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(305951/1000000)⟩, ⟨areaIndex (3,4,9),true,(313229/1000000)⟩, ⟨areaIndex (1,4,5),true,(204841/500000)⟩,
   ⟨areaIndex (1,2,3),true,(179113/500000)⟩, ⟨areaIndex (0,1,4),true,(338887/1000000)⟩, ⟨areaIndex (3,5,9),true,(711763/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(373981/500000)⟩, ⟨areaIndex (0,1,8),true,(152887/1000000)⟩, ⟨areaIndex (3,4,8),false,(211657/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(72323/500000)⟩, ⟨areaIndex (3,8,9),false,(518517/1000000)⟩, ⟨areaIndex (2,3,8),false,(73311/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 1,[32, 0, 21],⟨areaIndex (5,7,9),false,(381419/1000000)⟩⟩, .regular ⟨.polynomial 35,[77, 28, 74],⟨areaIndex (4,5,7),true,(282201/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[78, 48, 16],⟨areaIndex (4,5,9),true,(96463/250000)⟩⟩, .regular ⟨.polynomial 37,[33, 91, 100, 9, 73],⟨areaIndex (2,5,9),true,(35133/250000)⟩⟩,
   .regular ⟨.polynomial 38,[7, 9, 100, 92, 33],⟨areaIndex (1,3,9),true,(35677/100000)⟩⟩, .regular ⟨.polynomial 4,[94, 10, 93, 5, 34],⟨areaIndex (3,7,9),true,(3261/31250)⟩⟩,
   .regular ⟨.polynomial 39,[114, 12, 108, 36, 74],⟨areaIndex (0,2,5),true,(9687/62500)⟩⟩, .regular ⟨.polynomial 40,[0, 12, 109, 3, 36],⟨areaIndex (0,5,9),true,(164857/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[38, 13, 104, 4, 37],⟨areaIndex (1,5,9),true,(350329/1000000)⟩⟩, .regular ⟨.polynomial 42,[77, 42, 0, 93, 14],⟨areaIndex (1,4,5),false,(752099/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[16, 83, 30, 90, 27],⟨areaIndex (2,5,8),true,(101681/500000)⟩⟩, .regular ⟨.polynomial 44,[91, 60, 16, 84, 28],⟨areaIndex (5,8,9),true,(44777/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(44777/250000)⟩, ⟨areaIndex (2,5,8),true,(101681/500000)⟩, ⟨areaIndex (1,4,5),false,(752099/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(350329/1000000)⟩, ⟨areaIndex (0,5,9),true,(164857/1000000)⟩, ⟨areaIndex (0,2,5),true,(9687/62500)⟩,
   ⟨areaIndex (3,7,9),true,(3261/31250)⟩, ⟨areaIndex (1,3,9),true,(35677/100000)⟩, ⟨areaIndex (2,5,9),true,(35133/250000)⟩,
   ⟨areaIndex (4,5,9),true,(96463/250000)⟩, ⟨areaIndex (4,5,7),true,(282201/1000000)⟩, ⟨areaIndex (5,7,9),false,(381419/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 7,[12, 86, 6, 10, 11],⟨areaIndex (3,4,7),true,(30361/200000)⟩⟩, .regular ⟨.polynomial 45,[114, 59, 113, 37, 21],⟨areaIndex (0,8,9),true,(207997/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[10, 88, 99, 11, 13],⟨areaIndex (2,4,9),true,(64173/500000)⟩⟩, .regular ⟨.polynomial 9,[13, 103, 89, 21, 12, 104, 79],⟨areaIndex (5,7,9),true,(108569/500000)⟩⟩,
   .regular ⟨.polynomial 47,[90, 22, 101, 100, 1, 16, 48],⟨areaIndex (2,4,7),true,(74623/500000)⟩⟩, .regular ⟨.polynomial 48,[127, 4, 122, 112, 21, 106, 86],⟨areaIndex (0,3,7),true,(681/6250)⟩⟩,
   .regular ⟨.polynomial 11,[21, 94, 24, 111, 48, 101, 86],⟨areaIndex (2,4,8),true,(132143/1000000)⟩⟩, .regular ⟨.polynomial 12,[24, 112, 10, 102, 14, 95, 87],⟨areaIndex (4,8,9),true,(8329/62500)⟩⟩,
   .regular ⟨.polynomial 49,[20, 0, 93, 21, 100, 94, 53],⟨areaIndex (3,7,8),true,(428/3125)⟩⟩, .regular ⟨.polynomial 50,[25, 94, 114, 30, 121, 43, 37],⟨areaIndex (0,1,8),true,(52487/250000)⟩⟩,
   .regular ⟨.polynomial 51,[127, 95, 3, 31, 122, 42, 38],⟨areaIndex (0,2,8),true,(216287/1000000)⟩⟩, .regular ⟨.polynomial 52,[129, 97, 126, 108, 128, 17, 87],⟨areaIndex (0,7,9),true,(90649/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(90649/500000)⟩, ⟨areaIndex (0,2,8),true,(216287/1000000)⟩, ⟨areaIndex (0,1,8),true,(52487/250000)⟩,
   ⟨areaIndex (3,7,8),true,(428/3125)⟩, ⟨areaIndex (4,8,9),true,(8329/62500)⟩, ⟨areaIndex (2,4,8),true,(132143/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(681/6250)⟩, ⟨areaIndex (2,4,7),true,(74623/500000)⟩, ⟨areaIndex (5,7,9),true,(108569/500000)⟩,
   ⟨areaIndex (2,4,9),true,(64173/500000)⟩, ⟨areaIndex (0,8,9),true,(207997/1000000)⟩, ⟨areaIndex (3,4,7),true,(30361/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 18,[27, 8, 120, 109, 54, 18, 53],⟨areaIndex (1,7,9),true,(12251/62500)⟩⟩, .regular ⟨.polynomial 19,[3, 125, 118],⟨areaIndex (0,1,4),true,(98987/250000)⟩⟩,
   .regular ⟨.polynomial 53,[3, 126, 7],⟨areaIndex (0,2,4),true,(44143/100000)⟩⟩, .regular ⟨.polynomial 54,[127, 13, 7],⟨areaIndex (0,4,9),true,(434261/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[123, 3, 22],⟨areaIndex (1,3,9),true,(49171/125000)⟩⟩, .regular ⟨.polynomial 23,[118, 12, 16],⟨areaIndex (2,3,4),true,(394051/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[11, 19, 106],⟨areaIndex (2,4,5),true,(85701/200000)⟩⟩, .regular ⟨.polynomial 24,[18, 25, 105],⟨areaIndex (3,4,9),true,(349157/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[112, 11, 105],⟨areaIndex (3,5,7),true,(4037/12500)⟩⟩, .regular ⟨.polynomial 57,[109, 13, 21],⟨areaIndex (4,5,9),true,(101343/250000)⟩⟩,
   .regular ⟨.polynomial 58,[8],⟨areaIndex (1,3,4),false,(151013/250000)⟩⟩, .regular ⟨.polynomial 25,[1],⟨areaIndex (3,4,9),false,(94953/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(94953/200000)⟩, ⟨areaIndex (1,3,4),false,(151013/250000)⟩, ⟨areaIndex (4,5,9),true,(101343/250000)⟩,
   ⟨areaIndex (3,5,7),true,(4037/12500)⟩, ⟨areaIndex (3,4,9),true,(349157/1000000)⟩, ⟨areaIndex (2,4,5),true,(85701/200000)⟩,
   ⟨areaIndex (2,3,4),true,(394051/1000000)⟩, ⟨areaIndex (1,3,9),true,(49171/125000)⟩, ⟨areaIndex (0,4,9),true,(434261/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(44143/100000)⟩, ⟨areaIndex (0,1,4),true,(98987/250000)⟩, ⟨areaIndex (1,7,9),true,(12251/62500)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 25,[4],⟨areaIndex (4,5,9),false,(26549/50000)⟩⟩, .regular ⟨.polynomial 26,[42],⟨areaIndex (3,4,5),false,(84187/500000)⟩⟩,
   .regular ⟨.polynomial 27,[41],⟨areaIndex (1,2,5),true,(179113/500000)⟩⟩, .regular ⟨.polynomial 59,[9],⟨areaIndex (2,4,5),false,(605949/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[9],⟨areaIndex (2,3,4),false,(114299/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[108, 35, 16, 136, 15, 144, 13],⟨areaIndex (0,4,7),true,(19803/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[109, 36, 17, 137, 135, 125, 22],⟨areaIndex (4,7,8),true,(98319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[33, 119, 58, 136, 46, 13, 49],⟨areaIndex (2,3,8),true,(417073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[34, 120, 59, 137, 57, 27, 64],⟨areaIndex (2,7,8),true,(169213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[35, 121, 60, 138, 142, 30, 41],⟨areaIndex (2,8,9),true,(109389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[36, 122, 61, 139, 141, 33, 13],⟨areaIndex (3,7,8),true,(34731/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[37, 123, 62, 140, 18, 15, 52],⟨areaIndex (3,8,9),true,(399461/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(399461/1000000)⟩, ⟨areaIndex (3,7,8),true,(34731/250000)⟩, ⟨areaIndex (2,8,9),true,(109389/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(169213/1000000)⟩, ⟨areaIndex (2,3,8),true,(417073/1000000)⟩, ⟨areaIndex (4,7,8),true,(98319/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(19803/62500)⟩, ⟨areaIndex (2,3,4),false,(114299/200000)⟩, ⟨areaIndex (2,4,5),false,(605949/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(179113/500000)⟩, ⟨areaIndex (3,4,5),false,(84187/500000)⟩, ⟨areaIndex (4,5,9),false,(26549/50000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[38, 124, 63, 141, 23, 122, 32],⟨areaIndex (7,8,9),true,(1892/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 36, 32, 138, 10, 145, 51],⟨areaIndex (1,5,7),true,(232867/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[79, 17, 70, 139, 138, 55],⟨areaIndex (3,7,9),true,(6631/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[62, 4, 6, 140, 44, 153, 150],⟨areaIndex (0,5,7),true,(40337/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[16, 126, 1, 39, 158, 25, 156],⟨areaIndex (0,2,7),true,(118819/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[17, 127, 2, 40, 59, 22, 49],⟨areaIndex (2,5,7),true,(10121/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[18, 128, 3, 41, 10, 35, 8],⟨areaIndex (2,7,8),true,(21843/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,3,4, true⟩,[19, 129, 4, 42, 19],⟨areaIndex (3,4,7),false,(275669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,3,5, true⟩,[20, 130, 5, 43, 140, 88],⟨areaIndex (3,5,7),false,(436263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,4,5, true⟩,[21, 131, 6, 44, 19, 20],⟨areaIndex (4,5,7),false,(341293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,9, false⟩,[22, 132, 7, 45, 63, 24],⟨areaIndex (5,7,9),true,(230013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[2, 132, 12, 139, 161, 7],⟨areaIndex (0,5,8),true,(9387/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(9387/100000)⟩, ⟨areaIndex (5,7,9),true,(230013/1000000)⟩, ⟨areaIndex (4,5,7),false,(341293/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(436263/1000000)⟩, ⟨areaIndex (3,4,7),false,(275669/1000000)⟩, ⟨areaIndex (2,7,8),true,(21843/125000)⟩,
   ⟨areaIndex (2,5,7),true,(10121/31250)⟩, ⟨areaIndex (0,2,7),true,(118819/500000)⟩, ⟨areaIndex (0,5,7),true,(40337/250000)⟩,
   ⟨areaIndex (3,7,9),true,(6631/62500)⟩, ⟨areaIndex (1,5,7),true,(232867/500000)⟩, ⟨areaIndex (7,8,9),true,(1892/15625)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 133, 13, 140, 156, 10],⟨areaIndex (1,5,8),true,(256569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 134, 14, 141, 67, 7],⟨areaIndex (2,5,8),true,(228487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,4,9, false⟩,[5, 135, 15, 142, 30, 25, 136],⟨areaIndex (4,8,9),false,(105171/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[6, 136, 16, 143, 68, 4],⟨areaIndex (5,8,9),true,(100381/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[96, 5, 13, 31, 67, 25, 161],⟨areaIndex (1,2,7),true,(51563/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, false⟩,[97, 6, 14, 32, 149, 33],⟨areaIndex (3,4,7),true,(155793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[98, 2, 18, 146, 69, 27, 163],⟨areaIndex (1,2,8),true,(59049/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,5, false⟩,[99, 3, 19, 147, 135, 132],⟨areaIndex (1,5,8),false,(29959/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,5,9, true⟩,[100, 4, 20, 148, 100],⟨areaIndex (5,8,9),false,(73669/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,7, false⟩,[11, 142, 26, 145, 27, 17],⟨areaIndex (0,7,8),true,(132819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[12, 143, 27, 146, 42, 62, 46],⟨areaIndex (0,8,9),true,(242747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[13, 144, 28, 147, 56, 67, 156],⟨areaIndex (2,8,9),true,(29081/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(29081/250000)⟩, ⟨areaIndex (0,8,9),true,(242747/1000000)⟩, ⟨areaIndex (0,7,8),true,(132819/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(73669/250000)⟩, ⟨areaIndex (1,5,8),false,(29959/62500)⟩, ⟨areaIndex (1,2,8),true,(59049/200000)⟩,
   ⟨areaIndex (3,4,7),true,(155793/1000000)⟩, ⟨areaIndex (1,2,7),true,(51563/250000)⟩, ⟨areaIndex (5,8,9),true,(100381/500000)⟩,
   ⟨areaIndex (4,8,9),false,(105171/500000)⟩, ⟨areaIndex (2,5,8),true,(228487/1000000)⟩, ⟨areaIndex (1,5,8),true,(256569/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[14, 145, 29, 148, 34, 16],⟨areaIndex (3,4,8),false,(84821/500000)⟩⟩, .regular ⟨.polynomial 29,[18, 146],⟨areaIndex (2,3,5),true,(387297/500000)⟩⟩,
   .regular ⟨.polynomial 30,[147, 25],⟨areaIndex (3,5,9),true,(360469/500000)⟩⟩, .regular ⟨.polynomial 60,[22, 57, 164],⟨areaIndex (0,2,3),true,(219799/500000)⟩⟩,
   .regular ⟨.polynomial 61,[177, 16, 156],⟨areaIndex (0,3,5),true,(27987/100000)⟩⟩, .regular ⟨.polynomial 62,[59, 53, 26],⟨areaIndex (0,3,9),true,(198177/500000)⟩⟩,
   .regular ⟨.polynomial 63,[178, 8, 35],⟨areaIndex (0,4,7),true,(162069/500000)⟩⟩, .regular ⟨.polynomial 64,[179, 8, 59],⟨areaIndex (0,4,9),true,(469011/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[15, 175, 169],⟨areaIndex (1,2,3),true,(98063/250000)⟩⟩, .regular ⟨.polynomial 65,[176, 56, 30],⟨areaIndex (1,3,9),true,(49389/125000)⟩⟩,
   .regular ⟨.polynomial 33,[175, 21, 158],⟨areaIndex (1,4,5),true,(442569/1000000)⟩⟩, .regular ⟨.polynomial 66,[172, 66, 17],⟨areaIndex (2,3,4),true,(398039/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(398039/1000000)⟩, ⟨areaIndex (1,4,5),true,(442569/1000000)⟩, ⟨areaIndex (1,3,9),true,(49389/125000)⟩,
   ⟨areaIndex (1,2,3),true,(98063/250000)⟩, ⟨areaIndex (0,4,9),true,(469011/1000000)⟩, ⟨areaIndex (0,4,7),true,(162069/500000)⟩,
   ⟨areaIndex (0,3,9),true,(198177/500000)⟩, ⟨areaIndex (0,3,5),true,(27987/100000)⟩, ⟨areaIndex (0,2,3),true,(219799/500000)⟩,
   ⟨areaIndex (3,5,9),true,(360469/500000)⟩, ⟨areaIndex (2,3,5),true,(387297/500000)⟩, ⟨areaIndex (3,4,8),false,(84821/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 67,[65, 22, 160],⟨areaIndex (2,4,5),true,(45363/100000)⟩⟩, .regular ⟨.polynomial 0,[19, 34, 159],⟨areaIndex (3,4,9),true,(354889/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[166, 39, 159],⟨areaIndex (3,5,7),true,(81231/250000)⟩⟩, .regular ⟨.polynomial 1,[119, 0, 36],⟨areaIndex (5,7,9),false,(356117/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[164, 45, 161],⟨areaIndex (4,5,7),true,(284319/1000000)⟩⟩, .regular ⟨.polynomial 36,[165, 69, 25],⟨areaIndex (4,5,9),true,(213513/500000)⟩⟩,
   .regular ⟨.polynomial 68,[9, 5, 51, 6, 119],⟨areaIndex (1,2,4),true,(35339/100000)⟩⟩, .regular ⟨.polynomial 37,[52, 179, 188, 17, 161],⟨areaIndex (2,5,9),true,(37951/250000)⟩⟩,
   .regular ⟨.polynomial 4,[181, 17, 180, 5, 121],⟨areaIndex (3,7,9),true,(53619/500000)⟩⟩, .regular ⟨.polynomial 39,[201, 19, 16, 54, 161],⟨areaIndex (0,2,5),true,(43501/250000)⟩⟩,
   .regular ⟨.polynomial 69,[0, 7, 17, 40, 123],⟨areaIndex (0,5,7),true,(162271/1000000)⟩⟩, .regular ⟨.polynomial 40,[1, 20, 18, 3, 124],⟨areaIndex (0,5,9),true,(3703/20000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(3703/20000)⟩, ⟨areaIndex (0,5,7),true,(162271/1000000)⟩, ⟨areaIndex (0,2,5),true,(43501/250000)⟩,
   ⟨areaIndex (3,7,9),true,(53619/500000)⟩, ⟨areaIndex (2,5,9),true,(37951/250000)⟩, ⟨areaIndex (1,2,4),true,(35339/100000)⟩,
   ⟨areaIndex (4,5,9),true,(213513/500000)⟩, ⟨areaIndex (4,5,7),true,(284319/1000000)⟩, ⟨areaIndex (5,7,9),false,(356117/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(81231/250000)⟩, ⟨areaIndex (3,4,9),true,(354889/1000000)⟩, ⟨areaIndex (2,4,5),true,(45363/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 41,[57, 21, 192, 4, 125],⟨areaIndex (1,5,9),true,(40823/100000)⟩⟩, .regular ⟨.polynomial 42,[165, 60, 0, 181, 22],⟨areaIndex (1,4,5),false,(169153/250000)⟩⟩,
   .regular ⟨.polynomial 43,[24, 171, 44, 178, 41],⟨areaIndex (2,5,8),true,(58541/250000)⟩⟩, .regular ⟨.polynomial 44,[179, 40, 24, 172, 42],⟨areaIndex (5,8,9),true,(101359/500000)⟩⟩,
   .regular ⟨.polynomial 70,[201, 176, 200, 180, 27],⟨areaIndex (0,5,8),true,(101967/1000000)⟩⟩, .regular ⟨.polynomial 45,[202, 81, 201, 53, 28],⟨areaIndex (0,8,9),true,(146023/500000)⟩⟩,
   .regular ⟨.polynomial 46,[10, 176, 187, 12, 14],⟨areaIndex (2,4,9),true,(151161/1000000)⟩⟩, .regular ⟨.polynomial 71,[19, 42, 187, 36, 29, 196, 63],⟨areaIndex (1,3,8),true,(332733/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[29, 37, 12, 0, 192, 43, 133],⟨areaIndex (1,8,9),true,(12667/40000)⟩⟩, .regular ⟨.polynomial 73,[189, 0, 30, 198, 19, 44, 68],⟨areaIndex (1,3,8),true,(353217/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[27, 194, 180, 30, 26, 195, 65],⟨areaIndex (0,7,9),true,(100303/500000)⟩⟩, .regular ⟨.polynomial 9,[18, 195, 181, 33, 17, 196, 66],⟨areaIndex (5,7,9),true,(15113/62500)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(15113/62500)⟩, ⟨areaIndex (0,7,9),true,(100303/500000)⟩, ⟨areaIndex (1,3,8),true,(353217/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(12667/40000)⟩, ⟨areaIndex (1,3,8),true,(332733/1000000)⟩, ⟨areaIndex (2,4,9),true,(151161/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(146023/500000)⟩, ⟨areaIndex (0,5,8),true,(101967/1000000)⟩, ⟨areaIndex (5,8,9),true,(101359/500000)⟩,
   ⟨areaIndex (2,5,8),true,(58541/250000)⟩, ⟨areaIndex (1,4,5),false,(169153/250000)⟩, ⟨areaIndex (1,5,9),true,(40823/100000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 75,[2, 16, 60, 69, 26, 9, 137],⟨areaIndex (1,8,9),true,(63779/200000)⟩⟩, .regular ⟨.polynomial 76,[18, 34, 6, 205, 206, 193, 138],⟨areaIndex (1,4,9),true,(413399/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[203, 35, 1, 194, 0, 190, 178],⟨areaIndex (4,8,9),true,(34123/250000)⟩⟩, .regular ⟨.polynomial 47,[185, 37, 196, 195, 8, 24, 143],⟨areaIndex (2,4,7),true,(20613/125000)⟩⟩,
   .regular ⟨.polynomial 78,[49, 141, 40, 196, 9, 192, 37],⟨areaIndex (2,4,8),false,(230123/1000000)⟩⟩, .regular ⟨.polynomial 79,[223, 2, 210, 213, 217, 206, 0],⟨areaIndex (0,1,9),true,(130329/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[32, 214, 36, 207, 0, 197, 51],⟨areaIndex (0,1,3),true,(407559/1000000)⟩⟩, .regular ⟨.polynomial 81,[90, 215, 8, 208, 1, 72, 52],⟨areaIndex (0,1,7),true,(5907/25000)⟩⟩,
   .regular ⟨.polynomial 11,[35, 192, 42, 209, 77, 199, 184],⟨areaIndex (2,4,8),true,(143239/1000000)⟩⟩, .regular ⟨.polynomial 12,[42, 210, 20, 200, 35, 193, 185],⟨areaIndex (4,8,9),true,(28633/200000)⟩⟩,
   .regular ⟨.polynomial 82,[37, 28, 214, 15, 79, 32, 147],⟨areaIndex (1,4,9),true,(44781/100000)⟩⟩, .regular ⟨.polynomial 13,[45, 193, 32, 16, 208, 29, 83],⟨areaIndex (2,5,7),true,(338833/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(338833/1000000)⟩, ⟨areaIndex (1,4,9),true,(44781/100000)⟩, ⟨areaIndex (4,8,9),true,(28633/200000)⟩,
   ⟨areaIndex (2,4,8),true,(143239/1000000)⟩, ⟨areaIndex (0,1,7),true,(5907/25000)⟩, ⟨areaIndex (0,1,3),true,(407559/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(130329/1000000)⟩, ⟨areaIndex (2,4,8),false,(230123/1000000)⟩, ⟨areaIndex (2,4,7),true,(20613/125000)⟩,
   ⟨areaIndex (4,8,9),true,(34123/250000)⟩, ⟨areaIndex (1,4,9),true,(413399/1000000)⟩, ⟨areaIndex (1,8,9),true,(63779/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 49,[33, 2, 193, 34, 200, 194, 83],⟨areaIndex (3,7,8),true,(83027/500000)⟩⟩, .regular ⟨.polynomial 50,[95, 194, 214, 26, 221, 71, 63],⟨areaIndex (0,1,8),true,(13951/50000)⟩⟩,
   .regular ⟨.polynomial 83,[7, 195, 217, 21, 6, 202, 54],⟨areaIndex (0,3,7),true,(144697/1000000)⟩⟩, .regular ⟨.polynomial 14,[197, 203, 30, 199, 37, 196, 54],⟨areaIndex (3,4,7),true,(87599/500000)⟩⟩,
   .regular ⟨.polynomial 84,[9, 198, 227, 99, 98, 31, 89],⟨areaIndex (0,7,9),true,(27947/125000)⟩⟩, .regular ⟨.polynomial 18,[44, 17, 221, 210, 86, 32, 154],⟨areaIndex (1,7,9),true,(27823/125000)⟩⟩,
   .regular ⟨.polynomial 85,[210, 0, 43, 33, 222, 200, 38],⟨areaIndex (1,3,4),true,(96021/250000)⟩⟩, .regular ⟨.polynomial 19,[5, 227, 220],⟨areaIndex (0,1,4),true,(23251/50000)⟩⟩,
   .regular ⟨.polynomial 86,[5, 3, 35],⟨areaIndex (0,3,9),true,(475511/1000000)⟩⟩, .regular ⟨.polynomial 54,[229, 27, 11],⟨areaIndex (0,4,9),true,(528211/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[225, 4, 37],⟨areaIndex (1,3,9),true,(211411/500000)⟩⟩, .regular ⟨.polynomial 23,[220, 19, 7],⟨areaIndex (2,3,4),true,(216551/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(216551/500000)⟩, ⟨areaIndex (1,3,9),true,(211411/500000)⟩, ⟨areaIndex (0,4,9),true,(528211/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(475511/1000000)⟩, ⟨areaIndex (0,1,4),true,(23251/50000)⟩, ⟨areaIndex (1,3,4),true,(96021/250000)⟩,
   ⟨areaIndex (1,7,9),true,(27823/125000)⟩, ⟨areaIndex (0,7,9),true,(27947/125000)⟩, ⟨areaIndex (3,4,7),true,(87599/500000)⟩,
   ⟨areaIndex (0,3,7),true,(144697/1000000)⟩, ⟨areaIndex (0,1,8),true,(13951/50000)⟩, ⟨areaIndex (3,7,8),true,(83027/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 55,[15, 33, 208],⟨areaIndex (2,4,5),true,(470403/1000000)⟩⟩, .regular ⟨.polynomial 24,[9, 40, 207],⟨areaIndex (3,4,9),true,(93859/250000)⟩⟩,
   .regular ⟨.polynomial 56,[214, 13, 207],⟨areaIndex (3,5,7),true,(176027/500000)⟩⟩, .regular ⟨.polynomial 57,[211, 17, 35],⟨areaIndex (4,5,9),true,(438883/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[9],⟨areaIndex (0,1,4),false,(153979/250000)⟩⟩, .regular ⟨.polynomial 58,[9],⟨areaIndex (1,3,4),false,(26749/50000)⟩⟩,
   .regular ⟨.polynomial 25,[2],⟨areaIndex (3,4,9),false,(220627/500000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (4,5,9),false,(504701/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[65],⟨areaIndex (3,4,5),false,(159199/1000000)⟩⟩, .regular ⟨.polynomial 27,[60],⟨areaIndex (1,2,5),true,(98063/250000)⟩⟩,
   .regular ⟨.polynomial 59,[10],⟨areaIndex (2,4,5),false,(283449/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[6, 236, 243, 21, 246, 16],⟨areaIndex (3,4,8),true,(50061/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(50061/500000)⟩, ⟨areaIndex (2,4,5),false,(283449/500000)⟩, ⟨areaIndex (1,2,5),true,(98063/250000)⟩,
   ⟨areaIndex (3,4,5),false,(159199/1000000)⟩, ⟨areaIndex (4,5,9),false,(504701/1000000)⟩, ⟨areaIndex (3,4,9),false,(220627/500000)⟩,
   ⟨areaIndex (1,3,4),false,(26749/50000)⟩, ⟨areaIndex (0,1,4),false,(153979/250000)⟩, ⟨areaIndex (4,5,9),true,(438883/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(176027/500000)⟩, ⟨areaIndex (3,4,9),true,(93859/250000)⟩, ⟨areaIndex (2,4,5),true,(470403/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[7, 237, 244, 22, 14, 25],⟨areaIndex (4,8,9),true,(147373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[8, 238, 245, 23, 20, 19, 219],⟨areaIndex (7,8,9),true,(66141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[213, 53, 20, 241, 239, 2, 1],⟨areaIndex (4,7,8),true,(20487/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[49, 223, 86, 240, 66, 15, 73],⟨areaIndex (2,3,8),true,(230147/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[50, 224, 87, 241, 17, 14, 73],⟨areaIndex (3,8,9),true,(214719/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[178, 14, 29, 238, 178],⟨areaIndex (2,5,7),false,(230973/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[179, 15, 30, 239, 18, 234],⟨areaIndex (3,4,7),true,(35529/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[180, 16, 31, 240, 239, 76],⟨areaIndex (3,7,9),true,(5501/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,9, false⟩,[13, 226, 0, 1, 23, 22],⟨areaIndex (0,7,9),true,(231921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[14, 227, 1, 2, 79, 20, 61],⟨areaIndex (2,5,7),true,(181251/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,3,5, true⟩,[15, 228, 2, 3, 238, 186],⟨areaIndex (3,5,7),false,(401789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,3,9, false⟩,[16, 229, 3, 4, 16],⟨areaIndex (3,7,9),false,(170609/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(170609/1000000)⟩, ⟨areaIndex (3,5,7),false,(401789/1000000)⟩, ⟨areaIndex (2,5,7),true,(181251/500000)⟩,
   ⟨areaIndex (0,7,9),true,(231921/1000000)⟩, ⟨areaIndex (3,7,9),true,(5501/50000)⟩, ⟨areaIndex (3,4,7),true,(35529/200000)⟩,
   ⟨areaIndex (2,5,7),false,(230973/500000)⟩, ⟨areaIndex (3,8,9),true,(214719/500000)⟩, ⟨areaIndex (2,3,8),true,(230147/500000)⟩,
   ⟨areaIndex (4,7,8),true,(20487/200000)⟩, ⟨areaIndex (7,8,9),true,(66141/500000)⟩, ⟨areaIndex (4,8,9),true,(147373/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,4,5, true⟩,[17, 230, 4, 5, 15, 16],⟨areaIndex (4,5,7),false,(306043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,9, false⟩,[18, 231, 5, 6, 82, 21],⟨areaIndex (5,7,9),true,(2091/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[3, 231, 37, 238, 26, 15, 46],⟨areaIndex (2,4,8),false,(166047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 232, 38, 239, 85, 5],⟨areaIndex (2,5,8),true,(263197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,9, false⟩,[5, 233, 39, 240, 192, 4],⟨areaIndex (3,8,9),false,(231119/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,4,9, false⟩,[6, 234, 40, 241, 27, 21, 235],⟨areaIndex (4,8,9),false,(81317/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[7, 235, 41, 242, 87, 4],⟨areaIndex (5,8,9),true,(22737/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, false⟩,[195, 5, 11, 28, 247, 29],⟨areaIndex (3,4,7),true,(36183/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[196, 1, 15, 244, 83, 22, 261],⟨areaIndex (1,2,8),true,(342703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[4, 19, 13, 44, 84, 0, 262],⟨areaIndex (1,2,7),true,(29759/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[9, 239, 19, 242, 36, 70, 13],⟨areaIndex (0,8,9),true,(303611/1000000)⟩⟩, .regular ⟨.polynomial 87,[268, 267, 23],⟨areaIndex (0,3,4),true,(143061/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(143061/500000)⟩, ⟨areaIndex (0,8,9),true,(303611/1000000)⟩, ⟨areaIndex (1,2,7),true,(29759/125000)⟩,
   ⟨areaIndex (1,2,8),true,(342703/1000000)⟩, ⟨areaIndex (3,4,7),true,(36183/200000)⟩, ⟨areaIndex (5,8,9),true,(22737/100000)⟩,
   ⟨areaIndex (4,8,9),false,(81317/500000)⟩, ⟨areaIndex (3,8,9),false,(231119/500000)⟩, ⟨areaIndex (2,5,8),true,(263197/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(166047/1000000)⟩, ⟨areaIndex (5,7,9),true,(2091/8000)⟩, ⟨areaIndex (4,5,7),false,(306043/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 64,[268, 1, 23],⟨areaIndex (0,4,9),true,(33999/62500)⟩⟩, .regular ⟨.polynomial 32,[3, 264, 258],⟨areaIndex (1,2,3),true,(53009/125000)⟩⟩,
   .regular ⟨.polynomial 66,[259, 58, 6],⟨areaIndex (2,3,4),true,(438819/1000000)⟩⟩, .regular ⟨.polynomial 88,[23, 11, 251],⟨areaIndex (2,3,5),true,(816491/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[55, 12, 248],⟨areaIndex (2,4,5),true,(124859/250000)⟩⟩, .regular ⟨.polynomial 0,[9, 21, 247],⟨areaIndex (3,4,9),true,(76787/200000)⟩⟩,
   .regular ⟨.polynomial 68,[4, 1, 32, 3, 203],⟨areaIndex (1,2,4),true,(42329/100000)⟩⟩, .regular ⟨.polynomial 37,[33, 263, 272, 3, 245],⟨areaIndex (2,5,9),true,(80989/500000)⟩⟩,
   .regular ⟨.polynomial 89,[3, 261, 64, 0, 26],⟨areaIndex (2,4,9),true,(158369/1000000)⟩⟩, .regular ⟨.polynomial 90,[49, 6, 9, 2, 39],⟨areaIndex (0,2,4),true,(607821/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[0, 271, 278, 3, 19],⟨areaIndex (0,1,4),true,(577507/1000000)⟩⟩, .regular ⟨.polynomial 91,[42, 20, 279, 4, 272],⟨areaIndex (0,2,4),false,(676399/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,4),false,(676399/1000000)⟩, ⟨areaIndex (0,1,4),true,(577507/1000000)⟩, ⟨areaIndex (0,2,4),true,(607821/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(158369/1000000)⟩, ⟨areaIndex (2,5,9),true,(80989/500000)⟩, ⟨areaIndex (1,2,4),true,(42329/100000)⟩,
   ⟨areaIndex (3,4,9),true,(76787/200000)⟩, ⟨areaIndex (2,4,5),true,(124859/250000)⟩, ⟨areaIndex (2,3,5),true,(816491/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(438819/1000000)⟩, ⟨areaIndex (1,2,3),true,(53009/125000)⟩, ⟨areaIndex (0,4,9),true,(33999/62500)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 92,[1, 3, 11, 5, 0],⟨areaIndex (1,4,9),true,(475639/1000000)⟩⟩, .regular ⟨.polynomial 93,[2, 7, 13, 0, 43],⟨areaIndex (0,4,9),true,(668839/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[282, 1, 0, 275, 20],⟨areaIndex (0,1,4),true,(654453/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(654453/1000000)⟩, ⟨areaIndex (0,4,9),true,(668839/1000000)⟩, ⟨areaIndex (1,4,9),true,(475639/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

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
  have hb19 := replay_sound hs hx hr hb18 steps18_checked
  have hb20 := replay_sound hs hx hr hb19 steps19_checked
  have hb21 := replay_sound hs hx hr hb20 steps20_checked
  exact false_of_endpoints (l := 0) (u := 46)
    (index := areaIndex (0,1,4)) (low := (654453/1000000))
    (high := (153979/250000)) hb21
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmmmpppmStage0
