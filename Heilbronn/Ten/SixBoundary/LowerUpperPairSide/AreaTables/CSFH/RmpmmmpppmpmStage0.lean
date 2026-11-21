module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmpppmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpppmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((26099/200000),(699379/1000000)), ((106957/1000000),(201211/500000)), ((123107/250000),(204899/250000)), ((60691/100000),(907/1000)), ((21391/200000),(362107/500000)), ((60691/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((108891/250000),(204899/250000)), ((26099/200000),(584281/1000000)), ((49987/250000),(69541/100000)), ((318753/1000000),(177681/200000)), ((101757/125000),(1)), ((78301/200000),(28951/40000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) false,
   Bracket.fact (1,7,9) true, Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(54908931667/100000000000)⟩, ⟨areaIndex (3,5,9),false,(33299237/62500000)⟩, ⟨areaIndex (2,5,9),false,(8639790757/10000000000)⟩,
   ⟨areaIndex (2,4,5),false,(38085385519/50000000000)⟩, ⟨areaIndex (2,3,8),false,(36114627581/50000000000)⟩, ⟨areaIndex (2,3,5),false,(238551049/250000000)⟩,
   ⟨areaIndex (1,3,5),false,(990052999/1000000000)⟩, ⟨areaIndex (1,2,9),false,(20631611689/40000000000)⟩, ⟨areaIndex (1,2,4),false,(712639/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(646363573/1000000000)⟩, ⟨areaIndex (0,2,4),false,(80714912591/100000000000)⟩, ⟨areaIndex (0,1,3),false,(391465129031/500000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(15766796599/50000000000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(8147500321/20000000000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(60691/100000)⟩,
   ⟨areaIndex (1,3,4),true,(19107041/62500000)⟩, ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,9),true,(13414708429/100000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(36290183831/200000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (54908931667/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (33299237/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (8639790757/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (38085385519/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (36114627581/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (238551049/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (990052999/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (20631611689/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (712639/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (646363573/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (80714912591/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (391465129031/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,9) false true
      [((-1),[2, 13]), ((-1),[5, 12]), ((1),[2, 5])] (15766796599/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (8147500321/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (60691/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (19107041/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (13414708429/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (36290183831/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,5,9) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨9,1,2,5,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 5 2 3 7 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 7 2 3 5 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 9 2 3 4 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 9 2 3 7 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 3 1 5 7 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 4 3 5 8 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 7 3 5 8 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 5 9 1 2 4 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 5 9 1 4 7 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 7 9 1 2 3 4

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 7 9 1 2 3 5

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 8 9 1 2 3 5

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,2,3,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,2,4,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,4,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (1,4,8,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,3,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,3,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (2,4,5,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,4,7,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,5,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (3,5,8,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def terms29 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((121699/200000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((121699/200000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[(2,3,8),(1,2,3)]), ((-1023/1000),[(2,3,8)]), ((1023/1000),[(1,3,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 8) (c := 0) (d := 1) (e := 2) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms33 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .fan (1,2,3) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,4,7) 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (2,3,4) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,3,8) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,4,5) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,4,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (2,5,9) 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (2,8,9) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 2 4 0 1 3 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 3 5 2 4 8 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 5 9 2 3 4 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 5 9 2 3 7 8

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (1,2,7,9)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (1,3,4,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (4,5,8,9)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (1,4,9) 8

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .fan (4,5,9) 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 7 9 1 2 3 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (2,7,8,9)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 2 3 1 4 7 9

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 5 9 1 2 7 8

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .fan (2,3,5) 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (1,2,3,8)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (2,3,5,7)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (4,5,7) 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (1,2,3,4)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (1,2,3,5)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (5,7,8,9)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .fan (1,2,9) 7

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 5 8 1 2 3 9

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (1,2,5,8)

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨1,2,3,5,9⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 1 2 3 5 8 9

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (3,5,7,9)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .six 5 8 2 3 7 9

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (2,3,5,9)

def clause79 : Clause := [(relation79.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   clause29_holds S hbox hs,
   clause30_holds S hbox hs,
   clause31_holds S hbox hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 39, 29],⟨areaIndex (1,2,8),false,(526639/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 21, 13],⟨areaIndex (3,8,9),false,(86697/250000)⟩⟩,
   .regular ⟨.polynomial 2,[53, 43, 51, 48, 13],⟨areaIndex (1,2,5),true,(6577/62500)⟩⟩, .regular ⟨.polynomial 3,[49, 22, 44, 34, 8],⟨areaIndex (1,3,9),true,(17591/125000)⟩⟩,
   .regular ⟨.polynomial 4,[45, 16, 41, 24, 5],⟨areaIndex (1,5,8),true,(177047/1000000)⟩⟩, .regular ⟨.polynomial 5,[39, 17, 32, 25, 6],⟨areaIndex (2,5,8),true,(176183/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[49, 18, 43, 30, 8],⟨areaIndex (1,8,9),true,(161583/1000000)⟩⟩, .regular ⟨.polynomial 7,[40, 2, 25, 4, 33, 48, 11],⟨areaIndex (1,5,7),true,(114489/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[42, 44, 27, 52, 39, 0, 10],⟨areaIndex (1,3,7),true,(58529/500000)⟩⟩, .regular ⟨.polynomial 9,[44, 45, 39, 5, 42, 47, 16],⟨areaIndex (3,4,7),true,(3937/31250)⟩⟩,
   .regular ⟨.polynomial 10,[43, 3, 36, 6, 42, 46, 17],⟨areaIndex (3,7,8),true,(104813/1000000)⟩⟩, .regular ⟨.polynomial 11,[3, 42, 47, 45, 48, 44, 20],⟨areaIndex (5,7,9),true,(8747/50000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(8747/50000)⟩, ⟨areaIndex (3,7,8),true,(104813/1000000)⟩, ⟨areaIndex (3,4,7),true,(3937/31250)⟩,
   ⟨areaIndex (1,3,7),true,(58529/500000)⟩, ⟨areaIndex (1,5,7),true,(114489/1000000)⟩, ⟨areaIndex (1,8,9),true,(161583/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(176183/1000000)⟩, ⟨areaIndex (1,5,8),true,(177047/1000000)⟩, ⟨areaIndex (1,3,9),true,(17591/125000)⟩,
   ⟨areaIndex (1,2,5),true,(6577/62500)⟩, ⟨areaIndex (3,8,9),false,(86697/250000)⟩, ⟨areaIndex (1,2,8),false,(526639/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[32, 40, 24, 47, 31, 41, 15],⟨areaIndex (3,8,9),true,(6387/62500)⟩⟩, .regular ⟨.polynomial 13,[33, 38, 25, 46, 32, 39, 11],⟨areaIndex (2,5,7),true,(124701/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[59, 26, 43, 51, 53, 41, 14],⟨areaIndex (1,2,8),true,(169661/1000000)⟩⟩, .regular ⟨.polynomial 15,[55, 27, 29, 52, 54, 3, 15],⟨areaIndex (1,7,8),true,(72941/500000)⟩⟩,
   .regular ⟨.polynomial 16,[51, 52, 58, 41, 61, 33, 25],⟨areaIndex (4,7,9),true,(7767/62500)⟩⟩, .regular ⟨.polynomial 17,[51, 53, 58, 42, 14, 34, 26],⟨areaIndex (5,7,9),true,(101159/500000)⟩⟩,
   .regular ⟨.polynomial 18,[64, 30, 59, 42, 15, 5, 23],⟨areaIndex (1,8,9),true,(53979/250000)⟩⟩, .regular ⟨.polynomial 19,[63, 10, 52],⟨areaIndex (1,2,3),true,(151529/500000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 59, 49],⟨areaIndex (1,2,4),true,(355661/1000000)⟩⟩, .regular ⟨.polynomial 21,[60, 5, 35],⟨areaIndex (1,4,7),true,(165941/500000)⟩⟩,
   .regular ⟨.polynomial 22,[61, 3, 35],⟨areaIndex (1,4,9),true,(100479/250000)⟩⟩, .regular ⟨.polynomial 23,[56, 53, 13],⟨areaIndex (2,3,4),true,(19499/62500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(19499/62500)⟩, ⟨areaIndex (1,4,9),true,(100479/250000)⟩, ⟨areaIndex (1,4,7),true,(165941/500000)⟩,
   ⟨areaIndex (1,2,4),true,(355661/1000000)⟩, ⟨areaIndex (1,2,3),true,(151529/500000)⟩, ⟨areaIndex (1,8,9),true,(53979/250000)⟩,
   ⟨areaIndex (5,7,9),true,(101159/500000)⟩, ⟨areaIndex (4,7,9),true,(7767/62500)⟩, ⟨areaIndex (1,7,8),true,(72941/500000)⟩,
   ⟨areaIndex (1,2,8),true,(169661/1000000)⟩, ⟨areaIndex (2,5,7),true,(124701/1000000)⟩, ⟨areaIndex (3,8,9),true,(6387/62500)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[57, 50, 13],⟨areaIndex (2,3,8),true,(290813/1000000)⟩⟩, .regular ⟨.polynomial 25,[54, 19, 41],⟨areaIndex (2,4,5),true,(362183/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[56, 51, 9],⟨areaIndex (2,4,9),true,(4848/15625)⟩⟩, .regular ⟨.polynomial 27,[13, 52, 9],⟨areaIndex (2,5,9),true,(420019/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[48, 15, 40],⟨areaIndex (3,5,9),true,(4503/15625)⟩⟩, .regular ⟨.polynomial 29,[44],⟨areaIndex (2,5,9),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 30,[51],⟨areaIndex (4,5,9),false,(103099/200000)⟩⟩, .regular ⟨.polynomial 31,[54],⟨areaIndex (3,5,9),false,(103099/200000)⟩⟩,
   .support 32 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [7, 41] ⟨areaIndex (1,3,8),true,(26767/250000)⟩, .regular ⟨.polynomial 33,[13],⟨areaIndex (1,2,5),true,(151529/500000)⟩⟩,
   .regular ⟨.polynomial 34,[57],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 34,[69],⟨areaIndex (3,4,5),false,(153/500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(151529/500000)⟩,
   ⟨areaIndex (1,3,8),true,(26767/250000)⟩, ⟨areaIndex (3,5,9),false,(103099/200000)⟩, ⟨areaIndex (4,5,9),false,(103099/200000)⟩,
   ⟨areaIndex (2,5,9),false,(721/1000)⟩, ⟨areaIndex (3,5,9),true,(4503/15625)⟩, ⟨areaIndex (2,5,9),true,(420019/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(4848/15625)⟩, ⟨areaIndex (2,4,5),true,(362183/1000000)⟩, ⟨areaIndex (2,3,8),true,(290813/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[12],⟨areaIndex (2,4,5),false,(43001/62500)⟩⟩, .regular ⟨.polynomial 35,[11],⟨areaIndex (2,3,4),false,(637817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[46, 67, 77, 23, 47, 0],⟨areaIndex (2,3,8),false,(279989/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[46, 64, 75, 83, 81, 15, 60],⟨areaIndex (3,4,7),true,(170837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[47, 65, 76, 84, 7, 15, 27],⟨areaIndex (3,7,8),true,(3427/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,9, true⟩,[48, 66, 77, 85, 18, 14],⟨areaIndex (4,7,9),true,(128411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[49, 67, 78, 86, 37, 36, 54],⟨areaIndex (5,7,8),true,(7697/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[49, 63, 38, 10, 79, 60, 25],⟨areaIndex (7,8,9),true,(52411/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 4, 74, 77, 78, 18],⟨areaIndex (2,5,7),true,(154001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 5, 75, 78, 8, 9],⟨areaIndex (4,5,7),false,(106399/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[7, 5, 72, 79, 12, 87, 41],⟨areaIndex (1,5,7),true,(69821/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,5,9, false⟩,[8, 6, 73, 80, 17, 18, 59],⟨areaIndex (5,7,9),false,(418209/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(418209/1000000)⟩, ⟨areaIndex (1,5,7),true,(69821/250000)⟩, ⟨areaIndex (4,5,7),false,(106399/200000)⟩,
   ⟨areaIndex (2,5,7),true,(154001/1000000)⟩, ⟨areaIndex (7,8,9),true,(52411/500000)⟩, ⟨areaIndex (5,7,8),true,(7697/62500)⟩,
   ⟨areaIndex (4,7,9),true,(128411/1000000)⟩, ⟨areaIndex (3,7,8),true,(3427/25000)⟩, ⟨areaIndex (3,4,7),true,(170837/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(279989/500000)⟩, ⟨areaIndex (2,3,4),false,(637817/1000000)⟩, ⟨areaIndex (2,4,5),false,(43001/62500)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[11, 64, 42, 77, 79, 69, 19],⟨areaIndex (3,8,9),true,(14923/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,1,2, false⟩,[19, 31, 74, 4, 15, 92],⟨areaIndex (1,2,7),true,(98683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[18, 62, 1, 70, 100, 99, 98],⟨areaIndex (0,1,8),true,(5819/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,5, true⟩,[19, 63, 2, 71, 92, 88],⟨areaIndex (1,5,8),true,(91493/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[20, 64, 3, 72, 86, 24],⟨areaIndex (2,5,8),true,(200979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[7, 10, 67, 69, 74, 24, 70],⟨areaIndex (3,8,9),true,(63561/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[23, 66, 67, 70, 33, 20, 97],⟨areaIndex (1,2,8),true,(29717/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,7, false⟩,[24, 67, 68, 71, 33, 8, 91],⟨areaIndex (1,7,8),true,(169703/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[82, 13],⟨areaIndex (2,3,5),true,(361501/500000)⟩⟩, .regular ⟨.polynomial 37,[7, 48, 90],⟨areaIndex (1,2,3),true,(308741/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[3, 97, 87],⟨areaIndex (1,2,4),true,(48317/100000)⟩⟩, .regular ⟨.polynomial 38,[98, 3, 73],⟨areaIndex (1,4,7),true,(355703/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(355703/1000000)⟩, ⟨areaIndex (1,2,4),true,(48317/100000)⟩, ⟨areaIndex (1,2,3),true,(308741/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(361501/500000)⟩, ⟨areaIndex (1,7,8),true,(169703/1000000)⟩, ⟨areaIndex (1,2,8),true,(29717/100000)⟩,
   ⟨areaIndex (3,8,9),true,(63561/500000)⟩, ⟨areaIndex (2,5,8),true,(200979/1000000)⟩, ⟨areaIndex (1,5,8),true,(91493/500000)⟩,
   ⟨areaIndex (0,1,8),true,(5819/50000)⟩, ⟨areaIndex (1,2,7),true,(98683/1000000)⟩, ⟨areaIndex (3,8,9),true,(14923/125000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[93, 90, 20],⟨areaIndex (2,3,4),true,(356837/1000000)⟩⟩, .regular ⟨.polynomial 40,[94, 87, 20],⟨areaIndex (2,3,8),true,(8077/25000)⟩⟩,
   .regular ⟨.polynomial 41,[91, 9, 78],⟨areaIndex (2,4,5),true,(386979/1000000)⟩⟩, .regular ⟨.polynomial 42,[93, 88, 21],⟨areaIndex (2,4,9),true,(314411/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[19, 89, 46],⟨areaIndex (2,5,9),true,(449319/1000000)⟩⟩, .regular ⟨.polynomial 44,[91, 90, 21],⟨areaIndex (2,8,9),true,(145411/500000)⟩⟩,
   .regular ⟨.polynomial 1,[86, 12, 78],⟨areaIndex (3,5,9),true,(156561/500000)⟩⟩, .regular ⟨.polynomial 45,[9, 97, 8, 100, 29],⟨areaIndex (1,2,7),true,(28867/250000)⟩⟩,
   .regular ⟨.polynomial 46,[11, 98, 101, 5, 30],⟨areaIndex (2,5,7),true,(80923/500000)⟩⟩, .regular ⟨.polynomial 5,[12, 81, 4, 89, 37],⟨areaIndex (2,5,8),true,(211497/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[13, 106, 3, 2, 101, 23, 40],⟨areaIndex (1,3,7),true,(44857/250000)⟩⟩, .regular ⟨.polynomial 11,[24, 102, 107, 14, 108, 104, 80],⟨areaIndex (5,7,9),true,(25353/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(25353/125000)⟩, ⟨areaIndex (1,3,7),true,(44857/250000)⟩, ⟨areaIndex (2,5,8),true,(211497/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(80923/500000)⟩, ⟨areaIndex (1,2,7),true,(28867/250000)⟩, ⟨areaIndex (3,5,9),true,(156561/500000)⟩,
   ⟨areaIndex (2,8,9),true,(145411/500000)⟩, ⟨areaIndex (2,5,9),true,(449319/1000000)⟩, ⟨areaIndex (2,4,9),true,(314411/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(386979/1000000)⟩, ⟨areaIndex (2,3,8),true,(8077/25000)⟩, ⟨areaIndex (2,3,4),true,(356837/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 47,[122, 101, 119, 13, 21, 11, 82],⟨areaIndex (1,3,8),true,(32007/250000)⟩⟩, .regular ⟨.polynomial 12,[93, 9, 85, 12, 6, 102, 36],⟨areaIndex (3,8,9),true,(66529/500000)⟩⟩,
   .regular ⟨.polynomial 48,[103, 7, 8, 97, 10, 94, 39],⟨areaIndex (4,8,9),true,(23541/250000)⟩⟩, .regular ⟨.polynomial 15,[15, 87, 89, 112, 114, 3, 44],⟨areaIndex (1,7,8),true,(174257/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[15, 4, 106, 9, 109, 91, 46],⟨areaIndex (3,4,7),true,(176757/1000000)⟩⟩, .regular ⟨.polynomial 50,[110, 89, 103, 10, 15, 5, 47],⟨areaIndex (3,7,8),true,(14327/100000)⟩⟩,
   .regular ⟨.polynomial 16,[17, 114, 120, 103, 19, 95, 87],⟨areaIndex (4,7,9),true,(10303/62500)⟩⟩, .regular ⟨.polynomial 17,[22, 115, 120, 104, 45, 96, 31],⟨areaIndex (1,2,3),true,(181567/500000)⟩⟩,
   .regular ⟨.polynomial 17,[23, 116, 121, 105, 46, 97, 89],⟨areaIndex (5,7,9),true,(117477/500000)⟩⟩, .regular ⟨.polynomial 18,[1, 93, 122, 15, 47, 7, 46],⟨areaIndex (1,8,9),true,(276293/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[14, 11, 115],⟨areaIndex (1,2,3),true,(48487/125000)⟩⟩, .regular ⟨.polynomial 51,[15, 119, 108],⟨areaIndex (1,2,9),true,(75367/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,9),true,(75367/250000)⟩, ⟨areaIndex (1,2,3),true,(48487/125000)⟩, ⟨areaIndex (1,8,9),true,(276293/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(117477/500000)⟩, ⟨areaIndex (1,2,3),true,(181567/500000)⟩, ⟨areaIndex (4,7,9),true,(10303/62500)⟩,
   ⟨areaIndex (3,7,8),true,(14327/100000)⟩, ⟨areaIndex (3,4,7),true,(176757/1000000)⟩, ⟨areaIndex (1,7,8),true,(174257/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(23541/250000)⟩, ⟨areaIndex (3,8,9),true,(66529/500000)⟩, ⟨areaIndex (1,3,8),true,(32007/250000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 52,[11, 123, 106],⟨areaIndex (1,3,4),true,(78507/250000)⟩⟩, .regular ⟨.polynomial 21,[124, 9, 99],⟨areaIndex (1,4,7),true,(360257/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[125, 4, 11],⟨areaIndex (1,4,9),true,(463457/1000000)⟩⟩, .regular ⟨.polynomial 23,[120, 117, 10],⟨areaIndex (2,3,4),true,(362757/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[121, 114, 10],⟨areaIndex (2,3,8),true,(32927/100000)⟩⟩, .regular ⟨.polynomial 25,[118, 19, 105],⟨areaIndex (2,4,5),true,(397497/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[120, 115, 11],⟨areaIndex (2,4,9),true,(5482/15625)⟩⟩, .regular ⟨.polynomial 27,[22, 116, 10],⟨areaIndex (2,5,9),true,(2449/5000)⟩⟩,
   .regular ⟨.polynomial 28,[112, 18, 104],⟨areaIndex (3,5,9),true,(159529/500000)⟩⟩, .regular ⟨.polynomial 53,[109, 18, 105],⟨areaIndex (4,5,9),true,(70041/250000)⟩⟩,
   .regular ⟨.polynomial 29,[0],⟨areaIndex (2,5,9),false,(179959/250000)⟩⟩, .regular ⟨.polynomial 29,[3],⟨areaIndex (4,5,9),false,(2551/5000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(2551/5000)⟩, ⟨areaIndex (2,5,9),false,(179959/250000)⟩, ⟨areaIndex (4,5,9),true,(70041/250000)⟩,
   ⟨areaIndex (3,5,9),true,(159529/500000)⟩, ⟨areaIndex (2,5,9),true,(2449/5000)⟩, ⟨areaIndex (2,4,9),true,(5482/15625)⟩,
   ⟨areaIndex (2,4,5),true,(397497/1000000)⟩, ⟨areaIndex (2,3,8),true,(32927/100000)⟩, ⟨areaIndex (2,3,4),true,(362757/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(463457/1000000)⟩, ⟨areaIndex (1,4,7),true,(360257/1000000)⟩, ⟨areaIndex (1,3,4),true,(78507/250000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 33,[13],⟨areaIndex (1,2,5),true,(48487/125000)⟩⟩, .regular ⟨.polynomial 34,[40],⟨areaIndex (3,4,5),false,(138499/500000)⟩⟩,
   .regular ⟨.polynomial 35,[10],⟨areaIndex (2,4,5),false,(637243/1000000)⟩⟩, .regular ⟨.polynomial 35,[9],⟨areaIndex (2,3,4),false,(602503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[108, 129, 139, 45, 109, 0],⟨areaIndex (2,3,8),false,(543723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[109, 130, 140, 46, 14, 10],⟨areaIndex (4,8,9),true,(106267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[109, 127, 138, 34, 17, 14, 123],⟨areaIndex (3,4,7),true,(181491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[110, 128, 139, 35, 144, 46, 10],⟨areaIndex (3,5,7),true,(27737/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[111, 129, 140, 36, 31, 15, 30],⟨areaIndex (3,7,8),true,(165439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[112, 130, 141, 37, 53, 35, 117],⟨areaIndex (5,7,8),true,(13059/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[112, 126, 54, 33, 142, 123, 25],⟨areaIndex (7,8,9),true,(27839/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[7, 4, 137, 140, 24, 48],⟨areaIndex (1,2,7),true,(67227/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(67227/500000)⟩, ⟨areaIndex (7,8,9),true,(27839/250000)⟩, ⟨areaIndex (5,7,8),true,(13059/100000)⟩,
   ⟨areaIndex (3,7,8),true,(165439/1000000)⟩, ⟨areaIndex (3,5,7),true,(27737/62500)⟩, ⟨areaIndex (3,4,7),true,(181491/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(106267/1000000)⟩, ⟨areaIndex (2,3,8),false,(543723/1000000)⟩, ⟨areaIndex (2,3,4),false,(602503/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(637243/1000000)⟩, ⟨areaIndex (3,4,5),false,(138499/500000)⟩, ⟨areaIndex (1,2,5),true,(48487/125000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 5, 138, 141, 51, 18],⟨areaIndex (2,5,7),true,(34591/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 6, 139, 142, 10, 11],⟨areaIndex (4,5,7),false,(19331/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[75, 6, 1, 143, 22, 133],⟨areaIndex (3,4,7),true,(187031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[10, 6, 137, 144, 14, 152, 59],⟨areaIndex (1,5,7),true,(317843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[80, 124, 38, 132, 55, 20],⟨areaIndex (2,5,8),true,(547/2500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[3, 7, 127, 129, 134, 20, 130],⟨areaIndex (3,8,9),true,(136501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[18, 126, 12, 130, 55, 17, 30],⟨areaIndex (1,2,8),true,(35259/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,7, false⟩,[19, 127, 13, 131, 29, 3, 151],⟨areaIndex (1,7,8),true,(188547/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[142, 10],⟨areaIndex (2,3,5),true,(18261/25000)⟩⟩, .regular ⟨.polynomial 37,[9, 46, 150],⟨areaIndex (1,2,3),true,(203441/500000)⟩⟩,
   .regular ⟨.polynomial 0,[3, 157, 147],⟨areaIndex (1,2,4),true,(53859/100000)⟩⟩, .regular ⟨.polynomial 38,[158, 3, 133],⟨areaIndex (1,4,7),true,(374547/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(374547/1000000)⟩, ⟨areaIndex (1,2,4),true,(53859/100000)⟩, ⟨areaIndex (1,2,3),true,(203441/500000)⟩,
   ⟨areaIndex (2,3,5),true,(18261/25000)⟩, ⟨areaIndex (1,7,8),true,(188547/1000000)⟩, ⟨areaIndex (1,2,8),true,(35259/100000)⟩,
   ⟨areaIndex (3,8,9),true,(136501/1000000)⟩, ⟨areaIndex (2,5,8),true,(547/2500)⟩, ⟨areaIndex (1,5,7),true,(317843/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(187031/1000000)⟩, ⟨areaIndex (4,5,7),false,(19331/40000)⟩, ⟨areaIndex (2,5,7),true,(34591/200000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 54,[159, 38, 18],⟨areaIndex (1,4,9),true,(11889/25000)⟩⟩, .regular ⟨.polynomial 39,[154, 151, 10],⟨areaIndex (2,3,4),true,(373031/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[155, 148, 17],⟨areaIndex (2,3,8),true,(351439/1000000)⟩⟩, .regular ⟨.polynomial 41,[152, 10, 139],⟨areaIndex (2,4,5),true,(253/625)⟩⟩,
   .regular ⟨.polynomial 43,[15, 149, 43],⟨areaIndex (2,5,9),true,(500909/1000000)⟩⟩, .regular ⟨.polynomial 44,[151, 150, 18],⟨areaIndex (2,8,9),true,(74339/250000)⟩⟩,
   .regular ⟨.polynomial 1,[146, 12, 138],⟨areaIndex (3,5,9),true,(322501/1000000)⟩⟩, .regular ⟨.polynomial 55,[143, 25, 139],⟨areaIndex (4,5,9),true,(292267/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[10, 158, 9, 161, 28],⟨areaIndex (1,2,7),true,(145939/1000000)⟩⟩, .regular ⟨.polynomial 46,[12, 159, 162, 5, 29],⟨areaIndex (2,5,7),true,(175231/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[169, 39, 9, 159, 138],⟨areaIndex (4,8,9),true,(53923/500000)⟩⟩, .regular ⟨.polynomial 57,[34, 4, 172, 6, 96],⟨areaIndex (1,5,9),true,(236551/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(236551/500000)⟩, ⟨areaIndex (4,8,9),true,(53923/500000)⟩, ⟨areaIndex (2,5,7),true,(175231/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(145939/1000000)⟩, ⟨areaIndex (4,5,9),true,(292267/1000000)⟩, ⟨areaIndex (3,5,9),true,(322501/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(74339/250000)⟩, ⟨areaIndex (2,5,9),true,(500909/1000000)⟩, ⟨areaIndex (2,4,5),true,(253/625)⟩,
   ⟨areaIndex (2,3,8),true,(351439/1000000)⟩, ⟨areaIndex (2,3,4),true,(373031/1000000)⟩, ⟨areaIndex (1,4,9),true,(11889/25000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 4,[173, 144, 0, 152, 100],⟨areaIndex (1,5,8),true,(48711/250000)⟩⟩, .regular ⟨.polynomial 5,[16, 145, 8, 153, 101],⟨areaIndex (2,5,8),true,(111073/500000)⟩⟩,
   .regular ⟨.polynomial 8,[17, 170, 7, 5, 165, 22, 39],⟨areaIndex (1,3,7),true,(200817/1000000)⟩⟩, .regular ⟨.polynomial 47,[185, 164, 182, 16, 84, 13, 145],⟨areaIndex (1,3,8),true,(136749/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[156, 45, 148, 14, 9, 165, 37],⟨areaIndex (3,8,9),true,(152709/1000000)⟩⟩, .regular ⟨.polynomial 15,[17, 149, 151, 5, 176, 56, 41],⟨areaIndex (1,7,8),true,(98669/500000)⟩⟩,
   .regular ⟨.polynomial 49,[16, 57, 168, 11, 171, 10, 43],⟨areaIndex (3,4,7),true,(100591/500000)⟩⟩, .regular ⟨.polynomial 50,[172, 151, 165, 12, 16, 58, 44],⟨areaIndex (3,7,8),true,(16839/100000)⟩⟩,
   .regular ⟨.polynomial 16,[18, 176, 55, 165, 21, 157, 149],⟨areaIndex (4,7,9),true,(44087/250000)⟩⟩, .regular ⟨.polynomial 17,[24, 177, 182, 166, 44, 158, 150],⟨areaIndex (5,7,9),true,(248231/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[19, 178, 6, 167, 27, 159, 151],⟨areaIndex (7,8,9),true,(30243/250000)⟩⟩, .regular ⟨.polynomial 18,[25, 155, 184, 17, 46, 6, 108],⟨areaIndex (1,8,9),true,(306001/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(306001/1000000)⟩, ⟨areaIndex (7,8,9),true,(30243/250000)⟩, ⟨areaIndex (5,7,9),true,(248231/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(44087/250000)⟩, ⟨areaIndex (3,7,8),true,(16839/100000)⟩, ⟨areaIndex (3,4,7),true,(100591/500000)⟩,
   ⟨areaIndex (1,7,8),true,(98669/500000)⟩, ⟨areaIndex (3,8,9),true,(152709/1000000)⟩, ⟨areaIndex (1,3,8),true,(136749/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(200817/1000000)⟩, ⟨areaIndex (2,5,8),true,(111073/500000)⟩, ⟨areaIndex (1,5,8),true,(48711/250000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 19,[15, 9, 177],⟨areaIndex (1,2,3),true,(109939/250000)⟩⟩, .regular ⟨.polynomial 51,[16, 181, 170],⟨areaIndex (1,2,9),true,(331939/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[185, 8, 160],⟨areaIndex (1,4,7),true,(191669/500000)⟩⟩, .regular ⟨.polynomial 22,[186, 3, 16],⟨areaIndex (1,4,9),true,(506847/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[181, 178, 9],⟨areaIndex (2,3,4),true,(193591/500000)⟩⟩, .regular ⟨.polynomial 24,[182, 175, 9],⟨areaIndex (2,3,8),true,(35439/100000)⟩⟩,
   .regular ⟨.polynomial 25,[179, 16, 166],⟨areaIndex (2,4,5),true,(204073/500000)⟩⟩, .regular ⟨.polynomial 26,[181, 176, 10],⟨areaIndex (2,4,9),true,(90587/250000)⟩⟩,
   .regular ⟨.polynomial 27,[22, 177, 10],⟨areaIndex (2,5,9),true,(258231/500000)⟩⟩, .regular ⟨.polynomial 59,[179, 178, 10],⟨areaIndex (2,8,9),true,(76743/250000)⟩⟩,
   .regular ⟨.polynomial 28,[174, 17, 166],⟨areaIndex (3,5,9),true,(338709/1000000)⟩⟩, .regular ⟨.polynomial 53,[171, 24, 167],⟨areaIndex (4,5,9),true,(146923/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(146923/500000)⟩, ⟨areaIndex (3,5,9),true,(338709/1000000)⟩, ⟨areaIndex (2,8,9),true,(76743/250000)⟩,
   ⟨areaIndex (2,5,9),true,(258231/500000)⟩, ⟨areaIndex (2,4,9),true,(90587/250000)⟩, ⟨areaIndex (2,4,5),true,(204073/500000)⟩,
   ⟨areaIndex (2,3,8),true,(35439/100000)⟩, ⟨areaIndex (2,3,4),true,(193591/500000)⟩, ⟨areaIndex (1,4,9),true,(506847/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(191669/500000)⟩, ⟨areaIndex (1,2,9),true,(331939/1000000)⟩, ⟨areaIndex (1,2,3),true,(109939/250000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 29,[0],⟨areaIndex (2,5,9),false,(353077/500000)⟩⟩, .regular ⟨.polynomial 29,[4],⟨areaIndex (4,5,9),false,(241769/500000)⟩⟩,
   .regular ⟨.polynomial 33,[13],⟨areaIndex (1,2,5),true,(109939/250000)⟩⟩, .regular ⟨.polynomial 35,[10],⟨areaIndex (2,4,5),false,(306409/500000)⟩⟩,
   .regular ⟨.polynomial 35,[9],⟨areaIndex (2,3,4),false,(295927/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[169, 190, 200, 46, 170, 0],⟨areaIndex (2,3,8),false,(133761/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[170, 191, 201, 47, 14, 10],⟨areaIndex (4,8,9),true,(11343/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[170, 188, 199, 34, 204, 46, 8],⟨areaIndex (3,5,7),true,(228849/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[171, 189, 200, 35, 28, 14, 27],⟨areaIndex (3,7,8),true,(90253/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[172, 190, 201, 36, 32, 31, 177],⟨areaIndex (5,7,8),true,(16831/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[5, 27, 196, 199, 21, 47],⟨areaIndex (1,2,7),true,(15373/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 28, 197, 200, 50, 16],⟨areaIndex (2,5,7),true,(178909/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(178909/1000000)⟩, ⟨areaIndex (1,2,7),true,(15373/100000)⟩, ⟨areaIndex (5,7,8),true,(16831/125000)⟩,
   ⟨areaIndex (3,7,8),true,(90253/500000)⟩, ⟨areaIndex (3,5,7),true,(228849/500000)⟩, ⟨areaIndex (4,8,9),true,(11343/100000)⟩,
   ⟨areaIndex (2,3,8),false,(133761/250000)⟩, ⟨areaIndex (2,3,4),false,(295927/500000)⟩, ⟨areaIndex (2,4,5),false,(306409/500000)⟩,
   ⟨areaIndex (1,2,5),true,(109939/250000)⟩, ⟨areaIndex (4,5,9),false,(241769/500000)⟩, ⟨areaIndex (2,5,9),false,(353077/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[133, 4, 0, 201, 19, 191],⟨areaIndex (3,4,7),true,(102459/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[7, 4, 195, 202, 10, 210, 36],⟨areaIndex (1,5,7),true,(349093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[138, 182, 33, 190, 53, 17],⟨areaIndex (2,5,8),true,(28119/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[13, 183, 8, 187, 52, 12, 25],⟨areaIndex (1,2,8),true,(24811/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,7, false⟩,[14, 184, 9, 188, 25, 2, 208],⟨areaIndex (1,7,8),true,(52229/250000)⟩⟩, .regular ⟨.polynomial 36,[199, 7],⟨areaIndex (2,3,5),true,(367249/500000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 39, 207],⟨areaIndex (1,2,3),true,(447547/1000000)⟩⟩, .regular ⟨.polynomial 0,[3, 214, 204],⟨areaIndex (1,2,4),true,(9109/15625)⟩⟩,
   .regular ⟨.polynomial 38,[215, 3, 190],⟨areaIndex (1,4,7),true,(98729/250000)⟩⟩, .regular ⟨.polynomial 54,[216, 33, 14],⟨areaIndex (1,4,9),true,(512431/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[211, 208, 9],⟨areaIndex (2,3,4),true,(195459/500000)⟩⟩, .regular ⟨.polynomial 40,[212, 205, 14],⟨areaIndex (2,3,8),true,(183253/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(183253/500000)⟩, ⟨areaIndex (2,3,4),true,(195459/500000)⟩, ⟨areaIndex (1,4,9),true,(512431/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(98729/250000)⟩, ⟨areaIndex (1,2,4),true,(9109/15625)⟩, ⟨areaIndex (1,2,3),true,(447547/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(367249/500000)⟩, ⟨areaIndex (1,7,8),true,(52229/250000)⟩, ⟨areaIndex (1,2,8),true,(24811/62500)⟩,
   ⟨areaIndex (2,5,8),true,(28119/125000)⟩, ⟨areaIndex (1,5,7),true,(349093/1000000)⟩, ⟨areaIndex (3,4,7),true,(102459/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 41,[209, 9, 196],⟨areaIndex (2,4,5),true,(51369/125000)⟩⟩, .regular ⟨.polynomial 43,[13, 206, 39],⟨areaIndex (2,5,9),true,(26007/50000)⟩⟩,
   .regular ⟨.polynomial 55,[198, 19, 194],⟨areaIndex (4,5,9),true,(29943/100000)⟩⟩, .regular ⟨.polynomial 45,[8, 213, 7, 216, 22],⟨areaIndex (1,2,7),true,(161929/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[10, 214, 217, 3, 23],⟨areaIndex (2,5,7),true,(44997/250000)⟩⟩, .regular ⟨.polynomial 56,[224, 33, 7, 214, 193],⟨areaIndex (4,8,9),true,(114159/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[27, 31, 227, 4, 151],⟨areaIndex (1,5,9),true,(128067/250000)⟩⟩, .regular ⟨.polynomial 4,[228, 199, 0, 207, 155],⟨areaIndex (1,5,8),true,(201909/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[14, 200, 6, 208, 156],⟨areaIndex (2,5,8),true,(56587/250000)⟩⟩, .regular ⟨.polynomial 8,[15, 225, 34, 5, 220, 19, 32],⟨areaIndex (1,3,7),true,(220377/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[13, 221, 226, 11, 12, 223, 199],⟨areaIndex (4,7,9),true,(46699/250000)⟩⟩, .regular ⟨.polynomial 47,[241, 220, 238, 15, 140, 12, 201],⟨areaIndex (1,3,8),true,(72221/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(72221/500000)⟩, ⟨areaIndex (4,7,9),true,(46699/250000)⟩, ⟨areaIndex (1,3,7),true,(220377/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(56587/250000)⟩, ⟨areaIndex (1,5,8),true,(201909/1000000)⟩, ⟨areaIndex (1,5,9),true,(128067/250000)⟩,
   ⟨areaIndex (4,8,9),true,(114159/1000000)⟩, ⟨areaIndex (2,5,7),true,(44997/250000)⟩, ⟨areaIndex (1,2,7),true,(161929/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(29943/100000)⟩, ⟨areaIndex (2,5,9),true,(26007/50000)⟩, ⟨areaIndex (2,4,5),true,(51369/125000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 12,[212, 40, 204, 13, 37, 221, 32],⟨areaIndex (3,8,9),true,(33143/200000)⟩⟩, .regular ⟨.polynomial 61,[9, 205, 219, 6, 21, 51, 36],⟨areaIndex (1,7,8),true,(114169/500000)⟩⟩,
   .regular ⟨.polynomial 49,[15, 52, 224, 39, 227, 11, 37],⟨areaIndex (3,4,7),true,(11073/50000)⟩⟩, .regular ⟨.polynomial 50,[228, 207, 221, 40, 15, 53, 38],⟨areaIndex (3,7,8),true,(185691/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[22, 232, 237, 221, 37, 213, 205],⟨areaIndex (5,7,9),true,(256277/1000000)⟩⟩, .regular ⟨.polynomial 58,[17, 233, 5, 222, 25, 214, 206],⟨areaIndex (7,8,9),true,(130633/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[23, 210, 239, 44, 39, 5, 163],⟨areaIndex (1,8,9),true,(331643/1000000)⟩⟩, .regular ⟨.polynomial 19,[15, 9, 232],⟨areaIndex (1,2,3),true,(237653/500000)⟩⟩,
   .regular ⟨.polynomial 51,[16, 236, 225],⟨areaIndex (1,2,9),true,(347929/1000000)⟩⟩, .regular ⟨.polynomial 21,[240, 7, 215],⟨areaIndex (1,4,7),true,(207169/500000)⟩⟩,
   .regular ⟨.polynomial 22,[241, 3, 16],⟨areaIndex (1,4,9),true,(269401/500000)⟩⟩, .regular ⟨.polynomial 23,[236, 233, 8],⟨areaIndex (2,3,4),true,(20373/50000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(20373/50000)⟩, ⟨areaIndex (1,4,9),true,(269401/500000)⟩, ⟨areaIndex (1,4,7),true,(207169/500000)⟩,
   ⟨areaIndex (1,2,9),true,(347929/1000000)⟩, ⟨areaIndex (1,2,3),true,(237653/500000)⟩, ⟨areaIndex (1,8,9),true,(331643/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(130633/1000000)⟩, ⟨areaIndex (5,7,9),true,(256277/1000000)⟩, ⟨areaIndex (3,7,8),true,(185691/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(11073/50000)⟩, ⟨areaIndex (1,7,8),true,(114169/500000)⟩, ⟨areaIndex (3,8,9),true,(33143/200000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 24,[237, 230, 8],⟨areaIndex (2,3,8),true,(371691/1000000)⟩⟩, .regular ⟨.polynomial 25,[234, 16, 221],⟨areaIndex (2,4,5),true,(103087/250000)⟩⟩,
   .regular ⟨.polynomial 26,[236, 231, 15],⟨areaIndex (2,4,9),true,(93199/250000)⟩⟩, .regular ⟨.polynomial 27,[22, 232, 10],⟨areaIndex (2,5,9),true,(105853/200000)⟩⟩,
   .regular ⟨.polynomial 59,[234, 233, 10],⟨areaIndex (2,8,9),true,(316633/1000000)⟩⟩, .regular ⟨.polynomial 28,[229, 16, 221],⟨areaIndex (3,5,9),true,(70343/200000)⟩⟩,
   .regular ⟨.polynomial 53,[226, 24, 222],⟨areaIndex (4,5,9),true,(300159/1000000)⟩⟩, .regular ⟨.polynomial 29,[0],⟨areaIndex (2,5,9),false,(699841/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[4],⟨areaIndex (4,5,9),false,(94147/200000)⟩⟩, .regular ⟨.polynomial 33,[13],⟨areaIndex (1,2,5),true,(237653/500000)⟩⟩,
   .regular ⟨.polynomial 35,[10],⟨areaIndex (2,4,5),false,(29627/50000)⟩⟩, .regular ⟨.polynomial 35,[9],⟨areaIndex (2,3,4),false,(146913/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(146913/250000)⟩, ⟨areaIndex (2,4,5),false,(29627/50000)⟩, ⟨areaIndex (1,2,5),true,(237653/500000)⟩,
   ⟨areaIndex (4,5,9),false,(94147/200000)⟩, ⟨areaIndex (2,5,9),false,(699841/1000000)⟩, ⟨areaIndex (4,5,9),true,(300159/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(70343/200000)⟩, ⟨areaIndex (2,8,9),true,(316633/1000000)⟩, ⟨areaIndex (2,5,9),true,(105853/200000)⟩,
   ⟨areaIndex (2,4,9),true,(93199/250000)⟩, ⟨areaIndex (2,4,5),true,(103087/250000)⟩, ⟨areaIndex (2,3,8),true,(371691/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[224, 245, 255, 44, 225, 0],⟨areaIndex (2,3,8),false,(132327/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[225, 246, 256, 45, 14, 10],⟨areaIndex (4,8,9),true,(29741/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[225, 243, 254, 34, 259, 44, 8],⟨areaIndex (3,5,7),true,(233373/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[226, 244, 255, 35, 27, 14, 26],⟨areaIndex (3,7,8),true,(96047/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[4, 25, 250, 253, 20, 44],⟨areaIndex (1,2,7),true,(4187/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 26, 251, 254, 47, 15],⟨areaIndex (2,5,7),true,(22687/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[5, 2, 248, 255, 8, 263, 34],⟨areaIndex (1,5,7),true,(5817/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[191, 235, 30, 243, 49, 15],⟨areaIndex (2,5,8),true,(113997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[11, 236, 6, 240, 48, 10, 23],⟨areaIndex (1,2,8),true,(106639/250000)⟩⟩, .regular ⟨.polynomial 37,[4, 35, 258],⟨areaIndex (1,2,3),true,(480857/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[1, 265, 255],⟨areaIndex (1,2,4),true,(153139/250000)⟩⟩, .regular ⟨.polynomial 54,[266, 28, 9],⟨areaIndex (1,4,9),true,(543607/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(543607/1000000)⟩, ⟨areaIndex (1,2,4),true,(153139/250000)⟩, ⟨areaIndex (1,2,3),true,(480857/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(106639/250000)⟩, ⟨areaIndex (2,5,8),true,(113997/500000)⟩, ⟨areaIndex (1,5,7),true,(5817/15625)⟩,
   ⟨areaIndex (2,5,7),true,(22687/125000)⟩, ⟨areaIndex (1,2,7),true,(4187/25000)⟩, ⟨areaIndex (3,7,8),true,(96047/500000)⟩,
   ⟨areaIndex (3,5,7),true,(233373/500000)⟩, ⟨areaIndex (4,8,9),true,(29741/250000)⟩, ⟨areaIndex (2,3,8),false,(132327/250000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 62,[261, 6, 9],⟨areaIndex (2,3,5),true,(370621/500000)⟩⟩, .regular ⟨.polynomial 40,[262, 255, 9],⟨areaIndex (2,3,8),true,(189047/500000)⟩⟩,
   .regular ⟨.polynomial 41,[259, 6, 246],⟨areaIndex (2,4,5),true,(206997/500000)⟩⟩, .regular ⟨.polynomial 43,[9, 256, 34],⟨areaIndex (2,5,9),true,(530773/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[248, 14, 244],⟨areaIndex (4,5,9),true,(76241/250000)⟩⟩, .regular ⟨.polynomial 45,[7, 263, 6, 266, 17],⟨areaIndex (1,2,7),true,(2163/12500)⟩⟩,
   .regular ⟨.polynomial 46,[5, 264, 267, 3, 18],⟨areaIndex (2,5,7),true,(22853/125000)⟩⟩, .regular ⟨.polynomial 56,[274, 28, 7, 264, 243],⟨areaIndex (4,8,9),true,(119591/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[22, 26, 277, 4, 201],⟨areaIndex (1,5,9),true,(269737/500000)⟩⟩, .regular ⟨.polynomial 4,[278, 249, 0, 257, 205],⟨areaIndex (1,5,8),true,(103409/500000)⟩⟩,
   .regular ⟨.polynomial 5,[9, 250, 6, 258, 206],⟨areaIndex (2,5,8),true,(229483/1000000)⟩⟩, .regular ⟨.polynomial 8,[10, 275, 29, 5, 270, 16, 27],⟨areaIndex (1,3,7),true,(234937/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(234937/1000000)⟩, ⟨areaIndex (2,5,8),true,(229483/1000000)⟩, ⟨areaIndex (1,5,8),true,(103409/500000)⟩,
   ⟨areaIndex (1,5,9),true,(269737/500000)⟩, ⟨areaIndex (4,8,9),true,(119591/1000000)⟩, ⟨areaIndex (2,5,7),true,(22853/125000)⟩,
   ⟨areaIndex (1,2,7),true,(2163/12500)⟩, ⟨areaIndex (4,5,9),true,(76241/250000)⟩, ⟨areaIndex (2,5,9),true,(530773/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(206997/500000)⟩, ⟨areaIndex (2,3,8),true,(189047/500000)⟩, ⟨areaIndex (2,3,5),true,(370621/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 60,[38, 271, 276, 36, 12, 273, 249],⟨areaIndex (4,7,9),true,(196457/1000000)⟩⟩, .regular ⟨.polynomial 47,[291, 270, 288, 14, 190, 37, 251],⟨areaIndex (1,3,8),true,(30047/200000)⟩⟩,
   .regular ⟨.polynomial 12,[262, 35, 254, 38, 32, 271, 27],⟨areaIndex (3,8,9),true,(2776/15625)⟩⟩, .regular ⟨.polynomial 61,[9, 255, 269, 6, 18, 46, 31],⟨areaIndex (1,7,8),true,(50177/200000)⟩⟩,
   .regular ⟨.polynomial 49,[40, 47, 274, 34, 277, 11, 32],⟨areaIndex (3,4,7),true,(236473/1000000)⟩⟩, .regular ⟨.polynomial 50,[278, 257, 271, 35, 15, 48, 33],⟨areaIndex (3,7,8),true,(12347/62500)⟩⟩,
   .regular ⟨.polynomial 17,[17, 282, 287, 271, 32, 263, 255],⟨areaIndex (5,7,9),true,(131181/500000)⟩⟩, .regular ⟨.polynomial 58,[17, 283, 5, 272, 22, 264, 256],⟨areaIndex (7,8,9),true,(13739/100000)⟩⟩,
   .regular ⟨.polynomial 18,[22, 260, 289, 39, 34, 5, 213],⟨areaIndex (1,8,9),true,(8857/25000)⟩⟩, .regular ⟨.polynomial 19,[15, 9, 282],⟨areaIndex (1,2,3),true,(500977/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[259, 25, 20],⟨areaIndex (1,3,8),true,(79143/500000)⟩⟩, .regular ⟨.polynomial 51,[17, 287, 276],⟨areaIndex (1,2,9),true,(1122/3125)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,9),true,(1122/3125)⟩, ⟨areaIndex (1,3,8),true,(79143/500000)⟩, ⟨areaIndex (1,2,3),true,(500977/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(8857/25000)⟩, ⟨areaIndex (7,8,9),true,(13739/100000)⟩, ⟨areaIndex (5,7,9),true,(131181/500000)⟩,
   ⟨areaIndex (3,7,8),true,(12347/62500)⟩, ⟨areaIndex (3,4,7),true,(236473/1000000)⟩, ⟨areaIndex (1,7,8),true,(50177/200000)⟩,
   ⟨areaIndex (3,8,9),true,(2776/15625)⟩, ⟨areaIndex (1,3,8),true,(30047/200000)⟩, ⟨areaIndex (4,7,9),true,(196457/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 21,[291, 8, 266],⟨areaIndex (1,4,7),true,(87377/200000)⟩⟩, .regular ⟨.polynomial 22,[292, 4, 17],⟨areaIndex (1,4,9),true,(566871/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[287, 284, 9],⟨areaIndex (2,3,4),true,(422473/1000000)⟩⟩, .regular ⟨.polynomial 64,[288, 20, 36],⟨areaIndex (2,3,5),true,(74257/100000)⟩⟩,
   .regular ⟨.polynomial 24,[289, 282, 10],⟨areaIndex (2,3,8),true,(5993/15625)⟩⟩, .regular ⟨.polynomial 25,[286, 18, 273],⟨areaIndex (2,4,5),true,(415483/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[288, 283, 17],⟨areaIndex (2,4,9),true,(382457/1000000)⟩⟩, .regular ⟨.polynomial 27,[24, 284, 12],⟨areaIndex (2,5,9),true,(269093/500000)⟩⟩,
   .regular ⟨.polynomial 59,[286, 285, 12],⟨areaIndex (2,8,9),true,(32339/100000)⟩⟩, .regular ⟨.polynomial 28,[281, 18, 273],⟨areaIndex (3,5,9),true,(22729/62500)⟩⟩,
   .regular ⟨.polynomial 53,[278, 26, 274],⟨areaIndex (4,5,9),true,(305591/1000000)⟩⟩, .regular ⟨.polynomial 29,[0],⟨areaIndex (2,5,9),false,(694409/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(694409/1000000)⟩, ⟨areaIndex (4,5,9),true,(305591/1000000)⟩, ⟨areaIndex (3,5,9),true,(22729/62500)⟩,
   ⟨areaIndex (2,8,9),true,(32339/100000)⟩, ⟨areaIndex (2,5,9),true,(269093/500000)⟩, ⟨areaIndex (2,4,9),true,(382457/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(415483/1000000)⟩, ⟨areaIndex (2,3,8),true,(5993/15625)⟩, ⟨areaIndex (2,3,5),true,(74257/100000)⟩,
   ⟨areaIndex (2,3,4),true,(422473/1000000)⟩, ⟨areaIndex (1,4,9),true,(566871/1000000)⟩, ⟨areaIndex (1,4,7),true,(87377/200000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 29,[4],⟨areaIndex (4,5,9),false,(230907/500000)⟩⟩, .regular ⟨.polynomial 33,[15],⟨areaIndex (1,2,5),true,(500977/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[11],⟨areaIndex (2,4,5),false,(577527/1000000)⟩⟩, .regular ⟨.polynomial 35,[9],⟨areaIndex (2,3,4),false,(584517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[276, 297, 307, 43, 277, 0],⟨areaIndex (2,3,8),false,(262497/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[277, 298, 308, 44, 3, 2],⟨areaIndex (2,5,8),false,(180707/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[278, 299, 309, 45, 16, 11],⟨areaIndex (4,8,9),true,(7743/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[278, 296, 307, 37, 312, 15, 9],⟨areaIndex (3,5,7),true,(475841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[279, 297, 308, 38, 21, 15, 29],⟨areaIndex (3,7,8),true,(205403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[280, 298, 309, 39, 35, 34, 285],⟨areaIndex (5,7,8),true,(13813/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[6, 29, 304, 307, 24, 47],⟨areaIndex (1,2,7),true,(177169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 30, 305, 308, 19, 17],⟨areaIndex (2,5,7),true,(46063/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(46063/250000)⟩, ⟨areaIndex (1,2,7),true,(177169/1000000)⟩, ⟨areaIndex (5,7,8),true,(13813/100000)⟩,
   ⟨areaIndex (3,7,8),true,(205403/1000000)⟩, ⟨areaIndex (3,5,7),true,(475841/1000000)⟩, ⟨areaIndex (4,8,9),true,(7743/62500)⟩,
   ⟨areaIndex (2,5,8),false,(180707/500000)⟩, ⟨areaIndex (2,3,8),false,(262497/500000)⟩, ⟨areaIndex (2,3,4),false,(584517/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(577527/1000000)⟩, ⟨areaIndex (1,2,5),true,(500977/1000000)⟩, ⟨areaIndex (4,5,9),false,(230907/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[8, 31, 306, 309, 8],⟨areaIndex (3,4,7),false,(398517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,8, false⟩,[9, 32, 307, 310, 7, 297, 293],⟨areaIndex (5,7,8),false,(43363/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[9, 5, 304, 311, 12, 319, 40],⟨areaIndex (1,5,7),true,(392781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[14, 291, 8, 295, 52, 13, 27],⟨areaIndex (1,2,8),true,(448169/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 40, 313],⟨areaIndex (1,2,3),true,(252553/500000)⟩⟩, .regular ⟨.polynomial 0,[1, 320, 310],⟨areaIndex (1,2,4),true,(634169/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[321, 33, 11],⟨areaIndex (1,4,9),true,(17849/31250)⟩⟩, .regular ⟨.polynomial 62,[316, 7, 11],⟨areaIndex (2,3,5),true,(753093/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[317, 310, 11],⟨areaIndex (2,3,8),true,(391403/1000000)⟩⟩, .regular ⟨.polynomial 43,[9, 310, 38],⟨areaIndex (2,5,9),true,(269807/500000)⟩⟩,
   .regular ⟨.polynomial 65,[302, 300, 12],⟨areaIndex (4,5,7),true,(32413/100000)⟩⟩, .regular ⟨.polynomial 55,[303, 16, 299],⟨areaIndex (4,5,9),true,(4842/15625)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(4842/15625)⟩, ⟨areaIndex (4,5,7),true,(32413/100000)⟩, ⟨areaIndex (2,5,9),true,(269807/500000)⟩,
   ⟨areaIndex (2,3,8),true,(391403/1000000)⟩, ⟨areaIndex (2,3,5),true,(753093/1000000)⟩, ⟨areaIndex (1,4,9),true,(17849/31250)⟩,
   ⟨areaIndex (1,2,4),true,(634169/1000000)⟩, ⟨areaIndex (1,2,3),true,(252553/500000)⟩, ⟨areaIndex (1,2,8),true,(448169/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(392781/1000000)⟩, ⟨areaIndex (5,7,8),false,(43363/200000)⟩, ⟨areaIndex (3,4,7),false,(398517/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 45,[7, 318, 6, 321, 20],⟨areaIndex (1,2,7),true,(36253/200000)⟩⟩, .regular ⟨.polynomial 56,[328, 30, 6, 318, 297],⟨areaIndex (4,8,9),true,(3889/31250)⟩⟩,
   .regular ⟨.polynomial 57,[24, 28, 331, 4, 255],⟨areaIndex (1,5,9),true,(112389/200000)⟩⟩, .regular ⟨.polynomial 4,[332, 303, 0, 311, 259],⟨areaIndex (1,5,8),true,(26359/125000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 304, 6, 312, 260],⟨areaIndex (2,5,8),true,(3644/15625)⟩⟩, .regular ⟨.polynomial 66,[326, 6, 323, 21, 16],⟨areaIndex (2,5,7),true,(37337/200000)⟩⟩,
   .regular ⟨.polynomial 8,[10, 330, 32, 5, 325, 15, 30],⟨areaIndex (1,3,7),true,(31049/125000)⟩⟩, .regular ⟨.polynomial 60,[42, 326, 331, 40, 12, 328, 304],⟨areaIndex (4,7,9),true,(102913/500000)⟩⟩,
   .regular ⟨.polynomial 12,[316, 37, 308, 41, 34, 325, 29],⟨areaIndex (3,8,9),true,(9409/50000)⟩⟩, .regular ⟨.polynomial 49,[42, 50, 327, 35, 330, 9, 33],⟨areaIndex (3,4,7),true,(9993/40000)⟩⟩,
   .regular ⟨.polynomial 50,[331, 310, 324, 36, 13, 51, 34],⟨areaIndex (3,7,8),true,(209039/1000000)⟩⟩, .regular ⟨.polynomial 17,[15, 335, 340, 324, 33, 316, 308],⟨areaIndex (5,7,9),true,(267761/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(267761/1000000)⟩, ⟨areaIndex (3,7,8),true,(209039/1000000)⟩, ⟨areaIndex (3,4,7),true,(9993/40000)⟩,
   ⟨areaIndex (3,8,9),true,(9409/50000)⟩, ⟨areaIndex (4,7,9),true,(102913/500000)⟩, ⟨areaIndex (1,3,7),true,(31049/125000)⟩,
   ⟨areaIndex (2,5,7),true,(37337/200000)⟩, ⟨areaIndex (2,5,8),true,(3644/15625)⟩, ⟨areaIndex (1,5,8),true,(26359/125000)⟩,
   ⟨areaIndex (1,5,9),true,(112389/200000)⟩, ⟨areaIndex (4,8,9),true,(3889/31250)⟩, ⟨areaIndex (1,2,7),true,(36253/200000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 18,[19, 312, 341, 39, 34, 3, 265],⟨areaIndex (1,8,9),true,(93031/250000)⟩⟩, .regular ⟨.polynomial 67,[310, 19, 46],⟨areaIndex (1,3,4),true,(205139/500000)⟩⟩,
   .regular ⟨.polynomial 68,[311, 36, 18],⟨areaIndex (1,3,5),true,(303853/500000)⟩⟩, .regular ⟨.polynomial 19,[14, 8, 336],⟨areaIndex (1,2,3),true,(522657/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[313, 24, 19],⟨areaIndex (1,3,8),true,(24151/125000)⟩⟩, .regular ⟨.polynomial 51,[16, 341, 330],⟨areaIndex (1,2,9),true,(73453/200000)⟩⟩,
   .regular ⟨.polynomial 22,[345, 5, 16],⟨areaIndex (1,4,9),true,(147393/250000)⟩⟩, .regular ⟨.polynomial 23,[340, 337, 9],⟨areaIndex (2,3,4),true,(17433/40000)⟩⟩,
   .regular ⟨.polynomial 64,[341, 14, 36],⟨areaIndex (2,3,5),true,(377763/500000)⟩⟩, .regular ⟨.polynomial 24,[342, 335, 10],⟨areaIndex (2,3,8),true,(395039/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[339, 17, 326],⟨areaIndex (2,4,5),true,(26201/62500)⟩⟩, .regular ⟨.polynomial 26,[341, 336, 15],⟨areaIndex (2,4,9),true,(195913/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(195913/500000)⟩, ⟨areaIndex (2,4,5),true,(26201/62500)⟩, ⟨areaIndex (2,3,8),true,(395039/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(377763/500000)⟩, ⟨areaIndex (2,3,4),true,(17433/40000)⟩, ⟨areaIndex (1,4,9),true,(147393/250000)⟩,
   ⟨areaIndex (1,2,9),true,(73453/200000)⟩, ⟨areaIndex (1,3,8),true,(24151/125000)⟩, ⟨areaIndex (1,2,3),true,(522657/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(303853/500000)⟩, ⟨areaIndex (1,3,4),true,(205139/500000)⟩, ⟨areaIndex (1,8,9),true,(93031/250000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 27,[18, 337, 12],⟨areaIndex (2,5,9),true,(273723/500000)⟩⟩, .regular ⟨.polynomial 28,[333, 16, 325],⟨areaIndex (3,5,9),true,(18709/50000)⟩⟩,
   .regular ⟨.polynomial 53,[330, 24, 326],⟨areaIndex (4,5,9),true,(19403/62500)⟩⟩, .regular ⟨.polynomial 69,[37, 15, 327],⟨areaIndex (7,8,9),true,(71973/500000)⟩⟩,
   .regular ⟨.polynomial 29,[1],⟨areaIndex (2,5,9),false,(43097/62500)⟩⟩, .regular ⟨.polynomial 29,[4],⟨areaIndex (4,5,9),false,(226277/500000)⟩⟩,
   .regular ⟨.polynomial 33,[14],⟨areaIndex (1,2,5),true,(522657/1000000)⟩⟩, .regular ⟨.polynomial 35,[11],⟨areaIndex (2,4,5),false,(22567/40000)⟩⟩,
   .regular ⟨.polynomial 35,[9],⟨areaIndex (2,3,4),false,(36299/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[329, 350, 360, 41, 330, 0],⟨areaIndex (2,3,8),false,(520771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[330, 351, 361, 42, 3, 2],⟨areaIndex (2,5,8),false,(174359/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[331, 352, 362, 43, 16, 11],⟨areaIndex (4,8,9),true,(128073/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(128073/1000000)⟩, ⟨areaIndex (2,5,8),false,(174359/500000)⟩, ⟨areaIndex (2,3,8),false,(520771/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(36299/62500)⟩, ⟨areaIndex (2,4,5),false,(22567/40000)⟩, ⟨areaIndex (1,2,5),true,(522657/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(226277/500000)⟩, ⟨areaIndex (2,5,9),false,(43097/62500)⟩, ⟨areaIndex (7,8,9),true,(71973/500000)⟩,
   ⟨areaIndex (4,5,9),true,(19403/62500)⟩, ⟨areaIndex (3,5,9),true,(18709/50000)⟩, ⟨areaIndex (2,5,9),true,(273723/500000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[331, 349, 360, 35, 21, 15, 10],⟨areaIndex (3,5,7),true,(97009/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[332, 350, 361, 36, 20, 15, 28],⟨areaIndex (3,7,8),true,(14149/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[333, 351, 362, 37, 34, 33, 338],⟨areaIndex (5,7,8),true,(69767/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[6, 29, 357, 360, 23, 45],⟨areaIndex (1,2,7),true,(4631/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 30, 358, 361, 19, 17],⟨areaIndex (2,5,7),true,(188109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[8, 31, 359, 362, 8],⟨areaIndex (3,4,7),false,(12337/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,8, false⟩,[9, 32, 360, 363, 7, 350, 346],⟨areaIndex (5,7,8),false,(41451/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[9, 5, 357, 364, 12, 28, 39],⟨areaIndex (1,5,7),true,(16691/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[14, 344, 8, 348, 50, 13, 26],⟨areaIndex (1,2,8),true,(466089/1000000)⟩⟩, .regular ⟨.polynomial 37,[5, 38, 366],⟨areaIndex (1,2,3),true,(65829/125000)⟩⟩,
   .regular ⟨.polynomial 0,[1, 373, 363],⟨areaIndex (1,2,4),true,(652089/1000000)⟩⟩, .regular ⟨.polynomial 70,[7, 371, 360],⟨areaIndex (1,2,9),true,(9281/25000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,9),true,(9281/25000)⟩, ⟨areaIndex (1,2,4),true,(652089/1000000)⟩, ⟨areaIndex (1,2,3),true,(65829/125000)⟩,
   ⟨areaIndex (1,2,8),true,(466089/1000000)⟩, ⟨areaIndex (1,5,7),true,(16691/40000)⟩, ⟨areaIndex (5,7,8),false,(41451/200000)⟩,
   ⟨areaIndex (3,4,7),false,(12337/31250)⟩, ⟨areaIndex (2,5,7),true,(188109/1000000)⟩, ⟨areaIndex (1,2,7),true,(4631/25000)⟩,
   ⟨areaIndex (5,7,8),true,(69767/500000)⟩, ⟨areaIndex (3,7,8),true,(14149/62500)⟩, ⟨areaIndex (3,5,7),true,(97009/200000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 54,[375, 35, 12],⟨areaIndex (1,4,9),true,(593197/1000000)⟩⟩, .regular ⟨.polynomial 62,[370, 8, 12],⟨areaIndex (2,3,5),true,(383077/500000)⟩⟩,
   .regular ⟨.polynomial 40,[371, 364, 12],⟨areaIndex (2,3,8),true,(12887/31250)⟩⟩, .regular ⟨.polynomial 43,[10, 364, 39],⟨areaIndex (2,5,9),true,(54887/100000)⟩⟩,
   .regular ⟨.polynomial 44,[366, 365, 24],⟨areaIndex (2,8,9),true,(164973/500000)⟩⟩, .regular ⟨.polynomial 65,[357, 355, 14],⟨areaIndex (4,5,7),true,(162767/500000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 372, 7, 375, 21],⟨areaIndex (1,2,7),true,(94373/500000)⟩⟩, .regular ⟨.polynomial 56,[382, 31, 6, 372, 351],⟨areaIndex (4,8,9),true,(64273/500000)⟩⟩,
   .regular ⟨.polynomial 57,[25, 30, 41, 4, 309],⟨areaIndex (1,5,9),true,(583373/1000000)⟩⟩, .regular ⟨.polynomial 4,[42, 357, 0, 365, 313],⟨areaIndex (1,5,8),true,(214881/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 358, 6, 366, 314],⟨areaIndex (2,5,8),true,(118621/500000)⟩⟩, .regular ⟨.polynomial 66,[380, 5, 377, 22, 17],⟨areaIndex (2,5,7),true,(190949/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(190949/1000000)⟩, ⟨areaIndex (2,5,8),true,(118621/500000)⟩, ⟨areaIndex (1,5,8),true,(214881/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(583373/1000000)⟩, ⟨areaIndex (4,8,9),true,(64273/500000)⟩, ⟨areaIndex (1,2,7),true,(94373/500000)⟩,
   ⟨areaIndex (4,5,7),true,(162767/500000)⟩, ⟨areaIndex (2,8,9),true,(164973/500000)⟩, ⟨areaIndex (2,5,9),true,(54887/100000)⟩,
   ⟨areaIndex (2,3,8),true,(12887/31250)⟩, ⟨areaIndex (2,3,5),true,(383077/500000)⟩, ⟨areaIndex (1,4,9),true,(593197/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 8,[10, 384, 34, 5, 379, 16, 31],⟨areaIndex (1,3,7),true,(26203/100000)⟩⟩, .regular ⟨.polynomial 12,[369, 37, 361, 41, 35, 378, 29],⟨areaIndex (3,8,9),true,(6191/31250)⟩⟩,
   .regular ⟨.polynomial 71,[16, 362, 381, 4, 14, 370, 27],⟨areaIndex (1,3,9),true,(296761/1000000)⟩⟩, .regular ⟨.polynomial 14,[16, 363, 380, 6, 390, 11, 350],⟨areaIndex (4,5,9),true,(315097/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[44, 52, 382, 38, 385, 0, 35],⟨areaIndex (3,4,7),true,(131099/500000)⟩⟩, .regular ⟨.polynomial 16,[45, 389, 51, 378, 18, 370, 362],⟨areaIndex (4,7,9),true,(107781/500000)⟩⟩,
   .regular ⟨.polynomial 17,[16, 390, 51, 379, 35, 371, 363],⟨areaIndex (5,7,9),true,(136437/500000)⟩⟩, .regular ⟨.polynomial 18,[21, 367, 52, 14, 36, 5, 320],⟨areaIndex (1,8,9),true,(389229/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[365, 21, 48],⟨areaIndex (1,3,4),true,(8831/20000)⟩⟩, .regular ⟨.polynomial 68,[366, 38, 19],⟨areaIndex (1,3,5),true,(642447/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[15, 9, 391],⟨areaIndex (1,2,3),true,(16993/31250)⟩⟩, .regular ⟨.polynomial 63,[368, 26, 20],⟨areaIndex (1,3,8),true,(232109/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(232109/1000000)⟩, ⟨areaIndex (1,2,3),true,(16993/31250)⟩, ⟨areaIndex (1,3,5),true,(642447/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(8831/20000)⟩, ⟨areaIndex (1,8,9),true,(389229/1000000)⟩, ⟨areaIndex (5,7,9),true,(136437/500000)⟩,
   ⟨areaIndex (4,7,9),true,(107781/500000)⟩, ⟨areaIndex (3,4,7),true,(131099/500000)⟩, ⟨areaIndex (4,5,9),true,(315097/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(296761/1000000)⟩, ⟨areaIndex (3,8,9),true,(6191/31250)⟩, ⟨areaIndex (1,3,7),true,(26203/100000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 72,[41, 359, 13],⟨areaIndex (1,5,8),true,(11663/50000)⟩⟩, .regular ⟨.polynomial 51,[18, 397, 386],⟨areaIndex (1,2,9),true,(187373/500000)⟩⟩,
   .regular ⟨.polynomial 22,[401, 6, 18],⟨areaIndex (1,4,9),true,(24431/40000)⟩⟩, .regular ⟨.polynomial 23,[396, 393, 10],⟨areaIndex (2,3,4),true,(224099/500000)⟩⟩,
   .regular ⟨.polynomial 64,[397, 16, 39],⟨areaIndex (2,3,5),true,(384497/500000)⟩⟩, .regular ⟨.polynomial 25,[394, 18, 381],⟨areaIndex (2,4,5),true,(211621/500000)⟩⟩,
   .regular ⟨.polynomial 26,[396, 391, 12],⟨areaIndex (2,4,9),true,(200781/500000)⟩⟩, .regular ⟨.polynomial 27,[19, 392, 12],⟨areaIndex (2,5,9),true,(556823/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[388, 18, 380],⟨areaIndex (3,5,9),true,(24007/62500)⟩⟩, .regular ⟨.polynomial 69,[38, 14, 381],⟨areaIndex (7,8,9),true,(158619/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[18],⟨areaIndex (2,5,9),false,(684903/1000000)⟩⟩, .regular ⟨.polynomial 29,[3],⟨areaIndex (4,5,9),false,(443177/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(443177/1000000)⟩, ⟨areaIndex (2,5,9),false,(684903/1000000)⟩, ⟨areaIndex (7,8,9),true,(158619/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(24007/62500)⟩, ⟨areaIndex (2,5,9),true,(556823/1000000)⟩, ⟨areaIndex (2,4,9),true,(200781/500000)⟩,
   ⟨areaIndex (2,4,5),true,(211621/500000)⟩, ⟨areaIndex (2,3,5),true,(384497/500000)⟩, ⟨areaIndex (2,3,4),true,(224099/500000)⟩,
   ⟨areaIndex (1,4,9),true,(24431/40000)⟩, ⟨areaIndex (1,2,9),true,(187373/500000)⟩, ⟨areaIndex (1,5,8),true,(11663/50000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 33,[13],⟨areaIndex (1,2,5),true,(16993/31250)⟩⟩, .regular ⟨.polynomial 35,[9],⟨areaIndex (2,4,5),false,(275901/500000)⟩⟩,
   .regular ⟨.polynomial 35,[8],⟨areaIndex (2,3,4),false,(288379/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[383, 404, 414, 42, 384, 0],⟨areaIndex (2,3,8),false,(516489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[384, 405, 415, 43, 3, 2],⟨areaIndex (2,5,8),false,(168409/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[385, 406, 416, 44, 14, 10],⟨areaIndex (4,8,9),true,(13211/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[385, 403, 414, 35, 20, 13, 9],⟨areaIndex (3,5,7),true,(500087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[386, 404, 415, 36, 19, 40, 29],⟨areaIndex (3,7,8),true,(60719/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[387, 405, 416, 37, 19, 33, 392],⟨areaIndex (5,7,8),true,(144297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[6, 28, 411, 414, 22, 46],⟨areaIndex (1,2,7),true,(48207/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 29, 412, 415, 17, 16],⟨areaIndex (2,5,7),true,(192243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[8, 30, 413, 416, 8],⟨areaIndex (3,4,7),false,(195379/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(195379/500000)⟩, ⟨areaIndex (2,5,7),true,(192243/1000000)⟩, ⟨areaIndex (1,2,7),true,(48207/250000)⟩,
   ⟨areaIndex (5,7,8),true,(144297/1000000)⟩, ⟨areaIndex (3,7,8),true,(60719/250000)⟩, ⟨areaIndex (3,5,7),true,(500087/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(13211/100000)⟩, ⟨areaIndex (2,5,8),false,(168409/500000)⟩, ⟨areaIndex (2,3,8),false,(516489/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(288379/500000)⟩, ⟨areaIndex (2,4,5),false,(275901/500000)⟩, ⟨areaIndex (1,2,5),true,(16993/31250)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 31, 414, 417, 349, 407],⟨areaIndex (3,5,7),false,(37469/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,8, false⟩,[10, 32, 415, 418, 8, 405, 401],⟨areaIndex (5,7,8),false,(99103/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[11, 33, 416, 419, 15, 17, 34],⟨areaIndex (5,7,9),false,(351283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[11, 7, 413, 420, 14, 29, 26],⟨areaIndex (1,5,7),true,(452957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[16, 400, 10, 404, 53, 15, 26],⟨areaIndex (1,2,8),true,(483333/1000000)⟩⟩, .regular ⟨.polynomial 37,[7, 40, 422],⟨areaIndex (1,2,3),true,(273929/500000)⟩⟩,
   .regular ⟨.polynomial 0,[1, 429, 419],⟨areaIndex (1,2,4),true,(669333/1000000)⟩⟩, .regular ⟨.polynomial 70,[9, 427, 416],⟨areaIndex (1,2,9),true,(94707/250000)⟩⟩,
   .regular ⟨.polynomial 54,[431, 36, 14],⟨areaIndex (1,4,9),true,(614339/1000000)⟩⟩, .regular ⟨.polynomial 62,[426, 10, 14],⟨areaIndex (2,3,5),true,(78533/100000)⟩⟩,
   .regular ⟨.polynomial 40,[427, 420, 14],⟨areaIndex (2,3,8),true,(107219/250000)⟩⟩, .regular ⟨.polynomial 43,[12, 420, 40],⟨areaIndex (2,5,9),true,(558117/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(558117/1000000)⟩, ⟨areaIndex (2,3,8),true,(107219/250000)⟩, ⟨areaIndex (2,3,5),true,(78533/100000)⟩,
   ⟨areaIndex (1,4,9),true,(614339/1000000)⟩, ⟨areaIndex (1,2,9),true,(94707/250000)⟩, ⟨areaIndex (1,2,4),true,(669333/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(273929/500000)⟩, ⟨areaIndex (1,2,8),true,(483333/1000000)⟩, ⟨areaIndex (1,5,7),true,(452957/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(351283/1000000)⟩, ⟨areaIndex (5,7,8),false,(99103/500000)⟩, ⟨areaIndex (3,5,7),false,(37469/62500)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 44,[422, 421, 26],⟨areaIndex (2,8,9),true,(344619/1000000)⟩⟩, .regular ⟨.polynomial 65,[413, 411, 16],⟨areaIndex (4,5,7),true,(330297/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[25, 47, 6, 40, 407],⟨areaIndex (1,5,9),true,(626193/1000000)⟩⟩, .regular ⟨.polynomial 45,[9, 429, 8, 432, 24],⟨areaIndex (1,2,7),true,(196267/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[409, 29, 27, 431, 6],⟨areaIndex (1,2,9),false,(499313/1000000)⟩⟩, .regular ⟨.polynomial 56,[440, 34, 8, 430, 409],⟨areaIndex (4,8,9),true,(5303/40000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 414, 6, 422, 370],⟨areaIndex (2,5,8),true,(24237/100000)⟩⟩, .regular ⟨.polynomial 66,[436, 5, 433, 24, 19],⟨areaIndex (2,5,7),true,(19763/100000)⟩⟩,
   .regular ⟨.polynomial 75,[9, 416, 7, 424, 27],⟨areaIndex (3,8,9),true,(53393/250000)⟩⟩, .regular ⟨.polynomial 76,[425, 13, 417, 15, 0, 32, 404],⟨areaIndex (3,5,9),true,(192083/500000)⟩⟩,
   .regular ⟨.polynomial 8,[12, 442, 0, 6, 437, 18, 35],⟨areaIndex (1,3,7),true,(69557/250000)⟩⟩, .regular ⟨.polynomial 14,[16, 419, 436, 8, 446, 11, 406],⟨areaIndex (4,5,9),true,(327337/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(327337/1000000)⟩, ⟨areaIndex (1,3,7),true,(69557/250000)⟩, ⟨areaIndex (3,5,9),true,(192083/500000)⟩,
   ⟨areaIndex (3,8,9),true,(53393/250000)⟩, ⟨areaIndex (2,5,7),true,(19763/100000)⟩, ⟨areaIndex (2,5,8),true,(24237/100000)⟩,
   ⟨areaIndex (4,8,9),true,(5303/40000)⟩, ⟨areaIndex (1,2,9),false,(499313/1000000)⟩, ⟨areaIndex (1,2,7),true,(196267/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(626193/1000000)⟩, ⟨areaIndex (4,5,7),true,(330297/1000000)⟩, ⟨areaIndex (2,8,9),true,(344619/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 49,[44, 53, 438, 2, 441, 0, 37],⟨areaIndex (3,4,7),true,(275179/1000000)⟩⟩, .regular ⟨.polynomial 16,[45, 445, 52, 434, 18, 426, 418],⟨areaIndex (4,7,9),true,(224323/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[16, 446, 52, 435, 37, 427, 419],⟨areaIndex (5,7,9),true,(28367/100000)⟩⟩, .regular ⟨.polynomial 17,[420, 24, 17, 447, 53, 436, 38],⟨areaIndex (3,7,9),false,(21671/125000)⟩⟩,
   .regular ⟨.polynomial 18,[22, 424, 54, 15, 39, 7, 377],⟨areaIndex (1,8,9),true,(428319/1000000)⟩⟩, .regular ⟨.polynomial 68,[422, 40, 19],⟨areaIndex (1,3,5),true,(341371/500000)⟩⟩,
   .regular ⟨.polynomial 19,[14, 7, 447],⟨areaIndex (1,2,3),true,(113499/200000)⟩⟩, .regular ⟨.polynomial 63,[424, 26, 20],⟨areaIndex (1,3,8),true,(53169/200000)⟩⟩,
   .regular ⟨.polynomial 72,[43, 415, 13],⟨areaIndex (1,5,8),true,(259507/1000000)⟩⟩, .regular ⟨.polynomial 51,[17, 453, 442],⟨areaIndex (1,2,9),true,(382267/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[457, 5, 16],⟨areaIndex (1,4,9),true,(326947/500000)⟩⟩, .regular ⟨.polynomial 23,[452, 449, 10],⟨areaIndex (2,3,4),true,(461179/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(461179/1000000)⟩, ⟨areaIndex (1,4,9),true,(326947/500000)⟩, ⟨areaIndex (1,2,9),true,(382267/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(259507/1000000)⟩, ⟨areaIndex (1,3,8),true,(53169/200000)⟩, ⟨areaIndex (1,2,3),true,(113499/200000)⟩,
   ⟨areaIndex (1,3,5),true,(341371/500000)⟩, ⟨areaIndex (1,8,9),true,(428319/1000000)⟩, ⟨areaIndex (3,7,9),false,(21671/125000)⟩,
   ⟨areaIndex (5,7,9),true,(28367/100000)⟩, ⟨areaIndex (4,7,9),true,(224323/1000000)⟩, ⟨areaIndex (3,4,7),true,(275179/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 64,[453, 16, 41],⟨areaIndex (2,3,5),true,(790717/1000000)⟩⟩, .regular ⟨.polynomial 25,[450, 18, 437],⟨areaIndex (2,4,5),true,(42837/100000)⟩⟩,
   .regular ⟨.polynomial 26,[452, 447, 12],⟨areaIndex (2,4,9),true,(410323/1000000)⟩⟩, .regular ⟨.polynomial 27,[19, 448, 12],⟨areaIndex (2,5,9),true,(5743/10000)⟩⟩,
   .regular ⟨.polynomial 77,[39, 12, 13],⟨areaIndex (3,5,9),false,(244601/500000)⟩⟩, .regular ⟨.polynomial 28,[445, 20, 437],⟨areaIndex (3,5,9),true,(99893/250000)⟩⟩,
   .regular ⟨.polynomial 69,[40, 15, 438],⟨areaIndex (7,8,9),true,(5577/31250)⟩⟩, .regular ⟨.polynomial 29,[19],⟨areaIndex (2,5,9),false,(672663/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[4],⟨areaIndex (4,5,9),false,(4257/10000)⟩⟩, .regular ⟨.polynomial 33,[14],⟨areaIndex (1,2,5),true,(113499/200000)⟩⟩,
   .regular ⟨.polynomial 35,[10],⟨areaIndex (2,4,5),false,(538821/1000000)⟩⟩, .regular ⟨.polynomial 35,[9],⟨areaIndex (2,3,4),false,(57163/100000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(57163/100000)⟩, ⟨areaIndex (2,4,5),false,(538821/1000000)⟩, ⟨areaIndex (1,2,5),true,(113499/200000)⟩,
   ⟨areaIndex (4,5,9),false,(4257/10000)⟩, ⟨areaIndex (2,5,9),false,(672663/1000000)⟩, ⟨areaIndex (7,8,9),true,(5577/31250)⟩,
   ⟨areaIndex (3,5,9),true,(99893/250000)⟩, ⟨areaIndex (3,5,9),false,(244601/500000)⟩, ⟨areaIndex (2,5,9),true,(5743/10000)⟩,
   ⟨areaIndex (2,4,9),true,(410323/1000000)⟩, ⟨areaIndex (2,4,5),true,(42837/100000)⟩, ⟨areaIndex (2,3,5),true,(790717/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[440, 461, 471, 43, 441, 0],⟨areaIndex (2,3,8),false,(511327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[441, 462, 472, 44, 3, 2],⟨areaIndex (2,5,8),false,(32413/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[442, 463, 473, 45, 15, 11],⟨areaIndex (4,8,9),true,(138881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[34, 460, 471, 35, 21, 14, 9],⟨areaIndex (3,5,7),true,(525167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[35, 461, 472, 36, 20, 41, 31],⟨areaIndex (3,7,8),true,(263409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[5, 28, 467, 470, 22, 46],⟨areaIndex (1,2,7),true,(100611/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 29, 468, 471, 17, 16],⟨areaIndex (2,5,7),true,(3099/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 30, 469, 472, 404, 462],⟨areaIndex (3,5,7),false,(298373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[8, 31, 470, 473, 12, 14, 32],⟨areaIndex (5,7,9),false,(167763/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[8, 4, 467, 474, 11, 27, 24],⟨areaIndex (1,5,7),true,(61893/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,5,7, false⟩,[17, 454, 37, 462, 6, 31],⟨areaIndex (5,7,8),true,(38441/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[14, 455, 8, 459, 52, 13, 25],⟨areaIndex (1,2,8),true,(505409/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(505409/1000000)⟩, ⟨areaIndex (5,7,8),true,(38441/250000)⟩, ⟨areaIndex (1,5,7),true,(61893/125000)⟩,
   ⟨areaIndex (5,7,9),false,(167763/500000)⟩, ⟨areaIndex (3,5,7),false,(298373/500000)⟩, ⟨areaIndex (2,5,7),true,(3099/15625)⟩,
   ⟨areaIndex (1,2,7),true,(100611/500000)⟩, ⟨areaIndex (3,7,8),true,(263409/1000000)⟩, ⟨areaIndex (3,5,7),true,(525167/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(138881/1000000)⟩, ⟨areaIndex (2,5,8),false,(32413/100000)⟩, ⟨areaIndex (2,3,8),false,(511327/1000000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 37,[6, 37, 477],⟨areaIndex (1,2,3),true,(11449/20000)⟩⟩, .regular ⟨.polynomial 37,[454, 7, 478],⟨areaIndex (1,3,7),false,(176071/500000)⟩⟩,
   .regular ⟨.polynomial 0,[2, 485, 475],⟨areaIndex (1,2,4),true,(691409/1000000)⟩⟩, .regular ⟨.polynomial 70,[9, 483, 472],⟨areaIndex (1,2,9),true,(193611/500000)⟩⟩,
   .regular ⟨.polynomial 62,[481, 9, 12],⟨areaIndex (2,3,5),true,(816503/1000000)⟩⟩, .regular ⟨.polynomial 40,[482, 475, 12],⟨areaIndex (2,3,8),true,(449409/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[476, 475, 23],⟨areaIndex (2,8,9),true,(22779/62500)⟩⟩, .regular ⟨.polynomial 45,[6, 481, 4, 484, 19],⟨areaIndex (1,2,7),true,(10281/50000)⟩⟩,
   .regular ⟨.polynomial 75,[2, 464, 1, 472, 18],⟨areaIndex (3,8,9),true,(233517/1000000)⟩⟩, .regular ⟨.polynomial 76,[473, 5, 465, 8, 0, 23, 452],⟨areaIndex (3,5,9),true,(210551/500000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 490, 0, 2, 485, 12, 8],⟨areaIndex (2,5,9),true,(592289/1000000)⟩⟩, .regular ⟨.polynomial 8,[27, 9, 6, 491, 1, 3, 13],⟨areaIndex (2,3,9),false,(150161/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,3,9),false,(150161/1000000)⟩, ⟨areaIndex (2,5,9),true,(592289/1000000)⟩, ⟨areaIndex (3,5,9),true,(210551/500000)⟩,
   ⟨areaIndex (3,8,9),true,(233517/1000000)⟩, ⟨areaIndex (1,2,7),true,(10281/50000)⟩, ⟨areaIndex (2,8,9),true,(22779/62500)⟩,
   ⟨areaIndex (2,3,8),true,(449409/1000000)⟩, ⟨areaIndex (2,3,5),true,(816503/1000000)⟩, ⟨areaIndex (1,2,9),true,(193611/500000)⟩,
   ⟨areaIndex (1,2,4),true,(691409/1000000)⟩, ⟨areaIndex (1,3,7),false,(176071/500000)⟩, ⟨areaIndex (1,2,3),true,(11449/20000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 78,[489, 468, 481, 476, 487, 13, 22],⟨areaIndex (3,7,9),true,(19497/200000)⟩⟩, .regular ⟨.polynomial 17,[8, 493, 43, 482, 27, 0, 466],⟨areaIndex (5,7,9),true,(37663/125000)⟩⟩,
   .regular ⟨.polynomial 17,[467, 17, 9, 494, 44, 483, 28],⟨areaIndex (3,7,9),false,(136463/1000000)⟩⟩, .regular ⟨.polynomial 68,[468, 29, 10],⟨areaIndex (1,3,5),true,(368817/500000)⟩⟩,
   .regular ⟨.polynomial 79,[4, 5, 6],⟨areaIndex (2,3,5),true,(86323/100000)⟩⟩, .regular ⟨.polynomial 77,[21, 2, 3],⟨areaIndex (3,5,9),false,(86381/200000)⟩⟩,
   .regular ⟨.polynomial 28,[0, 9, 474],⟨areaIndex (3,5,8),false,(26347/250000)⟩⟩, .regular ⟨.polynomial 34,[2],⟨areaIndex (3,4,5),false,(13677/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,3,5, false⟩,[472, 493, 503, 20, 4, 3, 0],⟨areaIndex (3,5,8),true,(107841/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(107841/1000000)⟩, ⟨areaIndex (3,4,5),false,(13677/100000)⟩, ⟨areaIndex (3,5,8),false,(26347/250000)⟩,
   ⟨areaIndex (3,5,9),false,(86381/200000)⟩, ⟨areaIndex (2,3,5),true,(86323/100000)⟩, ⟨areaIndex (1,3,5),true,(368817/500000)⟩,
   ⟨areaIndex (3,7,9),false,(136463/1000000)⟩, ⟨areaIndex (5,7,9),true,(37663/125000)⟩, ⟨areaIndex (3,7,9),true,(19497/200000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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
  exact false_of_endpoints (l := 0) (u := 2)
    (index := areaIndex (3,5,8)) (low := (107841/1000000))
    (high := (26347/250000)) hb39
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpppmpmStage0
