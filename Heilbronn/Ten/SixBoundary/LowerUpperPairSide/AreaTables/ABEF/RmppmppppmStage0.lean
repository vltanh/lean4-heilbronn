module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmppppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmppppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(680387/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((109869/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(170969/250000)), ((119863/1000000),(641089/1000000)), ((45827/200000),(907/1000)), ((28071/100000),(442847/500000)), ((71/100),(1)), ((119863/1000000),(119149/157000))]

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
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (2,4,7) true,
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (1,4,7) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (4,7,9) true, Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false, Bracket.fact (1,5,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,5,9),false,(35729857/39250000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,5,9),false,(30599867711/31400000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,1,9),false,(114092658251537/157000000000000)⟩, ⟨areaIndex (0,1,4),false,(19708487391/25000000000)⟩, ⟨areaIndex (0,1,3),false,(814056264341/1000000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (35729857/39250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (30599867711/31400000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (114092658251537/157000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (19708487391/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (814056264341/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .six 0 3 1 4 5 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .six 0 7 2 3 5 9

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .six 1 4 2 3 5 7

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 2 5 1 3 4 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 4 7 1 2 3 5

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 7 9 0 1 3 5

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (0,1,3,7)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (0,2,3,7)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (2,3,4,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (2,4,5,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (2,5,7,9)

def clause12 : Clause := [(relation12.index facts true).getD []]

def terms13 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation17 : Relation := .fan (0,2,8) 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (0,2,9) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (0,3,5) 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (1,3,4) 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (2,4,5) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (2,4,9) 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .fan (2,5,8) 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .fan (2,5,9) 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (3,4,7) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 1 7 2 4 5 9

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 2 5 0 3 4 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 3 5 1 2 4 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (0,2,4,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,4,5,7)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,3,5,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 0 7 1 3 5 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 2 4 0 3 5 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 3 5 0 2 4 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (0,3,4,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,3,5,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,2,3) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   clause13_holds S hs,
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[55, 19, 48, 30, 7],⟨areaIndex (2,3,8),true,(25703/250000)⟩⟩, .regular ⟨.polynomial 1,[41, 21, 36, 27, 4],⟨areaIndex (1,5,7),true,(93731/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[36, 51, 0, 53, 35, 52, 13],⟨areaIndex (4,5,7),true,(95871/1000000)⟩⟩, .regular ⟨.polynomial 3,[33, 46, 21, 57, 32, 48, 4],⟨areaIndex (0,3,7),true,(21781/200000)⟩⟩,
   .regular ⟨.polynomial 4,[34, 37, 24, 45, 30, 40, 9],⟨areaIndex (2,3,7),true,(33019/250000)⟩⟩, .regular ⟨.polynomial 5,[41, 31, 27, 45, 38, 35, 7],⟨areaIndex (1,3,7),true,(33019/250000)⟩⟩,
   .regular ⟨.polynomial 6,[48, 3, 36, 39, 46, 28, 12],⟨areaIndex (2,4,7),true,(100391/1000000)⟩⟩, .regular ⟨.polynomial 7,[42, 50, 57, 38, 64, 24, 18],⟨areaIndex (5,7,9),true,(60891/500000)⟩⟩,
   .regular ⟨.polynomial 8,[64, 4, 2],⟨areaIndex (0,1,3),true,(333981/1000000)⟩⟩, .regular ⟨.polynomial 9,[63, 5, 4],⟨areaIndex (0,2,3),true,(333981/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[9, 38, 31],⟨areaIndex (2,3,4),true,(72203/250000)⟩⟩, .regular ⟨.polynomial 11,[4, 37, 8],⟨areaIndex (2,4,5),true,(144631/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(144631/500000)⟩, ⟨areaIndex (2,3,4),true,(72203/250000)⟩, ⟨areaIndex (0,2,3),true,(333981/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(333981/1000000)⟩, ⟨areaIndex (5,7,9),true,(60891/500000)⟩, ⟨areaIndex (2,4,7),true,(100391/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(33019/250000)⟩, ⟨areaIndex (2,3,7),true,(33019/250000)⟩, ⟨areaIndex (0,3,7),true,(21781/200000)⟩,
   ⟨areaIndex (4,5,7),true,(95871/1000000)⟩, ⟨areaIndex (1,5,7),true,(93731/1000000)⟩, ⟨areaIndex (2,3,8),true,(25703/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[38, 36, 4],⟨areaIndex (2,5,9),true,(153891/500000)⟩⟩, .regular ⟨.polynomial 13,[36],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 13,[44],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 14,[4],⟨areaIndex (2,4,5),false,(177797/250000)⟩⟩,
   .regular ⟨.polynomial 14,[4],⟨areaIndex (2,3,4),false,(355369/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[27, 50, 63, 73, 70, 55, 45],⟨areaIndex (2,7,8),true,(57471/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[28, 51, 64, 74, 70, 55, 45],⟨areaIndex (2,7,9),true,(34221/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[27, 0, 62, 73, 69, 49, 37],⟨areaIndex (3,5,7),true,(83653/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[28, 1, 63, 74, 68, 19, 36],⟨areaIndex (3,7,8),true,(47157/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[29, 2, 64, 75, 68, 9, 36],⟨areaIndex (4,5,7),true,(5769/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[30, 3, 65, 76, 66, 47, 34],⟨areaIndex (5,7,8),true,(4717/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[30, 42, 67, 71, 13, 53],⟨areaIndex (2,3,8),true,(108621/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(108621/1000000)⟩, ⟨areaIndex (5,7,8),true,(4717/40000)⟩, ⟨areaIndex (4,5,7),true,(5769/40000)⟩,
   ⟨areaIndex (3,7,8),true,(47157/500000)⟩, ⟨areaIndex (3,5,7),true,(83653/250000)⟩, ⟨areaIndex (2,7,9),true,(34221/250000)⟩,
   ⟨areaIndex (2,7,8),true,(57471/500000)⟩, ⟨areaIndex (2,3,4),false,(355369/500000)⟩, ⟨areaIndex (2,4,5),false,(177797/250000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,5,9),true,(153891/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[31, 43, 68, 72, 76, 53, 11],⟨areaIndex (2,8,9),true,(33837/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[30, 3, 23, 58, 67, 14, 55],⟨areaIndex (2,3,7),true,(8861/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[9, 47, 54, 2, 65, 20, 59],⟨areaIndex (1,7,8),true,(98113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[13, 7, 53, 1, 85, 18, 84],⟨areaIndex (0,1,7),true,(117709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[14, 8, 54, 2, 11, 13],⟨areaIndex (3,4,7),false,(27939/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[15, 9, 55, 3, 15],⟨areaIndex (3,5,7),false,(31839/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[16, 49, 55, 6, 16],⟨areaIndex (2,5,8),false,(705379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[0, 8, 13, 57, 60, 49, 47],⟨areaIndex (3,7,9),true,(30827/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 46, 11, 53, 82, 79, 77],⟨areaIndex (0,5,8),true,(30989/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[3, 10, 12, 52, 68, 27],⟨areaIndex (1,3,8),true,(61039/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[34, 46, 50, 53, 30, 79, 77],⟨areaIndex (0,7,8),true,(2963/31250)⟩⟩, .regular ⟨.polynomial 15,[8, 14],⟨areaIndex (1,3,5),true,(699277/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(699277/1000000)⟩, ⟨areaIndex (0,7,8),true,(2963/31250)⟩, ⟨areaIndex (1,3,8),true,(61039/500000)⟩,
   ⟨areaIndex (0,5,8),true,(30989/250000)⟩, ⟨areaIndex (3,7,9),true,(30827/250000)⟩, ⟨areaIndex (2,5,8),false,(705379/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(31839/50000)⟩, ⟨areaIndex (3,4,7),false,(27939/50000)⟩, ⟨areaIndex (0,1,7),true,(117709/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(98113/1000000)⟩, ⟨areaIndex (2,3,7),true,(8861/50000)⟩, ⟨areaIndex (2,8,9),true,(33837/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 16,[18, 15],⟨areaIndex (2,3,5),true,(358053/500000)⟩⟩, .regular ⟨.polynomial 17,[91, 2, 19],⟨areaIndex (0,2,8),true,(151379/500000)⟩⟩,
   .regular ⟨.polynomial 18,[92, 81, 19],⟨areaIndex (0,2,9),true,(80721/250000)⟩⟩, .regular ⟨.polynomial 19,[87, 6, 58],⟨areaIndex (0,3,5),true,(77489/250000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 72, 61],⟨areaIndex (1,3,4),true,(154039/500000)⟩⟩, .regular ⟨.polynomial 21,[34, 67, 19],⟨areaIndex (2,4,5),true,(21101/62500)⟩⟩,
   .regular ⟨.polynomial 22,[70, 17, 55],⟨areaIndex (2,4,9),true,(80337/250000)⟩⟩, .regular ⟨.polynomial 23,[69, 25, 20],⟨areaIndex (2,5,8),true,(325867/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[70, 25, 36],⟨areaIndex (2,5,9),true,(175833/500000)⟩⟩, .regular ⟨.polynomial 25,[66, 24, 59],⟨areaIndex (3,4,7),true,(140157/500000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 25, 20, 65, 16],⟨areaIndex (2,3,8),true,(26389/200000)⟩⟩, .regular ⟨.polynomial 27,[104, 10, 7, 87, 53],⟨areaIndex (0,2,5),true,(96371/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(96371/1000000)⟩, ⟨areaIndex (2,3,8),true,(26389/200000)⟩, ⟨areaIndex (3,4,7),true,(140157/500000)⟩,
   ⟨areaIndex (2,5,9),true,(175833/500000)⟩, ⟨areaIndex (2,5,8),true,(325867/1000000)⟩, ⟨areaIndex (2,4,9),true,(80337/250000)⟩,
   ⟨areaIndex (2,4,5),true,(21101/62500)⟩, ⟨areaIndex (1,3,4),true,(154039/500000)⟩, ⟨areaIndex (0,3,5),true,(77489/250000)⟩,
   ⟨areaIndex (0,2,9),true,(80721/250000)⟩, ⟨areaIndex (0,2,8),true,(151379/500000)⟩, ⟨areaIndex (2,3,5),true,(358053/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 1,[88, 28, 12, 74, 34],⟨areaIndex (1,5,7),true,(10601/100000)⟩⟩, .regular ⟨.polynomial 3,[12, 92, 67, 103, 78, 94, 50],⟨areaIndex (0,3,7),true,(111163/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[65, 89, 5, 83, 7, 1, 34],⟨areaIndex (1,7,9),true,(13037/100000)⟩⟩, .regular ⟨.polynomial 29,[102, 77, 5, 3, 1, 9, 37],⟨areaIndex (0,4,7),true,(9977/100000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 78, 6, 92, 85, 15, 36],⟨areaIndex (1,3,7),true,(34117/200000)⟩⟩, .regular ⟨.polynomial 30,[94, 33, 86, 16, 92, 76, 59],⟨areaIndex (2,4,7),true,(107421/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[18, 97, 14, 3, 111, 22, 65],⟨areaIndex (5,7,9),true,(143613/1000000)⟩⟩, .regular ⟨.polynomial 8,[27, 5, 2],⟨areaIndex (0,1,3),true,(399457/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[110, 4, 2],⟨areaIndex (0,2,4),true,(300191/1000000)⟩⟩, .regular ⟨.polynomial 32,[90, 8, 35],⟨areaIndex (1,4,5),true,(68647/200000)⟩⟩,
   .regular ⟨.polynomial 10,[11, 86, 79],⟨areaIndex (2,3,4),true,(63589/200000)⟩⟩, .regular ⟨.polynomial 33,[45, 12, 78],⟨areaIndex (2,5,8),false,(136411/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(136411/200000)⟩, ⟨areaIndex (2,3,4),true,(63589/200000)⟩, ⟨areaIndex (1,4,5),true,(68647/200000)⟩,
   ⟨areaIndex (0,2,4),true,(300191/1000000)⟩, ⟨areaIndex (0,1,3),true,(399457/1000000)⟩, ⟨areaIndex (5,7,9),true,(143613/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(107421/1000000)⟩, ⟨areaIndex (1,3,7),true,(34117/200000)⟩, ⟨areaIndex (0,4,7),true,(9977/100000)⟩,
   ⟨areaIndex (1,7,9),true,(13037/100000)⟩, ⟨areaIndex (0,3,7),true,(111163/1000000)⟩, ⟨areaIndex (1,5,7),true,(10601/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 11,[6, 86, 38],⟨areaIndex (2,4,5),true,(172323/500000)⟩⟩, .regular ⟨.polynomial 13,[24],⟨areaIndex (3,4,5),false,(141947/500000)⟩⟩,
   .regular ⟨.polynomial 14,[3],⟨areaIndex (2,4,5),false,(136411/200000)⟩⟩, .regular ⟨.polynomial 14,[2],⟨areaIndex (2,3,4),false,(327677/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[74, 97, 12, 36, 26, 102, 92],⟨areaIndex (2,7,8),true,(23549/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[75, 98, 13, 37, 26, 102, 22],⟨areaIndex (2,7,9),true,(77107/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[75, 15, 109, 38, 113, 8, 81],⟨areaIndex (4,5,7),true,(155151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[75, 1, 110, 121, 27, 30, 85],⟨areaIndex (3,5,7),true,(344453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[76, 2, 111, 122, 116, 21, 84],⟨areaIndex (3,7,8),true,(49109/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[77, 3, 112, 123, 36, 25, 81],⟨areaIndex (5,7,8),true,(32771/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[75, 3, 21, 103, 112, 11, 33],⟨areaIndex (2,3,7),true,(92891/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[7, 92, 99, 24, 110, 18, 104],⟨areaIndex (1,7,8),true,(104009/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(104009/1000000)⟩, ⟨areaIndex (2,3,7),true,(92891/500000)⟩, ⟨areaIndex (5,7,8),true,(32771/250000)⟩,
   ⟨areaIndex (3,7,8),true,(49109/500000)⟩, ⟨areaIndex (3,5,7),true,(344453/1000000)⟩, ⟨areaIndex (4,5,7),true,(155151/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(77107/500000)⟩, ⟨areaIndex (2,7,8),true,(23549/200000)⟩, ⟨areaIndex (2,3,4),false,(327677/500000)⟩,
   ⟨areaIndex (2,4,5),false,(136411/200000)⟩, ⟨areaIndex (3,4,5),false,(141947/500000)⟩, ⟨areaIndex (2,4,5),true,(172323/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[58, 4, 98, 1, 130, 16, 129],⟨areaIndex (0,1,7),true,(62211/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 6, 99, 19, 9, 11],⟨areaIndex (3,4,7),false,(126873/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[11, 7, 100, 20, 60, 97],⟨areaIndex (3,5,7),false,(627799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[15, 5, 10, 101, 104, 93, 91],⟨areaIndex (3,7,9),true,(125109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 90, 7, 97, 36, 123, 121],⟨areaIndex (0,5,8),true,(66379/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 91, 8, 98, 106, 34, 11],⟨areaIndex (2,8,9),true,(148411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[3, 8, 9, 97, 42, 25],⟨areaIndex (1,3,8),true,(13467/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[79, 91, 95, 98, 29, 124, 122],⟨areaIndex (0,7,8),true,(47537/500000)⟩⟩,
   .regular ⟨.polynomial 15,[8, 11],⟨areaIndex (1,3,5),true,(709077/1000000)⟩⟩, .regular ⟨.polynomial 16,[16, 12],⟨areaIndex (2,3,5),true,(722813/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[136, 2, 17],⟨areaIndex (0,2,8),true,(305819/1000000)⟩⟩, .regular ⟨.polynomial 18,[137, 126, 17],⟨areaIndex (0,2,9),true,(170107/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(170107/500000)⟩, ⟨areaIndex (0,2,8),true,(305819/1000000)⟩, ⟨areaIndex (2,3,5),true,(722813/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(709077/1000000)⟩, ⟨areaIndex (0,7,8),true,(47537/500000)⟩, ⟨areaIndex (1,3,8),true,(13467/100000)⟩,
   ⟨areaIndex (2,8,9),true,(148411/1000000)⟩, ⟨areaIndex (0,5,8),true,(66379/500000)⟩, ⟨areaIndex (3,7,9),true,(125109/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(627799/1000000)⟩, ⟨areaIndex (3,4,7),false,(126873/250000)⟩, ⟨areaIndex (0,1,7),true,(62211/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 19,[132, 7, 103],⟨areaIndex (0,3,5),true,(159379/500000)⟩⟩, .regular ⟨.polynomial 20,[6, 117, 106],⟨areaIndex (1,3,4),true,(32067/100000)⟩⟩,
   .regular ⟨.polynomial 21,[32, 112, 19],⟨areaIndex (2,4,5),true,(88893/250000)⟩⟩, .regular ⟨.polynomial 22,[115, 9, 100],⟨areaIndex (2,4,9),true,(334411/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[114, 23, 18],⟨areaIndex (2,5,8),true,(341829/1000000)⟩⟩, .regular ⟨.polynomial 24,[115, 23, 34],⟨areaIndex (2,5,9),true,(390827/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[111, 21, 104],⟨areaIndex (3,4,7),true,(142109/500000)⟩⟩, .regular ⟨.polynomial 34,[133, 109, 10, 120, 77],⟨areaIndex (1,3,9),true,(101313/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[10, 23, 21, 111, 17],⟨areaIndex (2,3,8),true,(140603/1000000)⟩⟩, .regular ⟨.polynomial 27,[150, 11, 8, 133, 99],⟨areaIndex (0,2,5),true,(97827/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[134, 26, 13, 120, 80],⟨areaIndex (1,5,7),true,(13503/125000)⟩⟩, .regular ⟨.polynomial 35,[14, 138, 113, 22, 3, 140, 99],⟨areaIndex (0,3,7),true,(56479/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(56479/500000)⟩, ⟨areaIndex (1,5,7),true,(13503/125000)⟩, ⟨areaIndex (0,2,5),true,(97827/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(140603/1000000)⟩, ⟨areaIndex (1,3,9),true,(101313/1000000)⟩, ⟨areaIndex (3,4,7),true,(142109/500000)⟩,
   ⟨areaIndex (2,5,9),true,(390827/1000000)⟩, ⟨areaIndex (2,5,8),true,(341829/1000000)⟩, ⟨areaIndex (2,4,9),true,(334411/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(88893/250000)⟩, ⟨areaIndex (1,3,4),true,(32067/100000)⟩, ⟨areaIndex (0,3,5),true,(159379/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 28,[111, 135, 6, 129, 8, 1, 33],⟨areaIndex (1,7,9),true,(18037/125000)⟩⟩, .regular ⟨.polynomial 36,[12, 125, 116, 40, 145, 10, 33],⟨areaIndex (0,5,8),true,(34573/250000)⟩⟩,
   .regular ⟨.polynomial 29,[149, 124, 7, 4, 2, 11, 84],⟨areaIndex (0,4,7),true,(20709/200000)⟩⟩, .regular ⟨.polynomial 5,[13, 125, 8, 139, 132, 17, 36],⟨areaIndex (1,3,7),true,(36207/200000)⟩⟩,
   .regular ⟨.polynomial 37,[43, 119, 128, 15, 17, 123, 86],⟨areaIndex (0,4,8),true,(94821/1000000)⟩⟩, .regular ⟨.polynomial 6,[143, 34, 19, 134, 141, 10, 107],⟨areaIndex (2,4,7),true,(21831/200000)⟩⟩,
   .regular ⟨.polynomial 7,[21, 145, 17, 5, 159, 26, 113],⟨areaIndex (5,7,9),true,(151801/1000000)⟩⟩, .regular ⟨.polynomial 8,[30, 7, 3],⟨areaIndex (0,1,3),true,(83683/200000)⟩⟩,
   .regular ⟨.polynomial 31,[158, 5, 2],⟨areaIndex (0,2,4),true,(3057/10000)⟩⟩, .regular ⟨.polynomial 38,[153, 4, 126],⟨areaIndex (0,3,4),true,(280821/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[154, 8, 125],⟨areaIndex (0,3,5),true,(81073/250000)⟩⟩, .regular ⟨.polynomial 32,[140, 12, 40],⟨areaIndex (1,4,5),true,(14247/40000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(14247/40000)⟩, ⟨areaIndex (0,3,5),true,(81073/250000)⟩, ⟨areaIndex (0,3,4),true,(280821/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(3057/10000)⟩, ⟨areaIndex (0,1,3),true,(83683/200000)⟩, ⟨areaIndex (5,7,9),true,(151801/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(21831/200000)⟩, ⟨areaIndex (0,4,8),true,(94821/1000000)⟩, ⟨areaIndex (1,3,7),true,(36207/200000)⟩,
   ⟨areaIndex (0,4,7),true,(20709/200000)⟩, ⟨areaIndex (0,5,8),true,(34573/250000)⟩, ⟨areaIndex (1,7,9),true,(18037/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 10,[15, 136, 129],⟨areaIndex (2,3,4),true,(326603/1000000)⟩⟩, .regular ⟨.polynomial 33,[95, 16, 128],⟨areaIndex (2,5,8),false,(673397/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[8, 136, 43],⟨areaIndex (2,4,5),true,(178653/500000)⟩⟩, .regular ⟨.polynomial 13,[29],⟨areaIndex (3,4,5),false,(277187/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[3],⟨areaIndex (2,4,5),false,(673397/1000000)⟩⟩, .regular ⟨.polynomial 14,[2],⟨areaIndex (2,3,4),false,(321347/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[124, 147, 15, 41, 30, 151, 26],⟨areaIndex (2,7,9),true,(32053/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[124, 18, 158, 42, 162, 7, 130],⟨areaIndex (4,5,7),true,(6341/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[124, 1, 159, 170, 9, 34, 134],⟨areaIndex (3,5,7),true,(87233/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[125, 2, 160, 171, 165, 24, 133],⟨areaIndex (3,7,8),true,(99379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[126, 3, 161, 172, 20, 29, 130],⟨areaIndex (5,7,8),true,(136803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[125, 2, 24, 19, 125],⟨areaIndex (1,5,7),false,(115051/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(115051/250000)⟩, ⟨areaIndex (5,7,8),true,(136803/1000000)⟩, ⟨areaIndex (3,7,8),true,(99379/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(87233/250000)⟩, ⟨areaIndex (4,5,7),true,(6341/40000)⟩, ⟨areaIndex (2,7,9),true,(32053/200000)⟩,
   ⟨areaIndex (2,3,4),false,(321347/500000)⟩, ⟨areaIndex (2,4,5),false,(673397/1000000)⟩, ⟨areaIndex (3,4,5),false,(277187/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(178653/500000)⟩, ⟨areaIndex (2,5,8),false,(673397/1000000)⟩, ⟨areaIndex (2,3,4),true,(326603/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[125, 4, 25, 153, 162, 11, 38],⟨areaIndex (2,3,7),true,(37613/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[126, 5, 26, 154, 159, 149, 32],⟨areaIndex (2,7,8),true,(119249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[8, 143, 150, 29, 161, 22, 155],⟨areaIndex (1,7,8),true,(52869/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[109, 6, 149, 2, 181, 19, 180],⟨areaIndex (0,1,7),true,(63183/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 8, 150, 22, 10, 12],⟨areaIndex (3,4,7),false,(15459/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[12, 9, 151, 23, 111, 148],⟨areaIndex (3,5,7),false,(310937/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[16, 7, 4, 152, 155, 144, 142],⟨areaIndex (3,7,9),true,(125937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 141, 9, 148, 156, 39, 12],⟨areaIndex (2,8,9),true,(154143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[2, 9, 10, 147, 47, 28],⟨areaIndex (1,3,8),true,(140387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[3, 10, 11, 148, 135, 9],⟨areaIndex (1,5,8),false,(752681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[130, 142, 146, 149, 34, 175, 173],⟨areaIndex (0,7,8),true,(95279/1000000)⟩⟩, .regular ⟨.polynomial 15,[8, 13],⟨areaIndex (1,3,5),true,(711967/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(711967/1000000)⟩, ⟨areaIndex (0,7,8),true,(95279/1000000)⟩, ⟨areaIndex (1,5,8),false,(752681/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(140387/1000000)⟩, ⟨areaIndex (2,8,9),true,(154143/1000000)⟩, ⟨areaIndex (3,7,9),true,(125937/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(310937/500000)⟩, ⟨areaIndex (3,4,7),false,(15459/31250)⟩, ⟨areaIndex (0,1,7),true,(63183/500000)⟩,
   ⟨areaIndex (1,7,8),true,(52869/500000)⟩, ⟨areaIndex (2,7,8),true,(119249/1000000)⟩, ⟨areaIndex (2,3,7),true,(37613/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 16,[10, 14],⟨areaIndex (2,3,5),true,(362739/500000)⟩⟩, .regular ⟨.polynomial 17,[187, 2, 11],⟨areaIndex (0,2,8),true,(38441/125000)⟩⟩,
   .regular ⟨.polynomial 18,[188, 177, 19],⟨areaIndex (0,2,9),true,(69253/200000)⟩⟩, .regular ⟨.polynomial 20,[6, 167, 156],⟨areaIndex (1,3,4),true,(326387/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[34, 162, 20],⟨areaIndex (2,4,5),true,(9017/25000)⟩⟩, .regular ⟨.polynomial 22,[165, 9, 150],⟨areaIndex (2,4,9),true,(340143/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[164, 16, 19],⟨areaIndex (2,5,8),true,(87263/250000)⟩⟩, .regular ⟨.polynomial 24,[165, 24, 36],⟨areaIndex (2,5,9),true,(202533/500000)⟩⟩,
   .regular ⟨.polynomial 25,[161, 22, 154],⟨areaIndex (3,4,7),true,(285379/1000000)⟩⟩, .regular ⟨.polynomial 34,[183, 159, 9, 170, 127],⟨areaIndex (1,3,9),true,(101609/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 24, 21, 161, 16],⟨areaIndex (2,3,8),true,(7203/50000)⟩⟩, .regular ⟨.polynomial 27,[200, 10, 36, 183, 149],⟨areaIndex (0,2,5),true,(98597/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(98597/1000000)⟩, ⟨areaIndex (2,3,8),true,(7203/50000)⟩, ⟨areaIndex (1,3,9),true,(101609/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(285379/1000000)⟩, ⟨areaIndex (2,5,9),true,(202533/500000)⟩, ⟨areaIndex (2,5,8),true,(87263/250000)⟩,
   ⟨areaIndex (2,4,9),true,(340143/1000000)⟩, ⟨areaIndex (2,4,5),true,(9017/25000)⟩, ⟨areaIndex (1,3,4),true,(326387/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(69253/200000)⟩, ⟨areaIndex (0,2,8),true,(38441/125000)⟩, ⟨areaIndex (2,3,5),true,(362739/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 1,[184, 27, 12, 170, 130],⟨areaIndex (1,5,7),true,(5439/50000)⟩⟩, .regular ⟨.polynomial 35,[13, 188, 163, 21, 3, 190, 149],⟨areaIndex (0,3,7),true,(113819/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[161, 185, 6, 179, 8, 1, 33],⟨areaIndex (1,7,9),true,(149419/1000000)⟩⟩, .regular ⟨.polynomial 36,[40, 175, 166, 42, 195, 10, 33],⟨areaIndex (0,5,8),true,(143353/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[42, 174, 7, 4, 2, 11, 134],⟨areaIndex (0,4,7),true,(52539/500000)⟩⟩, .regular ⟨.polynomial 5,[13, 175, 8, 189, 182, 16, 36],⟨areaIndex (1,3,7),true,(184681/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[45, 169, 178, 43, 16, 173, 136],⟨areaIndex (0,4,8),true,(96129/1000000)⟩⟩, .regular ⟨.polynomial 6,[193, 35, 18, 184, 191, 10, 157],⟨areaIndex (2,4,7),true,(13729/125000)⟩⟩,
   .regular ⟨.polynomial 7,[20, 195, 45, 5, 209, 25, 163],⟨areaIndex (5,7,9),true,(155247/1000000)⟩⟩, .regular ⟨.polynomial 8,[29, 7, 3],⟨areaIndex (0,1,3),true,(212433/500000)⟩⟩,
   .regular ⟨.polynomial 31,[208, 5, 2],⟨areaIndex (0,2,4),true,(30791/100000)⟩⟩, .regular ⟨.polynomial 38,[203, 4, 176],⟨areaIndex (0,3,4),true,(282129/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(282129/1000000)⟩, ⟨areaIndex (0,2,4),true,(30791/100000)⟩, ⟨areaIndex (0,1,3),true,(212433/500000)⟩,
   ⟨areaIndex (5,7,9),true,(155247/1000000)⟩, ⟨areaIndex (2,4,7),true,(13729/125000)⟩, ⟨areaIndex (0,4,8),true,(96129/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(184681/1000000)⟩, ⟨areaIndex (0,4,7),true,(52539/500000)⟩, ⟨areaIndex (0,5,8),true,(143353/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(149419/1000000)⟩, ⟨areaIndex (0,3,7),true,(113819/1000000)⟩, ⟨areaIndex (1,5,7),true,(5439/50000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 39,[204, 8, 175],⟨areaIndex (0,3,5),true,(329353/1000000)⟩⟩, .regular ⟨.polynomial 32,[190, 12, 41],⟨areaIndex (1,4,5),true,(72061/200000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 186, 179],⟨areaIndex (2,3,4),true,(16503/50000)⟩⟩, .regular ⟨.polynomial 33,[145, 16, 178],⟨areaIndex (2,5,8),false,(33497/50000)⟩⟩,
   .regular ⟨.polynomial 11,[8, 186, 44],⟨areaIndex (2,4,5),true,(361357/1000000)⟩⟩, .regular ⟨.polynomial 13,[28],⟨areaIndex (3,4,5),false,(137261/500000)⟩⟩,
   .regular ⟨.polynomial 14,[3],⟨areaIndex (2,4,5),false,(33497/50000)⟩⟩, .regular ⟨.polynomial 14,[2],⟨areaIndex (2,3,4),false,(638643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[174, 197, 15, 40, 29, 201, 26],⟨areaIndex (2,7,9),true,(162493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[174, 18, 208, 41, 212, 7, 180],⟨areaIndex (4,5,7),true,(159551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[174, 1, 209, 220, 9, 33, 184],⟨areaIndex (3,5,7),true,(17531/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[175, 2, 210, 221, 215, 24, 183],⟨areaIndex (3,7,8),true,(49921/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(49921/500000)⟩, ⟨areaIndex (3,5,7),true,(17531/50000)⟩, ⟨areaIndex (4,5,7),true,(159551/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(162493/1000000)⟩, ⟨areaIndex (2,3,4),false,(638643/1000000)⟩, ⟨areaIndex (2,4,5),false,(33497/50000)⟩,
   ⟨areaIndex (3,4,5),false,(137261/500000)⟩, ⟨areaIndex (2,4,5),true,(361357/1000000)⟩, ⟨areaIndex (2,5,8),false,(33497/50000)⟩,
   ⟨areaIndex (2,3,4),true,(16503/50000)⟩, ⟨areaIndex (1,4,5),true,(72061/200000)⟩, ⟨areaIndex (0,3,5),true,(329353/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[176, 3, 211, 222, 20, 29, 180],⟨areaIndex (5,7,8),true,(69551/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[175, 2, 24, 19, 175],⟨areaIndex (1,5,7),false,(45487/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[175, 4, 25, 203, 208, 198, 31],⟨areaIndex (2,7,8),true,(120011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[41, 2, 48, 26, 213, 38, 28],⟨areaIndex (2,3,7),true,(189231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[8, 193, 200, 29, 211, 22, 205],⟨areaIndex (1,7,8),true,(2127/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[159, 6, 199, 1, 231, 19, 230],⟨areaIndex (0,1,7),true,(31757/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 8, 200, 22, 10, 12],⟨areaIndex (3,4,7),false,(490293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[12, 9, 201, 23, 161, 198],⟨areaIndex (3,5,7),false,(309743/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[16, 7, 5, 202, 205, 194, 192],⟨areaIndex (3,7,9),true,(126319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 191, 9, 198, 206, 39, 12],⟨areaIndex (2,8,9),true,(156509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[2, 9, 10, 197, 46, 28],⟨areaIndex (1,3,8),true,(17809/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[3, 10, 11, 198, 185, 9],⟨areaIndex (1,5,8),false,(46889/62500)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(46889/62500)⟩, ⟨areaIndex (1,3,8),true,(17809/125000)⟩, ⟨areaIndex (2,8,9),true,(156509/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(126319/1000000)⟩, ⟨areaIndex (3,5,7),false,(309743/500000)⟩, ⟨areaIndex (3,4,7),false,(490293/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(31757/250000)⟩, ⟨areaIndex (1,7,8),true,(2127/20000)⟩, ⟨areaIndex (2,3,7),true,(189231/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(120011/1000000)⟩, ⟨areaIndex (1,5,7),false,(45487/100000)⟩, ⟨areaIndex (5,7,8),true,(69551/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[180, 192, 196, 199, 34, 225, 223],⟨areaIndex (0,7,8),true,(47689/500000)⟩⟩, .regular ⟨.polynomial 15,[8, 13],⟨areaIndex (1,3,5),true,(356521/500000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 14],⟨areaIndex (2,3,5),true,(726703/1000000)⟩⟩, .regular ⟨.polynomial 17,[237, 2, 12],⟨areaIndex (0,2,8),true,(308389/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[238, 227, 19],⟨areaIndex (0,2,9),true,(348493/1000000)⟩⟩, .regular ⟨.polynomial 20,[6, 217, 206],⟨areaIndex (1,3,4),true,(41059/125000)⟩⟩,
   .regular ⟨.polynomial 21,[34, 212, 20],⟨areaIndex (2,4,5),true,(362383/1000000)⟩⟩, .regular ⟨.polynomial 22,[215, 9, 200],⟨areaIndex (2,4,9),true,(342509/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[214, 17, 19],⟨areaIndex (2,5,8),true,(352113/1000000)⟩⟩, .regular ⟨.polynomial 24,[215, 24, 36],⟨areaIndex (2,5,9),true,(20537/50000)⟩⟩,
   .regular ⟨.polynomial 25,[211, 22, 204],⟨areaIndex (3,4,7),true,(142921/500000)⟩⟩, .regular ⟨.polynomial 34,[233, 209, 9, 220, 177],⟨areaIndex (1,3,9),true,(101719/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(101719/1000000)⟩, ⟨areaIndex (3,4,7),true,(142921/500000)⟩, ⟨areaIndex (2,5,9),true,(20537/50000)⟩,
   ⟨areaIndex (2,5,8),true,(352113/1000000)⟩, ⟨areaIndex (2,4,9),true,(342509/1000000)⟩, ⟨areaIndex (2,4,5),true,(362383/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(41059/125000)⟩, ⟨areaIndex (0,2,9),true,(348493/1000000)⟩, ⟨areaIndex (0,2,8),true,(308389/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(726703/1000000)⟩, ⟨areaIndex (1,3,5),true,(356521/500000)⟩, ⟨areaIndex (0,7,8),true,(47689/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 26,[9, 24, 20, 211, 16],⟨areaIndex (2,3,8),true,(14553/100000)⟩⟩, .regular ⟨.polynomial 27,[250, 10, 36, 233, 199],⟨areaIndex (0,2,5),true,(24797/250000)⟩⟩,
   .regular ⟨.polynomial 1,[234, 27, 12, 220, 180],⟨areaIndex (1,5,7),true,(109063/1000000)⟩⟩, .regular ⟨.polynomial 35,[13, 238, 213, 21, 3, 240, 199],⟨areaIndex (0,3,7),true,(114121/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[211, 235, 6, 229, 8, 1, 33],⟨areaIndex (1,7,9),true,(151507/1000000)⟩⟩, .regular ⟨.polynomial 36,[40, 225, 216, 42, 245, 10, 33],⟨areaIndex (0,5,8),true,(145569/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[42, 224, 7, 4, 2, 11, 184],⟨areaIndex (0,4,7),true,(105783/1000000)⟩⟩, .regular ⟨.polynomial 5,[13, 225, 8, 239, 232, 16, 36],⟨areaIndex (1,3,7),true,(186157/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[45, 219, 228, 43, 16, 223, 186],⟨areaIndex (0,4,8),true,(96963/1000000)⟩⟩, .regular ⟨.polynomial 6,[243, 35, 18, 234, 241, 10, 207],⟨areaIndex (2,4,7),true,(110087/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[20, 245, 45, 5, 259, 25, 213],⟨areaIndex (5,7,9),true,(157187/1000000)⟩⟩, .regular ⟨.polynomial 8,[29, 7, 3],⟨areaIndex (0,1,3),true,(213653/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(213653/500000)⟩, ⟨areaIndex (5,7,9),true,(157187/1000000)⟩, ⟨areaIndex (2,4,7),true,(110087/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(96963/1000000)⟩, ⟨areaIndex (1,3,7),true,(186157/1000000)⟩, ⟨areaIndex (0,4,7),true,(105783/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(145569/1000000)⟩, ⟨areaIndex (1,7,9),true,(151507/1000000)⟩, ⟨areaIndex (0,3,7),true,(114121/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(109063/1000000)⟩, ⟨areaIndex (0,2,5),true,(24797/250000)⟩, ⟨areaIndex (2,3,8),true,(14553/100000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 31,[258, 5, 2],⟨areaIndex (0,2,4),true,(30887/100000)⟩⟩, .regular ⟨.polynomial 38,[253, 4, 226],⟨areaIndex (0,3,4),true,(282963/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[254, 8, 225],⟨areaIndex (0,3,5),true,(331569/1000000)⟩⟩, .regular ⟨.polynomial 32,[240, 12, 41],⟨areaIndex (1,4,5),true,(180807/500000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 236, 229],⟨areaIndex (2,3,4),true,(33153/100000)⟩⟩, .regular ⟨.polynomial 33,[195, 16, 228],⟨areaIndex (2,5,8),false,(66847/100000)⟩⟩,
   .regular ⟨.polynomial 11,[8, 236, 44],⟨areaIndex (2,4,5),true,(181319/500000)⟩⟩, .regular ⟨.polynomial 13,[28],⟨areaIndex (3,4,5),false,(273297/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[3],⟨areaIndex (2,4,5),false,(66847/100000)⟩⟩, .regular ⟨.polynomial 14,[2],⟨areaIndex (2,3,4),false,(318681/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[224, 247, 15, 40, 29, 251, 26],⟨areaIndex (2,7,9),true,(10209/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[224, 18, 258, 41, 262, 7, 230],⟨areaIndex (4,5,7),true,(9993/62500)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(9993/62500)⟩, ⟨areaIndex (2,7,9),true,(10209/62500)⟩, ⟨areaIndex (2,3,4),false,(318681/500000)⟩,
   ⟨areaIndex (2,4,5),false,(66847/100000)⟩, ⟨areaIndex (3,4,5),false,(273297/1000000)⟩, ⟨areaIndex (2,4,5),true,(181319/500000)⟩,
   ⟨areaIndex (2,5,8),false,(66847/100000)⟩, ⟨areaIndex (2,3,4),true,(33153/100000)⟩, ⟨areaIndex (1,4,5),true,(180807/500000)⟩,
   ⟨areaIndex (0,3,5),true,(331569/1000000)⟩, ⟨areaIndex (0,3,4),true,(282963/1000000)⟩, ⟨areaIndex (0,2,4),true,(30887/100000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[224, 1, 259, 270, 9, 33, 234],⟨areaIndex (3,5,7),true,(351367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[225, 2, 260, 271, 265, 24, 233],⟨areaIndex (3,7,8),true,(100039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[226, 3, 261, 272, 20, 29, 230],⟨areaIndex (5,7,8),true,(28019/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[225, 2, 24, 19, 225],⟨areaIndex (1,5,7),false,(452647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[225, 4, 25, 253, 258, 248, 31],⟨areaIndex (2,7,8),true,(60167/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[41, 2, 48, 26, 263, 38, 28],⟨areaIndex (2,3,7),true,(47617/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[8, 243, 250, 29, 261, 22, 255],⟨areaIndex (1,7,8),true,(3331/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[209, 6, 249, 1, 281, 19, 280],⟨areaIndex (0,1,7),true,(63639/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 8, 250, 22, 10, 12],⟨areaIndex (3,4,7),false,(244367/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[12, 9, 251, 23, 211, 248],⟨areaIndex (3,5,7),false,(154627/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[16, 7, 5, 252, 255, 244, 242],⟨areaIndex (3,7,9),true,(63241/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 241, 9, 248, 256, 39, 12],⟨areaIndex (2,8,9),true,(157457/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(157457/1000000)⟩, ⟨areaIndex (3,7,9),true,(63241/500000)⟩, ⟨areaIndex (3,5,7),false,(154627/250000)⟩,
   ⟨areaIndex (3,4,7),false,(244367/500000)⟩, ⟨areaIndex (0,1,7),true,(63639/500000)⟩, ⟨areaIndex (1,7,8),true,(3331/31250)⟩,
   ⟨areaIndex (2,3,7),true,(47617/250000)⟩, ⟨areaIndex (2,7,8),true,(60167/500000)⟩, ⟨areaIndex (1,5,7),false,(452647/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(28019/200000)⟩, ⟨areaIndex (3,7,8),true,(100039/1000000)⟩, ⟨areaIndex (3,5,7),true,(351367/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[2, 9, 10, 247, 46, 28],⟨areaIndex (1,3,8),true,(3583/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[3, 10, 11, 248, 235, 9],⟨areaIndex (1,5,8),false,(149839/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[230, 242, 246, 249, 34, 275, 273],⟨areaIndex (0,7,8),true,(23853/250000)⟩⟩, .regular ⟨.polynomial 15,[8, 13],⟨areaIndex (1,3,5),true,(713481/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 14],⟨areaIndex (2,3,5),true,(727223/1000000)⟩⟩, .regular ⟨.polynomial 17,[287, 2, 12],⟨areaIndex (0,2,8),true,(154373/500000)⟩⟩,
   .regular ⟨.polynomial 18,[288, 277, 19],⟨areaIndex (0,2,9),true,(10917/31250)⟩⟩, .regular ⟨.polynomial 20,[6, 267, 256],⟨areaIndex (1,3,4),true,(8233/25000)⟩⟩,
   .regular ⟨.polynomial 21,[34, 262, 20],⟨areaIndex (2,4,5),true,(14519/40000)⟩⟩, .regular ⟨.polynomial 22,[265, 9, 250],⟨areaIndex (2,4,9),true,(343457/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[264, 17, 19],⟨areaIndex (2,5,8),true,(353429/1000000)⟩⟩, .regular ⟨.polynomial 24,[265, 24, 36],⟨areaIndex (2,5,9),true,(413531/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(413531/1000000)⟩, ⟨areaIndex (2,5,8),true,(353429/1000000)⟩, ⟨areaIndex (2,4,9),true,(343457/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(14519/40000)⟩, ⟨areaIndex (1,3,4),true,(8233/25000)⟩, ⟨areaIndex (0,2,9),true,(10917/31250)⟩,
   ⟨areaIndex (0,2,8),true,(154373/500000)⟩, ⟨areaIndex (2,3,5),true,(727223/1000000)⟩, ⟨areaIndex (1,3,5),true,(713481/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(23853/250000)⟩, ⟨areaIndex (1,5,8),false,(149839/200000)⟩, ⟨areaIndex (1,3,8),true,(3583/25000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 25,[261, 22, 254],⟨areaIndex (3,4,7),true,(286039/1000000)⟩⟩, .regular ⟨.polynomial 34,[283, 259, 9, 270, 227],⟨areaIndex (1,3,9),true,(25441/250000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 24, 20, 261, 16],⟨areaIndex (2,3,8),true,(146261/1000000)⟩⟩, .regular ⟨.polynomial 27,[300, 10, 36, 283, 249],⟨areaIndex (0,2,5),true,(19889/200000)⟩⟩,
   .regular ⟨.polynomial 1,[284, 27, 12, 270, 230],⟨areaIndex (1,5,7),true,(21837/200000)⟩⟩, .regular ⟨.polynomial 35,[13, 288, 263, 21, 3, 290, 249],⟨areaIndex (0,3,7),true,(114239/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[261, 285, 6, 279, 8, 1, 33],⟨areaIndex (1,7,9),true,(76223/500000)⟩⟩, .regular ⟨.polynomial 36,[40, 275, 266, 42, 295, 10, 33],⟨areaIndex (0,5,8),true,(36603/250000)⟩⟩,
   .regular ⟨.polynomial 29,[42, 274, 7, 4, 2, 11, 234],⟨areaIndex (0,4,7),true,(106093/1000000)⟩⟩, .regular ⟨.polynomial 5,[13, 275, 8, 289, 282, 16, 36],⟨areaIndex (1,3,7),true,(5837/31250)⟩⟩,
   .regular ⟨.polynomial 37,[45, 269, 278, 43, 16, 273, 236],⟨areaIndex (0,4,8),true,(3893/40000)⟩⟩, .regular ⟨.polynomial 6,[293, 35, 18, 284, 291, 10, 257],⟨areaIndex (2,4,7),true,(55093/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(55093/500000)⟩, ⟨areaIndex (0,4,8),true,(3893/40000)⟩, ⟨areaIndex (1,3,7),true,(5837/31250)⟩,
   ⟨areaIndex (0,4,7),true,(106093/1000000)⟩, ⟨areaIndex (0,5,8),true,(36603/250000)⟩, ⟨areaIndex (1,7,9),true,(76223/500000)⟩,
   ⟨areaIndex (0,3,7),true,(114239/1000000)⟩, ⟨areaIndex (1,5,7),true,(21837/200000)⟩, ⟨areaIndex (0,2,5),true,(19889/200000)⟩,
   ⟨areaIndex (2,3,8),true,(146261/1000000)⟩, ⟨areaIndex (1,3,9),true,(25441/250000)⟩, ⟨areaIndex (3,4,7),true,(286039/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 7,[20, 295, 45, 5, 309, 25, 263],⟨areaIndex (5,7,9),true,(158051/1000000)⟩⟩, .regular ⟨.polynomial 8,[29, 7, 3],⟨areaIndex (0,1,3),true,(428301/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[308, 5, 2],⟨areaIndex (0,2,4),true,(309279/1000000)⟩⟩, .regular ⟨.polynomial 38,[303, 4, 276],⟨areaIndex (0,3,4),true,(11333/40000)⟩⟩,
   .regular ⟨.polynomial 39,[304, 8, 275],⟨areaIndex (0,3,5),true,(83103/250000)⟩⟩, .regular ⟨.polynomial 32,[290, 12, 41],⟨areaIndex (1,4,5),true,(362073/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 286, 279],⟨areaIndex (2,3,4),true,(332261/1000000)⟩⟩, .regular ⟨.polynomial 33,[245, 16, 278],⟨areaIndex (2,5,8),false,(667739/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[8, 286, 44],⟨areaIndex (2,4,5),true,(181537/500000)⟩⟩, .regular ⟨.polynomial 13,[28],⟨areaIndex (3,4,5),false,(272777/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[3],⟨areaIndex (2,4,5),false,(667739/1000000)⟩⟩, .regular ⟨.polynomial 14,[2],⟨areaIndex (2,3,4),false,(318463/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(318463/500000)⟩, ⟨areaIndex (2,4,5),false,(667739/1000000)⟩, ⟨areaIndex (3,4,5),false,(272777/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(181537/500000)⟩, ⟨areaIndex (2,5,8),false,(667739/1000000)⟩, ⟨areaIndex (2,3,4),true,(332261/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(362073/1000000)⟩, ⟨areaIndex (0,3,5),true,(83103/250000)⟩, ⟨areaIndex (0,3,4),true,(11333/40000)⟩,
   ⟨areaIndex (0,2,4),true,(309279/1000000)⟩, ⟨areaIndex (0,1,3),true,(428301/1000000)⟩, ⟨areaIndex (5,7,9),true,(158051/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[274, 297, 15, 40, 29, 301, 26],⟨areaIndex (2,7,9),true,(163677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[274, 18, 308, 41, 312, 7, 280],⟨areaIndex (4,5,7),true,(160011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[274, 1, 309, 320, 9, 33, 284],⟨areaIndex (3,5,7),true,(351661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[275, 2, 310, 321, 315, 24, 283],⟨areaIndex (3,7,8),true,(100137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[276, 3, 311, 322, 20, 29, 280],⟨areaIndex (5,7,8),true,(28099/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[275, 2, 24, 19, 275],⟨areaIndex (1,5,7),false,(225863/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[275, 4, 25, 303, 308, 298, 31],⟨areaIndex (2,7,8),true,(120473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[41, 2, 48, 26, 313, 38, 28],⟨areaIndex (2,3,7),true,(47749/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[8, 293, 300, 29, 311, 22, 305],⟨areaIndex (1,7,8),true,(106693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[259, 6, 299, 1, 331, 19, 330],⟨areaIndex (0,1,7),true,(6369/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 8, 300, 22, 10, 12],⟨areaIndex (3,4,7),false,(7627/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[12, 9, 301, 23, 261, 298],⟨areaIndex (3,5,7),false,(618057/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(618057/1000000)⟩, ⟨areaIndex (3,4,7),false,(7627/15625)⟩, ⟨areaIndex (0,1,7),true,(6369/50000)⟩,
   ⟨areaIndex (1,7,8),true,(106693/1000000)⟩, ⟨areaIndex (2,3,7),true,(47749/250000)⟩, ⟨areaIndex (2,7,8),true,(120473/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(225863/500000)⟩, ⟨areaIndex (5,7,8),true,(28099/200000)⟩, ⟨areaIndex (3,7,8),true,(100137/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(351661/1000000)⟩, ⟨areaIndex (4,5,7),true,(160011/1000000)⟩, ⟨areaIndex (2,7,9),true,(163677/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[16, 7, 5, 302, 305, 294, 292],⟨areaIndex (3,7,9),true,(126557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 291, 9, 298, 306, 39, 12],⟨areaIndex (2,8,9),true,(31569/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[2, 9, 10, 297, 46, 28],⟨areaIndex (1,3,8),true,(143703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[3, 10, 11, 298, 285, 9],⟨areaIndex (1,5,8),false,(187181/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[280, 292, 296, 299, 34, 325, 323],⟨areaIndex (0,7,8),true,(47713/500000)⟩⟩, .regular ⟨.polynomial 15,[8, 13],⟨areaIndex (1,3,5),true,(8921/12500)⟩⟩,
   .regular ⟨.polynomial 16,[11, 14],⟨areaIndex (2,3,5),true,(36373/50000)⟩⟩, .regular ⟨.polynomial 17,[337, 2, 12],⟨areaIndex (0,2,8),true,(308899/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[338, 327, 19],⟨areaIndex (0,2,9),true,(349677/1000000)⟩⟩, .regular ⟨.polynomial 20,[6, 317, 306],⟨areaIndex (1,3,4),true,(329703/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[34, 312, 20],⟨areaIndex (2,4,5),true,(363197/1000000)⟩⟩, .regular ⟨.polynomial 22,[315, 9, 300],⟨areaIndex (2,4,9),true,(68769/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(68769/200000)⟩, ⟨areaIndex (2,4,5),true,(363197/1000000)⟩, ⟨areaIndex (1,3,4),true,(329703/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(349677/1000000)⟩, ⟨areaIndex (0,2,8),true,(308899/1000000)⟩, ⟨areaIndex (2,3,5),true,(36373/50000)⟩,
   ⟨areaIndex (1,3,5),true,(8921/12500)⟩, ⟨areaIndex (0,7,8),true,(47713/500000)⟩, ⟨areaIndex (1,5,8),false,(187181/250000)⟩,
   ⟨areaIndex (1,3,8),true,(143703/1000000)⟩, ⟨areaIndex (2,8,9),true,(31569/200000)⟩, ⟨areaIndex (3,7,9),true,(126557/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 23,[314, 17, 19],⟨areaIndex (2,5,8),true,(22123/62500)⟩⟩, .regular ⟨.polynomial 24,[315, 24, 36],⟨areaIndex (2,5,9),true,(51841/125000)⟩⟩,
   .regular ⟨.polynomial 25,[311, 22, 304],⟨areaIndex (3,4,7),true,(286137/1000000)⟩⟩, .regular ⟨.polynomial 34,[333, 309, 9, 320, 277],⟨areaIndex (1,3,9),true,(20357/200000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 24, 20, 311, 16],⟨areaIndex (2,3,8),true,(146601/1000000)⟩⟩, .regular ⟨.polynomial 27,[350, 10, 36, 333, 299],⟨areaIndex (0,2,5),true,(49773/500000)⟩⟩,
   .regular ⟨.polynomial 1,[334, 27, 12, 320, 280],⟨areaIndex (1,5,7),true,(21847/200000)⟩⟩, .regular ⟨.polynomial 35,[13, 338, 313, 21, 3, 340, 299],⟨areaIndex (0,3,7),true,(114289/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[311, 335, 6, 329, 8, 1, 33],⟨areaIndex (1,7,9),true,(152869/1000000)⟩⟩, .regular ⟨.polynomial 36,[40, 325, 316, 42, 345, 10, 33],⟨areaIndex (0,5,8),true,(146727/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[42, 324, 7, 4, 2, 11, 284],⟨areaIndex (0,4,7),true,(5311/50000)⟩⟩, .regular ⟨.polynomial 5,[13, 325, 8, 339, 332, 16, 36],⟨areaIndex (1,3,7),true,(187089/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(187089/1000000)⟩, ⟨areaIndex (0,4,7),true,(5311/50000)⟩, ⟨areaIndex (0,5,8),true,(146727/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(152869/1000000)⟩, ⟨areaIndex (0,3,7),true,(114289/1000000)⟩, ⟨areaIndex (1,5,7),true,(21847/200000)⟩,
   ⟨areaIndex (0,2,5),true,(49773/500000)⟩, ⟨areaIndex (2,3,8),true,(146601/1000000)⟩, ⟨areaIndex (1,3,9),true,(20357/200000)⟩,
   ⟨areaIndex (3,4,7),true,(286137/1000000)⟩, ⟨areaIndex (2,5,9),true,(51841/125000)⟩, ⟨areaIndex (2,5,8),true,(22123/62500)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 37,[45, 319, 328, 43, 16, 323, 286],⟨areaIndex (0,4,8),true,(97469/1000000)⟩⟩, .regular ⟨.polynomial 6,[343, 35, 18, 334, 341, 10, 307],⟨areaIndex (2,4,7),true,(110229/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[20, 345, 45, 5, 359, 25, 313],⟨areaIndex (5,7,9),true,(158413/1000000)⟩⟩, .regular ⟨.polynomial 8,[29, 7, 3],⟨areaIndex (0,1,3),true,(214379/500000)⟩⟩,
   .regular ⟨.polynomial 31,[358, 5, 2],⟨areaIndex (0,2,4),true,(309449/1000000)⟩⟩, .regular ⟨.polynomial 38,[353, 4, 326],⟨areaIndex (0,3,4),true,(283469/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[354, 8, 325],⟨areaIndex (0,3,5),true,(332727/1000000)⟩⟩, .regular ⟨.polynomial 32,[340, 12, 41],⟨areaIndex (1,4,5),true,(181123/500000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 336, 329],⟨areaIndex (2,3,4),true,(332601/1000000)⟩⟩, .regular ⟨.polynomial 33,[295, 16, 328],⟨areaIndex (2,5,8),false,(667399/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[8, 336, 44],⟨areaIndex (2,4,5),true,(9081/25000)⟩⟩, .regular ⟨.polynomial 13,[28],⟨areaIndex (3,4,5),false,(13627/50000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(13627/50000)⟩, ⟨areaIndex (2,4,5),true,(9081/25000)⟩, ⟨areaIndex (2,5,8),false,(667399/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(332601/1000000)⟩, ⟨areaIndex (1,4,5),true,(181123/500000)⟩, ⟨areaIndex (0,3,5),true,(332727/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(283469/1000000)⟩, ⟨areaIndex (0,2,4),true,(309449/1000000)⟩, ⟨areaIndex (0,1,3),true,(214379/500000)⟩,
   ⟨areaIndex (5,7,9),true,(158413/1000000)⟩, ⟨areaIndex (2,4,7),true,(110229/1000000)⟩, ⟨areaIndex (0,4,8),true,(97469/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 14,[3],⟨areaIndex (2,4,5),false,(667399/1000000)⟩⟩, .regular ⟨.polynomial 14,[2],⟨areaIndex (2,3,4),false,(15919/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[324, 347, 15, 40, 29, 351, 26],⟨areaIndex (2,7,9),true,(163811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[324, 18, 358, 41, 362, 7, 330],⟨areaIndex (4,5,7),true,(160059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[324, 1, 359, 370, 9, 33, 334],⟨areaIndex (3,5,7),true,(351777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[325, 2, 360, 371, 365, 24, 333],⟨areaIndex (3,7,8),true,(50091/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[326, 3, 361, 372, 20, 29, 330],⟨areaIndex (5,7,8),true,(35163/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[325, 2, 24, 19, 325],⟨areaIndex (1,5,7),false,(90261/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[325, 4, 25, 353, 358, 348, 31],⟨areaIndex (2,7,8),true,(12053/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[41, 2, 48, 26, 363, 38, 28],⟨areaIndex (2,3,7),true,(19123/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[8, 343, 350, 29, 361, 22, 355],⟨areaIndex (1,7,8),true,(106741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[309, 6, 349, 1, 381, 19, 380],⟨areaIndex (0,1,7),true,(127427/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(127427/1000000)⟩, ⟨areaIndex (1,7,8),true,(106741/1000000)⟩, ⟨areaIndex (2,3,7),true,(19123/100000)⟩,
   ⟨areaIndex (2,7,8),true,(12053/100000)⟩, ⟨areaIndex (1,5,7),false,(90261/200000)⟩, ⟨areaIndex (5,7,8),true,(35163/250000)⟩,
   ⟨areaIndex (3,7,8),true,(50091/500000)⟩, ⟨areaIndex (3,5,7),true,(351777/1000000)⟩, ⟨areaIndex (4,5,7),true,(160059/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(163811/1000000)⟩, ⟨areaIndex (2,3,4),false,(15919/25000)⟩, ⟨areaIndex (2,4,5),false,(667399/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 8, 350, 22, 10, 12],⟨areaIndex (3,4,7),false,(3903/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[12, 9, 351, 23, 311, 348],⟨areaIndex (3,5,7),false,(154463/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[16, 7, 5, 352, 355, 344, 342],⟨areaIndex (3,7,9),true,(12659/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 341, 9, 348, 356, 39, 12],⟨areaIndex (2,8,9),true,(158007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[2, 9, 10, 347, 46, 28],⟨areaIndex (1,3,8),true,(143881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[3, 10, 11, 348, 335, 9],⟨areaIndex (1,5,8),false,(187127/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[330, 342, 346, 349, 34, 375, 373],⟨areaIndex (0,7,8),true,(95431/1000000)⟩⟩, .regular ⟨.polynomial 15,[8, 13],⟨areaIndex (1,3,5),true,(713773/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 14],⟨areaIndex (2,3,5),true,(363781/500000)⟩⟩, .regular ⟨.polynomial 17,[387, 2, 12],⟨areaIndex (0,2,8),true,(308961/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[388, 377, 19],⟨areaIndex (0,2,9),true,(349811/1000000)⟩⟩, .regular ⟨.polynomial 20,[6, 367, 356],⟨areaIndex (1,3,4),true,(329881/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(329881/1000000)⟩, ⟨areaIndex (0,2,9),true,(349811/1000000)⟩, ⟨areaIndex (0,2,8),true,(308961/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(363781/500000)⟩, ⟨areaIndex (1,3,5),true,(713773/1000000)⟩, ⟨areaIndex (0,7,8),true,(95431/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(187127/250000)⟩, ⟨areaIndex (1,3,8),true,(143881/1000000)⟩, ⟨areaIndex (2,8,9),true,(158007/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(12659/100000)⟩, ⟨areaIndex (3,5,7),false,(154463/250000)⟩, ⟨areaIndex (3,4,7),false,(3903/8000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 21,[34, 362, 20],⟨areaIndex (2,4,5),true,(45411/125000)⟩⟩, .regular ⟨.polynomial 22,[365, 9, 350],⟨areaIndex (2,4,9),true,(344007/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[364, 17, 19],⟨areaIndex (2,5,8),true,(177091/500000)⟩⟩, .regular ⟨.polynomial 24,[365, 24, 36],⟨areaIndex (2,5,9),true,(51903/125000)⟩⟩,
   .regular ⟨.polynomial 25,[361, 22, 354],⟨areaIndex (3,4,7),true,(143091/500000)⟩⟩, .regular ⟨.polynomial 34,[383, 359, 9, 370, 327],⟨areaIndex (1,3,9),true,(50897/500000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 24, 20, 361, 16],⟨areaIndex (2,3,8),true,(29351/200000)⟩⟩, .regular ⟨.polynomial 27,[400, 10, 36, 383, 349],⟨areaIndex (0,2,5),true,(19917/200000)⟩⟩,
   .regular ⟨.polynomial 1,[384, 27, 12, 370, 330],⟨areaIndex (1,5,7),true,(109257/1000000)⟩⟩, .regular ⟨.polynomial 35,[13, 388, 363, 21, 3, 390, 349],⟨areaIndex (0,3,7),true,(14289/125000)⟩⟩,
   .regular ⟨.polynomial 28,[361, 385, 6, 379, 8, 1, 33],⟨areaIndex (1,7,9),true,(153053/1000000)⟩⟩, .regular ⟨.polynomial 36,[40, 375, 366, 42, 395, 10, 33],⟨areaIndex (0,5,8),true,(146849/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(146849/1000000)⟩, ⟨areaIndex (1,7,9),true,(153053/1000000)⟩, ⟨areaIndex (0,3,7),true,(14289/125000)⟩,
   ⟨areaIndex (1,5,7),true,(109257/1000000)⟩, ⟨areaIndex (0,2,5),true,(19917/200000)⟩, ⟨areaIndex (2,3,8),true,(29351/200000)⟩,
   ⟨areaIndex (1,3,9),true,(50897/500000)⟩, ⟨areaIndex (3,4,7),true,(143091/500000)⟩, ⟨areaIndex (2,5,9),true,(51903/125000)⟩,
   ⟨areaIndex (2,5,8),true,(177091/500000)⟩, ⟨areaIndex (2,4,9),true,(344007/1000000)⟩, ⟨areaIndex (2,4,5),true,(45411/125000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 29,[42, 374, 7, 4, 2, 11, 334],⟨areaIndex (0,4,7),true,(106273/1000000)⟩⟩, .regular ⟨.polynomial 5,[13, 375, 8, 389, 382, 16, 36],⟨areaIndex (1,3,7),true,(18723/100000)⟩⟩,
   .regular ⟨.polynomial 37,[45, 369, 378, 43, 16, 373, 336],⟨areaIndex (0,4,8),true,(3901/40000)⟩⟩, .regular ⟨.polynomial 6,[393, 35, 18, 384, 391, 10, 357],⟨areaIndex (2,4,7),true,(110247/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[20, 395, 45, 5, 409, 25, 363],⟨areaIndex (5,7,9),true,(79281/500000)⟩⟩, .regular ⟨.polynomial 8,[29, 7, 3],⟨areaIndex (0,1,3),true,(428969/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[408, 5, 2],⟨areaIndex (0,2,4),true,(3869/12500)⟩⟩, .regular ⟨.polynomial 38,[403, 4, 376],⟨areaIndex (0,3,4),true,(11341/40000)⟩⟩,
   .regular ⟨.polynomial 39,[404, 8, 375],⟨areaIndex (0,3,5),true,(332849/1000000)⟩⟩, .regular ⟨.polynomial 32,[390, 12, 41],⟨areaIndex (1,4,5),true,(90579/250000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 386, 379],⟨areaIndex (2,3,4),true,(66551/200000)⟩⟩, .regular ⟨.polynomial 11,[7, 385, 43],⟨areaIndex (2,4,5),true,(181653/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(181653/500000)⟩, ⟨areaIndex (2,3,4),true,(66551/200000)⟩, ⟨areaIndex (1,4,5),true,(90579/250000)⟩,
   ⟨areaIndex (0,3,5),true,(332849/1000000)⟩, ⟨areaIndex (0,3,4),true,(11341/40000)⟩, ⟨areaIndex (0,2,4),true,(3869/12500)⟩,
   ⟨areaIndex (0,1,3),true,(428969/1000000)⟩, ⟨areaIndex (5,7,9),true,(79281/500000)⟩, ⟨areaIndex (2,4,7),true,(110247/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(3901/40000)⟩, ⟨areaIndex (1,3,7),true,(18723/100000)⟩, ⟨areaIndex (0,4,7),true,(106273/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 13,[27],⟨areaIndex (3,4,5),false,(136219/500000)⟩⟩, .regular ⟨.polynomial 14,[2],⟨areaIndex (2,4,5),false,(133449/200000)⟩⟩,
   .regular ⟨.polynomial 14,[2],⟨areaIndex (2,3,4),false,(318347/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[373, 396, 14, 39, 28, 400, 25],⟨areaIndex (2,7,9),true,(40967/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[373, 17, 407, 40, 411, 6, 379],⟨areaIndex (4,5,7),true,(2001/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[373, 1, 408, 419, 8, 32, 383],⟨areaIndex (3,5,7),true,(21989/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[374, 2, 409, 420, 414, 23, 382],⟨areaIndex (3,7,8),true,(100203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[375, 3, 410, 421, 19, 28, 379],⟨areaIndex (5,7,8),true,(70357/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[374, 2, 23, 18, 374],⟨areaIndex (1,5,7),false,(451117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[374, 4, 24, 402, 407, 397, 30],⟨areaIndex (2,7,8),true,(15069/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[40, 2, 47, 25, 412, 37, 27],⟨areaIndex (2,3,7),true,(95669/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[8, 392, 399, 28, 410, 21, 404],⟨areaIndex (1,7,8),true,(106763/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(106763/1000000)⟩, ⟨areaIndex (2,3,7),true,(95669/500000)⟩, ⟨areaIndex (2,7,8),true,(15069/125000)⟩,
   ⟨areaIndex (1,5,7),false,(451117/1000000)⟩, ⟨areaIndex (5,7,8),true,(70357/500000)⟩, ⟨areaIndex (3,7,8),true,(100203/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(21989/62500)⟩, ⟨areaIndex (4,5,7),true,(2001/12500)⟩, ⟨areaIndex (2,7,9),true,(40967/250000)⟩,
   ⟨areaIndex (2,3,4),false,(318347/500000)⟩, ⟨areaIndex (2,4,5),false,(133449/200000)⟩, ⟨areaIndex (3,4,5),false,(136219/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[358, 6, 398, 1, 430, 18, 429],⟨areaIndex (0,1,7),true,(15931/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 8, 399, 21, 10, 12],⟨areaIndex (3,4,7),false,(60971/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[12, 9, 400, 22, 360, 397],⟨areaIndex (3,5,7),false,(3861/6250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[1, 389, 8, 396, 404, 37, 11],⟨areaIndex (2,8,9),true,(39519/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[1, 8, 9, 395, 382, 7],⟨areaIndex (1,5,8),false,(74841/100000)⟩⟩, .regular ⟨.polynomial 15,[5, 10],⟨areaIndex (1,3,5),true,(89227/125000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 11],⟨areaIndex (2,3,5),true,(145521/200000)⟩⟩, .regular ⟨.polynomial 18,[433, 422, 15],⟨areaIndex (0,2,9),true,(87467/250000)⟩⟩,
   .regular ⟨.polynomial 21,[28, 406, 15],⟨areaIndex (2,4,5),true,(363327/1000000)⟩⟩, .regular ⟨.polynomial 22,[409, 5, 394],⟨areaIndex (2,4,9),true,(86019/250000)⟩⟩,
   .regular ⟨.polynomial 23,[408, 12, 14],⟨areaIndex (2,5,8),true,(177133/500000)⟩⟩, .regular ⟨.polynomial 24,[409, 19, 30],⟨areaIndex (2,5,9),true,(41543/100000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(41543/100000)⟩, ⟨areaIndex (2,5,8),true,(177133/500000)⟩, ⟨areaIndex (2,4,9),true,(86019/250000)⟩,
   ⟨areaIndex (2,4,5),true,(363327/1000000)⟩, ⟨areaIndex (0,2,9),true,(87467/250000)⟩, ⟨areaIndex (2,3,5),true,(145521/200000)⟩,
   ⟨areaIndex (1,3,5),true,(89227/125000)⟩, ⟨areaIndex (1,5,8),false,(74841/100000)⟩, ⟨areaIndex (2,8,9),true,(39519/250000)⟩,
   ⟨areaIndex (3,5,7),false,(3861/6250)⟩, ⟨areaIndex (3,4,7),false,(60971/125000)⟩, ⟨areaIndex (0,1,7),true,(15931/125000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 25,[405, 17, 398],⟨areaIndex (3,4,7),true,(286203/1000000)⟩⟩, .regular ⟨.polynomial 34,[427, 403, 7, 414, 371],⟨areaIndex (1,3,9),true,(101799/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 19, 15, 405, 11],⟨areaIndex (2,3,8),true,(5873/40000)⟩⟩, .regular ⟨.polynomial 27,[444, 8, 30, 427, 393],⟨areaIndex (0,2,5),true,(99601/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[428, 22, 10, 414, 374],⟨areaIndex (1,5,7),true,(54633/500000)⟩⟩, .regular ⟨.polynomial 35,[11, 432, 407, 16, 3, 434, 393],⟨areaIndex (0,3,7),true,(114323/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[405, 429, 6, 423, 8, 1, 28],⟨areaIndex (1,7,9),true,(153133/1000000)⟩⟩, .regular ⟨.polynomial 36,[34, 419, 410, 36, 439, 10, 28],⟨areaIndex (0,5,8),true,(146899/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[36, 418, 7, 4, 2, 11, 378],⟨areaIndex (0,4,7),true,(13287/125000)⟩⟩, .regular ⟨.polynomial 6,[435, 28, 14, 426, 433, 8, 399],⟨areaIndex (2,4,7),true,(22051/200000)⟩⟩,
   .regular ⟨.polynomial 31,[448, 1, 0],⟨areaIndex (0,2,4),true,(309551/1000000)⟩⟩, .regular ⟨.polynomial 39,[443, 3, 414],⟨areaIndex (0,3,5),true,(332899/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(332899/1000000)⟩, ⟨areaIndex (0,2,4),true,(309551/1000000)⟩, ⟨areaIndex (2,4,7),true,(22051/200000)⟩,
   ⟨areaIndex (0,4,7),true,(13287/125000)⟩, ⟨areaIndex (0,5,8),true,(146899/1000000)⟩, ⟨areaIndex (1,7,9),true,(153133/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(114323/1000000)⟩, ⟨areaIndex (1,5,7),true,(54633/500000)⟩, ⟨areaIndex (0,2,5),true,(99601/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(5873/40000)⟩, ⟨areaIndex (1,3,9),true,(101799/1000000)⟩, ⟨areaIndex (3,4,7),true,(286203/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 32,[429, 7, 31],⟨areaIndex (1,4,5),true,(181173/500000)⟩⟩, .regular ⟨.polynomial 11,[3, 423, 32],⟨areaIndex (2,4,5),true,(72667/200000)⟩⟩,
   .regular ⟨.polynomial 14,[0],⟨areaIndex (2,3,4),false,(127333/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[409, 432, 6, 26, 19, 436, 17],⟨areaIndex (2,7,9),true,(163893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[409, 9, 443, 27, 447, 3, 415],⟨areaIndex (4,5,7),true,(160089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[409, 1, 444, 455, 9, 18, 413],⟨areaIndex (5,7,8),true,(140739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[25, 0, 30, 13, 444, 23, 15],⟨areaIndex (2,3,7),true,(95693/500000)⟩⟩, .regular ⟨.polynomial 40,[457, 13, 0],⟨areaIndex (0,2,3),true,(398709/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[10, 430, 3],⟨areaIndex (2,4,5),true,(22709/62500)⟩⟩, .regular ⟨.polynomial 41,[1, 423, 9, 434, 391],⟨areaIndex (0,3,9),true,(156779/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 434, 425, 11, 454, 1, 7],⟨areaIndex (0,5,8),true,(3673/25000)⟩⟩, .regular ⟨.polynomial 39,[455, 0, 426],⟨areaIndex (0,3,5),true,(8323/25000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(8323/25000)⟩, ⟨areaIndex (0,5,8),true,(3673/25000)⟩, ⟨areaIndex (0,3,9),true,(156779/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(22709/62500)⟩, ⟨areaIndex (0,2,3),true,(398709/1000000)⟩, ⟨areaIndex (2,3,7),true,(95693/500000)⟩,
   ⟨areaIndex (5,7,8),true,(140739/1000000)⟩, ⟨areaIndex (4,5,7),true,(160089/1000000)⟩, ⟨areaIndex (2,7,9),true,(163893/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(127333/200000)⟩, ⟨areaIndex (2,4,5),true,(72667/200000)⟩, ⟨areaIndex (1,4,5),true,(181173/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(8323/25000)⟩, ⟨areaIndex (0,3,9),true,(156779/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩]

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
  have hsub : exported.all (state33.contains) = true := by decide +kernel
  intro e he
  exact hb34 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmppppmStage0
