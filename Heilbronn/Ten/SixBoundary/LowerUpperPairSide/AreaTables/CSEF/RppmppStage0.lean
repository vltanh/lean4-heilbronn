module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rppmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RppmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(344603/500000)), ((105659/1000000),(299233/1000000)), ((93/250),(881867/1000000)), ((415943/1000000),(907/1000)), ((105659/1000000),(299233/1000000)), ((86121/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((153741/500000),(907/1000)), ((119811/1000000),(667053/1000000)), ((121787/500000),(893993/1000000)), ((120971/1000000),(907/1000)), ((557493/1000000),(1)), ((119813/1000000),(119149/157000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,4,8) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (3,5,7) true,
   Bracket.fact (3,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,3,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(286891177123/500000000000)⟩, ⟨areaIndex (2,5,9),false,(35729857/39250000)⟩, ⟨areaIndex (2,4,9),false,(130330263809/157000000000)⟩,
   ⟨areaIndex (2,3,4),false,(869571287/1000000000)⟩, ⟨areaIndex (1,4,9),false,(894341/1000000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(48513/62500)⟩, ⟨areaIndex (0,4,9),false,(440094394341/500000000000)⟩, ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(406030518913/500000000000)⟩, ⟨areaIndex (0,1,4),false,(299233/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(347/500)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(213108822877/500000000000)⟩,
   ⟨areaIndex (1,3,4),true,(700767/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,4),true,(94218092377/500000000000)⟩, ⟨areaIndex (0,2,3),true,(28746513/125000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(105659/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(37775002747/250000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (286891177123/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (130330263809/157000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (869571287/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (894341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (894341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (48513/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (440094394341/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (212224997253/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (406030518913/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (299233/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (213108822877/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (700767/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (94218092377/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (28746513/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (37775002747/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,4,7,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,4,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,0,2,7,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨4,1,2,7,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨4,1,7,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨4,2,7,8,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 3 1 4 7 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 3 1 4 7 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 3 2 4 7 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 2 4 0 3 7 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 7 0 1 3 4

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 2 7 1 3 4 5

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 8 0 1 3 4

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 2 8 0 4 7 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 2 8 1 4 7 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 4 9 0 1 3 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 4 9 0 2 3 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 7 8 0 2 3 4

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 7 8 1 2 4 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,1,3,4)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (0,7,8,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (2,3,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (2,4,8,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation39 : Relation := .fan (0,8,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (3,4,7) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (4,7,9) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨4,0,1,2,3⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨7,2,4,8,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 0 3 2 4 7 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 0 8 1 2 4 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (0,1,4,9)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (0,4,8,9)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (2,7,8,9)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (3,4,7,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (4,7,8,9)

def clause54 : Clause := [(relation54.index facts false).getD []]

def terms55 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation56 : Relation := .fan (1,4,9) 7

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .fan (2,8,9) 7

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .fan (3,4,5) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨4,0,3,8,9⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨7,1,2,4,9⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 0 4 3 5 8 9

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 4 7 0 1 2 9

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 7 8 0 2 4 9

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (1,2,4,7)

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (1,4,7,9)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (2,4,7,9)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (3,4,5,8)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (4,5,8,9)

def clause70 : Clause := [(relation70.index facts false).getD []]

def terms71 : SignedPoly := [((1),[(0,1,9),(0,1,7)]), ((-1023/1000),[(0,1,9)]), ((-1023/1000),[(1,7,9)])]

def clause71 : Clause := [(terms71.index facts).getD []]

theorem clause71_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause71).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms71 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 9) (c := 3) (d := 7) (e := 0) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms71,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation72 : Relation := .fan (0,3,4) 7

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .fan (4,5,9) 8

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨4,0,1,2,9⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .plucker ⟨4,0,1,5,9⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .plucker ⟨7,0,2,4,9⟩

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 0 7 1 2 4 9

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .six 1 9 2 3 4 5

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .six 2 3 0 4 5 9

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .six 3 7 0 1 2 4

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .six 7 9 0 1 2 4

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .affine (0,2,4,7)

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .affine (1,7,8,9)

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .affine (2,3,4,7)

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .fan (0,4,9) 7

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .fan (1,3,4) 7

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .fan (1,8,9) 7

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .fan (2,3,8) 7

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .plucker ⟨1,0,4,5,9⟩

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .plucker ⟨7,0,1,2,8⟩

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .plucker ⟨7,0,1,4,9⟩

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .plucker ⟨7,0,2,3,9⟩

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .plucker ⟨7,0,2,4,8⟩

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .plucker ⟨7,1,2,4,8⟩

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .plucker ⟨8,0,2,7,9⟩

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .plucker ⟨8,0,4,7,9⟩

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .plucker ⟨8,1,2,7,9⟩

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .plucker ⟨8,1,4,7,9⟩

def clause104 : Clause := [(relation104.index facts false).getD []]

def relation105 : Relation := .plucker ⟨8,2,4,7,9⟩

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .plucker ⟨9,0,1,2,7⟩

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .plucker ⟨9,0,2,3,7⟩

def clause108 : Clause := [(relation108.index facts false).getD []]

def relation109 : Relation := .plucker ⟨9,1,2,3,7⟩

def clause109 : Clause := [(relation109.index facts false).getD []]

def relation110 : Relation := .six 0 1 2 4 8 9

def clause110 : Clause := [(relation110.index facts true).getD []]

def relation111 : Relation := .six 0 1 2 7 8 9

def clause111 : Clause := [(relation111.index facts false).getD []]

def relation112 : Relation := .six 0 2 1 3 7 9

def clause112 : Clause := [(relation112.index facts false).getD []]

def relation113 : Relation := .six 0 2 1 4 7 8

def clause113 : Clause := [(relation113.index facts false).getD []]

def relation114 : Relation := .six 0 4 2 7 8 9

def clause114 : Clause := [(relation114.index facts true).getD []]

def relation115 : Relation := .six 1 4 2 7 8 9

def clause115 : Clause := [(relation115.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   clause55_holds S hs,
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   clause71_holds S hs,
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 45, 24],⟨areaIndex (0,3,8),false,(6629/10000)⟩⟩, .regular ⟨.polynomial 1,[3, 32, 28],⟨areaIndex (4,7,9),false,(64413/100000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 32, 16],⟨areaIndex (2,8,9),false,(64413/100000)⟩⟩, .regular ⟨.polynomial 3,[58, 39, 56, 43, 9],⟨areaIndex (0,1,9),true,(95809/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[59, 33, 53, 44, 13],⟨areaIndex (1,2,4),true,(118251/1000000)⟩⟩, .regular ⟨.polynomial 5,[35, 32, 34, 33, 2],⟨areaIndex (2,4,7),true,(113627/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[56, 31, 53, 40, 14],⟨areaIndex (2,3,7),true,(37903/250000)⟩⟩, .regular ⟨.polynomial 7,[57, 30, 55, 39, 10],⟨areaIndex (0,3,9),true,(49409/500000)⟩⟩,
   .regular ⟨.polynomial 8,[61, 34, 54, 47, 16],⟨areaIndex (1,4,5),true,(111497/1000000)⟩⟩, .regular ⟨.polynomial 9,[58, 35, 55, 43, 17],⟨areaIndex (2,4,5),true,(137961/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[59, 25, 54, 4, 12],⟨areaIndex (0,4,7),true,(6333/40000)⟩⟩, .regular ⟨.polynomial 11,[0, 25, 55, 27, 9],⟨areaIndex (0,4,8),true,(123059/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(123059/1000000)⟩, ⟨areaIndex (0,4,7),true,(6333/40000)⟩, ⟨areaIndex (2,4,5),true,(137961/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(111497/1000000)⟩, ⟨areaIndex (0,3,9),true,(49409/500000)⟩, ⟨areaIndex (2,3,7),true,(37903/250000)⟩,
   ⟨areaIndex (2,4,7),true,(113627/1000000)⟩, ⟨areaIndex (1,2,4),true,(118251/1000000)⟩, ⟨areaIndex (0,1,9),true,(95809/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(64413/100000)⟩, ⟨areaIndex (4,7,9),false,(64413/100000)⟩, ⟨areaIndex (0,3,8),false,(6629/10000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[7, 27, 48, 6, 14],⟨areaIndex (1,4,7),true,(134737/1000000)⟩⟩, .regular ⟨.polynomial 13,[0, 27, 49, 29, 11],⟨areaIndex (1,4,8),true,(119653/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 28, 43, 30, 12],⟨areaIndex (2,4,8),true,(23321/200000)⟩⟩, .regular ⟨.polynomial 15,[11, 44, 59, 55, 19],⟨areaIndex (0,2,9),true,(146513/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[32, 70, 51, 64, 2, 63, 15],⟨areaIndex (1,4,7),true,(135347/1000000)⟩⟩, .regular ⟨.polynomial 17,[0, 9, 32, 71, 53, 64, 25],⟨areaIndex (1,7,9),true,(70723/500000)⟩⟩,
   .regular ⟨.polynomial 18,[34, 68, 46, 66, 3, 65, 17],⟨areaIndex (2,4,7),true,(29197/200000)⟩⟩, .regular ⟨.polynomial 19,[66, 48, 38, 68, 11, 0, 22],⟨areaIndex (0,7,9),true,(22193/200000)⟩⟩,
   .regular ⟨.polynomial 20,[74, 1, 68, 62, 73, 13, 25],⟨areaIndex (0,2,7),true,(114743/1000000)⟩⟩, .regular ⟨.polynomial 21,[47, 63, 12, 14, 59, 2, 26],⟨areaIndex (2,5,7),true,(58743/500000)⟩⟩,
   .regular ⟨.polynomial 22,[76, 7, 70, 63, 75, 55, 27],⟨areaIndex (0,2,8),true,(124829/1000000)⟩⟩, .regular ⟨.polynomial 23,[38, 0, 3, 8, 67, 51, 20],⟨areaIndex (0,4,7),true,(43589/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(43589/250000)⟩, ⟨areaIndex (0,2,8),true,(124829/1000000)⟩, ⟨areaIndex (2,5,7),true,(58743/500000)⟩,
   ⟨areaIndex (0,2,7),true,(114743/1000000)⟩, ⟨areaIndex (0,7,9),true,(22193/200000)⟩, ⟨areaIndex (2,4,7),true,(29197/200000)⟩,
   ⟨areaIndex (1,7,9),true,(70723/500000)⟩, ⟨areaIndex (1,4,7),true,(135347/1000000)⟩, ⟨areaIndex (0,2,9),true,(146513/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(23321/200000)⟩, ⟨areaIndex (1,4,8),true,(119653/1000000)⟩, ⟨areaIndex (1,4,7),true,(134737/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[39, 65, 6, 9, 60, 52, 21],⟨areaIndex (1,4,7),true,(20761/125000)⟩⟩, .regular ⟨.polynomial 25,[79, 40, 72, 61, 76, 48, 32],⟨areaIndex (1,3,7),true,(131049/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[76, 41, 73, 55, 5, 49, 33],⟨areaIndex (2,3,7),true,(158347/1000000)⟩⟩, .regular ⟨.polynomial 27,[77, 43, 75, 55, 76, 47, 30],⟨areaIndex (0,7,8),true,(118971/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[23, 40, 64, 56, 68, 44, 30],⟨areaIndex (1,7,8),true,(20283/200000)⟩⟩, .regular ⟨.polynomial 29,[40, 77, 34],⟨areaIndex (0,1,3),false,(249787/500000)⟩⟩,
   .regular ⟨.polynomial 30,[2, 10, 42],⟨areaIndex (0,8,9),true,(40367/125000)⟩⟩, .regular ⟨.polynomial 31,[4, 59, 51],⟨areaIndex (2,3,8),true,(344347/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[17, 34, 46],⟨areaIndex (2,8,9),false,(24821/40000)⟩⟩, .regular ⟨.polynomial 33,[59],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 34,[68],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 34,[25],⟨areaIndex (2,3,4),false,(862039/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(862039/1000000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (2,8,9),false,(24821/40000)⟩, ⟨areaIndex (2,3,8),true,(344347/1000000)⟩, ⟨areaIndex (0,8,9),true,(40367/125000)⟩,
   ⟨areaIndex (0,1,3),false,(249787/500000)⟩, ⟨areaIndex (1,7,8),true,(20283/200000)⟩, ⟨areaIndex (0,7,8),true,(118971/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(158347/1000000)⟩, ⟨areaIndex (1,3,7),true,(131049/1000000)⟩, ⟨areaIndex (1,4,7),true,(20761/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[44, 61, 12, 83, 32, 73, 72],⟨areaIndex (1,7,9),true,(39941/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[44, 52, 17, 13, 92, 32, 77],⟨areaIndex (1,2,7),true,(96183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[45, 52, 7, 26, 93, 33, 78],⟨areaIndex (1,2,8),true,(12783/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[44, 64, 14, 13, 79, 71, 68],⟨areaIndex (2,7,9),true,(36213/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[4, 65, 21, 13, 95, 94, 93],⟨areaIndex (0,1,7),true,(26291/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[5, 66, 22, 14, 5],⟨areaIndex (3,4,7),false,(557707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,3, true⟩,[44, 57, 2, 23, 92, 50, 34],⟨areaIndex (0,3,7),false,(79909/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,4, false⟩,[45, 58, 3, 24, 45],⟨areaIndex (2,4,7),false,(74013/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[46, 59, 4, 25, 46],⟨areaIndex (4,7,9),false,(12577/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[46, 58, 5, 23, 13, 67, 63],⟨areaIndex (3,7,8),true,(59339/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[13, 58, 6, 74, 95, 34, 90],⟨areaIndex (0,4,7),true,(8737/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[14, 59, 7, 75, 42, 33, 83],⟨areaIndex (1,4,7),true,(204949/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(204949/1000000)⟩, ⟨areaIndex (0,4,7),true,(8737/40000)⟩, ⟨areaIndex (3,7,8),true,(59339/500000)⟩,
   ⟨areaIndex (4,7,9),false,(12577/25000)⟩, ⟨areaIndex (2,4,7),false,(74013/200000)⟩, ⟨areaIndex (0,3,7),false,(79909/250000)⟩,
   ⟨areaIndex (3,4,7),false,(557707/1000000)⟩, ⟨areaIndex (0,1,7),true,(26291/250000)⟩, ⟨areaIndex (2,7,9),true,(36213/200000)⟩,
   ⟨areaIndex (1,2,8),true,(12783/125000)⟩, ⟨areaIndex (1,2,7),true,(96183/1000000)⟩, ⟨areaIndex (1,7,9),true,(39941/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[48, 65, 70, 72, 67, 63, 61],⟨areaIndex (7,8,9),true,(123147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[7, 65, 3, 73, 103, 102, 8],⟨areaIndex (0,1,8),true,(112929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,3, true⟩,[5, 1, 64, 66, 58, 7, 42],⟨areaIndex (0,3,8),false,(71983/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[6, 2, 65, 67, 32, 80],⟨areaIndex (2,4,8),true,(1941/12500)⟩⟩,
   .regular ⟨.polynomial 35,[24, 68],⟨areaIndex (0,3,4),true,(718821/1000000)⟩⟩, .regular ⟨.polynomial 36,[25, 69],⟨areaIndex (0,4,9),true,(718821/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[25, 70],⟨areaIndex (1,3,4),true,(140253/200000)⟩⟩, .regular ⟨.polynomial 38,[26, 71],⟨areaIndex (1,4,9),true,(140253/200000)⟩⟩,
   .regular ⟨.polynomial 39,[28, 36, 7],⟨areaIndex (0,8,9),true,(353083/1000000)⟩⟩, .regular ⟨.polynomial 2,[59, 5, 71],⟨areaIndex (2,8,9),false,(11637/20000)⟩⟩,
   .regular ⟨.polynomial 40,[82, 12, 74],⟨areaIndex (3,4,7),true,(152339/500000)⟩⟩, .regular ⟨.polynomial 41,[75, 73, 10],⟨areaIndex (4,7,9),true,(309147/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(309147/1000000)⟩, ⟨areaIndex (3,4,7),true,(152339/500000)⟩, ⟨areaIndex (2,8,9),false,(11637/20000)⟩,
   ⟨areaIndex (0,8,9),true,(353083/1000000)⟩, ⟨areaIndex (1,4,9),true,(140253/200000)⟩, ⟨areaIndex (1,3,4),true,(140253/200000)⟩,
   ⟨areaIndex (0,4,9),true,(718821/1000000)⟩, ⟨areaIndex (0,3,4),true,(718821/1000000)⟩, ⟨areaIndex (2,4,8),true,(1941/12500)⟩,
   ⟨areaIndex (0,3,8),false,(71983/125000)⟩, ⟨areaIndex (0,1,8),true,(112929/1000000)⟩, ⟨areaIndex (7,8,9),true,(123147/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 42,[115, 6, 113, 44, 70],⟨areaIndex (0,1,9),true,(12673/125000)⟩⟩, .regular ⟨.polynomial 43,[116, 6, 114, 104, 31],⟨areaIndex (1,2,4),true,(30043/200000)⟩⟩,
   .regular ⟨.polynomial 44,[28, 64, 94, 52, 96],⟨areaIndex (2,5,9),false,(421969/500000)⟩⟩, .regular ⟨.polynomial 5,[11, 23, 92, 91, 5],⟨areaIndex (2,4,7),true,(79623/500000)⟩⟩,
   .regular ⟨.polynomial 6,[114, 5, 111, 98, 72],⟨areaIndex (2,3,7),true,(158569/1000000)⟩⟩, .regular ⟨.polynomial 7,[115, 88, 12, 97, 29],⟨areaIndex (0,3,9),true,(102359/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[119, 100, 13, 4, 71],⟨areaIndex (0,2,4),true,(50681/250000)⟩⟩, .regular ⟨.polynomial 8,[120, 93, 113, 12, 75],⟨areaIndex (1,4,5),true,(1743/15625)⟩⟩,
   .regular ⟨.polynomial 9,[1, 94, 114, 102, 76],⟨areaIndex (2,4,5),true,(142657/1000000)⟩⟩, .regular ⟨.polynomial 9,[77, 34, 115, 103, 95],⟨areaIndex (0,2,4),false,(699719/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[23, 84, 16, 86, 25],⟨areaIndex (0,4,8),true,(8663/50000)⟩⟩, .regular ⟨.polynomial 13,[23, 85, 15, 87, 26],⟨areaIndex (1,4,8),true,(167523/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(167523/1000000)⟩, ⟨areaIndex (0,4,8),true,(8663/50000)⟩, ⟨areaIndex (0,2,4),false,(699719/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(142657/1000000)⟩, ⟨areaIndex (1,4,5),true,(1743/15625)⟩, ⟨areaIndex (0,2,4),true,(50681/250000)⟩,
   ⟨areaIndex (0,3,9),true,(102359/1000000)⟩, ⟨areaIndex (2,3,7),true,(158569/1000000)⟩, ⟨areaIndex (2,4,7),true,(79623/500000)⟩,
   ⟨areaIndex (2,5,9),false,(421969/500000)⟩, ⟨areaIndex (1,2,4),true,(30043/200000)⟩, ⟨areaIndex (0,1,9),true,(12673/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[106, 86, 20, 95, 74],⟨areaIndex (3,4,8),true,(19029/200000)⟩⟩, .regular ⟨.polynomial 14,[9, 87, 102, 89, 28],⟨areaIndex (2,4,8),true,(39433/250000)⟩⟩,
   .regular ⟨.polynomial 47,[102, 14, 34, 90, 30],⟨areaIndex (7,8,9),true,(123193/1000000)⟩⟩, .regular ⟨.polynomial 18,[91, 125, 103, 22, 1, 122, 24],⟨areaIndex (2,4,7),true,(178699/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 10, 16, 126, 105, 123, 84],⟨areaIndex (2,7,9),true,(181327/1000000)⟩⟩, .regular ⟨.polynomial 49,[15, 20, 106, 27, 117, 6, 81],⟨areaIndex (0,2,8),true,(164953/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[125, 107, 97, 11, 12, 2, 42],⟨areaIndex (0,7,9),true,(2949/25000)⟩⟩, .regular ⟨.polynomial 20,[133, 3, 26, 41, 132, 14, 84],⟨areaIndex (0,2,7),true,(126231/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[106, 42, 12, 15, 118, 4, 85],⟨areaIndex (2,5,7),true,(67473/500000)⟩⟩, .regular ⟨.polynomial 23,[21, 3, 2, 7, 27, 109, 23],⟨areaIndex (0,4,7),true,(14657/62500)⟩⟩,
   .regular ⟨.polynomial 24,[22, 43, 45, 8, 26, 110, 24],⟨areaIndex (1,4,7),true,(209731/1000000)⟩⟩, .regular ⟨.polynomial 25,[137, 23, 130, 27, 42, 106, 90],⟨areaIndex (1,3,7),true,(138277/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(138277/1000000)⟩, ⟨areaIndex (1,4,7),true,(209731/1000000)⟩, ⟨areaIndex (0,4,7),true,(14657/62500)⟩,
   ⟨areaIndex (2,5,7),true,(67473/500000)⟩, ⟨areaIndex (0,2,7),true,(126231/1000000)⟩, ⟨areaIndex (0,7,9),true,(2949/25000)⟩,
   ⟨areaIndex (0,2,8),true,(164953/1000000)⟩, ⟨areaIndex (2,7,9),true,(181327/1000000)⟩, ⟨areaIndex (2,4,7),true,(178699/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(123193/1000000)⟩, ⟨areaIndex (2,4,8),true,(39433/250000)⟩, ⟨areaIndex (3,4,8),true,(19029/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 26,[134, 24, 131, 113, 4, 107, 91],⟨areaIndex (2,3,7),true,(167437/1000000)⟩⟩, .regular ⟨.polynomial 27,[135, 101, 32, 113, 18, 39, 49],⟨areaIndex (0,7,8),true,(32567/250000)⟩⟩,
   .regular ⟨.polynomial 50,[97, 32, 90],⟨areaIndex (0,1,9),false,(474753/1000000)⟩⟩, .regular ⟨.polynomial 51,[16, 94, 101],⟨areaIndex (0,8,9),false,(613929/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 116, 42],⟨areaIndex (2,3,8),true,(75823/200000)⟩⟩, .regular ⟨.polynomial 32,[15, 91, 103],⟨areaIndex (2,8,9),false,(289699/500000)⟩⟩,
   .regular ⟨.polynomial 52,[118, 13, 15],⟨areaIndex (2,8,9),true,(4969/12500)⟩⟩, .regular ⟨.polynomial 53,[18, 45, 107],⟨areaIndex (3,4,7),true,(306823/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[108, 106, 17],⟨areaIndex (4,7,9),true,(309193/1000000)⟩⟩, .support 55 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [2, 5] ⟨areaIndex (0,2,9),true,(158957/1000000)⟩,
   .regular ⟨.polynomial 34,[25],⟨areaIndex (2,3,4),false,(857343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[103, 3, 13, 142, 34, 132, 39],⟨areaIndex (1,7,9),true,(162667/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(162667/1000000)⟩, ⟨areaIndex (2,3,4),false,(857343/1000000)⟩, ⟨areaIndex (0,2,9),true,(158957/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(309193/1000000)⟩, ⟨areaIndex (3,4,7),true,(306823/1000000)⟩, ⟨areaIndex (2,8,9),true,(4969/12500)⟩,
   ⟨areaIndex (2,8,9),false,(289699/500000)⟩, ⟨areaIndex (2,3,8),true,(75823/200000)⟩, ⟨areaIndex (0,8,9),false,(613929/1000000)⟩,
   ⟨areaIndex (0,1,9),false,(474753/1000000)⟩, ⟨areaIndex (0,7,8),true,(32567/250000)⟩, ⟨areaIndex (2,3,7),true,(167437/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[103, 3, 17, 14, 151, 34, 136],⟨areaIndex (1,2,7),true,(100667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[102, 5, 14, 13, 137, 129, 126],⟨areaIndex (2,7,9),true,(92961/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,1, true⟩,[102, 5, 2, 15, 109, 11],⟨areaIndex (0,1,7),false,(278697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,4, false⟩,[103, 6, 3, 16, 103],⟨areaIndex (1,4,7),false,(422481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[5, 8, 24, 15, 155, 154, 153],⟨areaIndex (0,1,7),true,(53791/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[6, 9, 25, 16, 6],⟨areaIndex (3,4,7),false,(511207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,3, true⟩,[104, 9, 4, 26, 152, 110, 36],⟨areaIndex (0,3,7),false,(121143/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,9, true⟩,[105, 10, 5, 27, 143, 107],⟨areaIndex (1,7,9),false,(334071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,3, true⟩,[106, 11, 6, 28, 9, 136],⟨areaIndex (2,3,7),false,(333437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,4, false⟩,[107, 12, 7, 29, 107],⟨areaIndex (2,4,7),false,(67003/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[108, 13, 8, 30, 108],⟨areaIndex (4,7,9),false,(465509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,3,4, false⟩,[109, 121, 16, 33, 141, 130],⟨areaIndex (3,4,8),true,(4771/50000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(4771/50000)⟩, ⟨areaIndex (4,7,9),false,(465509/1000000)⟩, ⟨areaIndex (2,4,7),false,(67003/200000)⟩,
   ⟨areaIndex (2,3,7),false,(333437/1000000)⟩, ⟨areaIndex (1,7,9),false,(334071/1000000)⟩, ⟨areaIndex (0,3,7),false,(121143/500000)⟩,
   ⟨areaIndex (3,4,7),false,(511207/1000000)⟩, ⟨areaIndex (0,1,7),true,(53791/500000)⟩, ⟨areaIndex (1,4,7),false,(422481/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(278697/1000000)⟩, ⟨areaIndex (2,7,9),true,(92961/500000)⟩, ⟨areaIndex (1,2,7),true,(100667/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[45, 121, 10, 27, 19, 130, 126],⟨areaIndex (3,7,8),true,(124529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[19, 34, 11, 137, 42, 38, 55],⟨areaIndex (0,4,7),true,(267093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[20, 35, 12, 138, 48, 38, 54],⟨areaIndex (1,4,7),true,(122109/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[111, 128, 133, 3, 130, 18, 124],⟨areaIndex (7,8,9),true,(128041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[10, 128, 3, 4, 166, 165, 11],⟨areaIndex (0,1,8),true,(28571/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,3, true⟩,[6, 1, 127, 129, 121, 10, 47],⟨areaIndex (0,3,8),false,(537667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,4, true⟩,[7, 2, 128, 130, 4, 60],⟨areaIndex (0,4,8),true,(196967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,3, true⟩,[8, 3, 129, 131, 20, 10, 147],⟨areaIndex (2,3,8),false,(8794/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[9, 4, 130, 132, 40, 145],⟨areaIndex (2,4,8),true,(43587/250000)⟩⟩, .regular ⟨.polynomial 35,[31, 133],⟨areaIndex (0,3,4),true,(365059/500000)⟩⟩,
   .regular ⟨.polynomial 36,[32, 134],⟨areaIndex (0,4,9),true,(365059/500000)⟩⟩, .regular ⟨.polynomial 56,[8, 23, 26],⟨areaIndex (1,4,9),true,(358039/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(358039/500000)⟩, ⟨areaIndex (0,4,9),true,(365059/500000)⟩, ⟨areaIndex (0,3,4),true,(365059/500000)⟩,
   ⟨areaIndex (2,4,8),true,(43587/250000)⟩, ⟨areaIndex (2,3,8),false,(8794/15625)⟩, ⟨areaIndex (0,4,8),true,(196967/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(537667/1000000)⟩, ⟨areaIndex (0,1,8),true,(28571/250000)⟩, ⟨areaIndex (7,8,9),true,(128041/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(122109/500000)⟩, ⟨areaIndex (0,4,7),true,(267093/1000000)⟩, ⟨areaIndex (3,7,8),true,(124529/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 2,[122, 3, 134],⟨areaIndex (2,8,9),false,(281391/500000)⟩⟩, .regular ⟨.polynomial 57,[0, 149, 9],⟨areaIndex (2,7,9),false,(341741/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[14, 144, 139],⟨areaIndex (3,4,5),true,(14071/50000)⟩⟩, .regular ⟨.polynomial 40,[15, 14, 139],⟨areaIndex (3,4,7),true,(312949/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[140, 138, 12],⟨areaIndex (4,7,9),true,(314041/1000000)⟩⟩, .regular ⟨.polynomial 42,[180, 6, 178, 31, 55],⟨areaIndex (0,1,9),true,(121043/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[181, 6, 179, 166, 39],⟨areaIndex (1,2,4),true,(160971/1000000)⟩⟩, .regular ⟨.polynomial 59,[0, 159, 167, 161, 129],⟨areaIndex (1,2,3),true,(95783/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[178, 151, 10, 160, 33],⟨areaIndex (0,3,9),true,(20829/200000)⟩⟩, .regular ⟨.polynomial 45,[182, 163, 11, 2, 134],⟨areaIndex (0,2,4),true,(213403/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[0, 7, 176, 164, 138],⟨areaIndex (2,4,5),true,(5871/40000)⟩⟩, .regular ⟨.polynomial 60,[13, 145, 16, 154, 138],⟨areaIndex (3,4,8),true,(19591/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(19591/200000)⟩, ⟨areaIndex (2,4,5),true,(5871/40000)⟩, ⟨areaIndex (0,2,4),true,(213403/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(20829/200000)⟩, ⟨areaIndex (1,2,3),true,(95783/1000000)⟩, ⟨areaIndex (1,2,4),true,(160971/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(121043/1000000)⟩, ⟨areaIndex (4,7,9),true,(314041/1000000)⟩, ⟨areaIndex (3,4,7),true,(312949/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(14071/50000)⟩, ⟨areaIndex (2,7,9),false,(341741/1000000)⟩, ⟨areaIndex (2,8,9),false,(281391/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 11,[22, 146, 13, 148, 25],⟨areaIndex (0,4,8),true,(24903/125000)⟩⟩, .regular ⟨.polynomial 13,[22, 147, 13, 149, 26],⟨areaIndex (1,4,8),true,(191849/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[34, 12, 38, 58, 9],⟨areaIndex (1,2,7),false,(22949/62500)⟩⟩, .regular ⟨.polynomial 62,[50, 151, 163, 11, 29],⟨areaIndex (3,7,8),true,(66677/500000)⟩⟩,
   .regular ⟨.polynomial 47,[164, 11, 38, 152, 30],⟨areaIndex (7,8,9),true,(138789/1000000)⟩⟩, .regular ⟨.polynomial 17,[26, 8, 12, 191, 17, 184, 145],⟨areaIndex (1,7,9),true,(164307/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[154, 188, 166, 20, 21, 185, 24],⟨areaIndex (2,4,7),true,(196223/1000000)⟩⟩, .regular ⟨.polynomial 63,[161, 20, 157, 185, 160, 6, 147],⟨areaIndex (5,8,9),true,(112001/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[187, 169, 159, 10, 11, 1, 45],⟨areaIndex (0,7,9),true,(61133/500000)⟩⟩, .regular ⟨.polynomial 20,[195, 2, 23, 44, 194, 56, 146],⟨areaIndex (0,2,7),true,(27023/200000)⟩⟩,
   .regular ⟨.polynomial 64,[197, 17, 182, 32, 16, 3, 42],⟨areaIndex (0,2,9),true,(92071/500000)⟩⟩, .regular ⟨.polynomial 26,[193, 18, 190, 172, 1, 166, 150],⟨areaIndex (2,3,7),true,(84827/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(84827/500000)⟩, ⟨areaIndex (0,2,9),true,(92071/500000)⟩, ⟨areaIndex (0,2,7),true,(27023/200000)⟩,
   ⟨areaIndex (0,7,9),true,(61133/500000)⟩, ⟨areaIndex (5,8,9),true,(112001/1000000)⟩, ⟨areaIndex (2,4,7),true,(196223/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(164307/1000000)⟩, ⟨areaIndex (7,8,9),true,(138789/1000000)⟩, ⟨areaIndex (3,7,8),true,(66677/500000)⟩,
   ⟨areaIndex (1,2,7),false,(22949/62500)⟩, ⟨areaIndex (1,4,8),true,(191849/1000000)⟩, ⟨areaIndex (0,4,8),true,(24903/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 65,[14, 7, 25, 172, 1, 160, 146],⟨areaIndex (0,7,8),true,(17263/125000)⟩⟩, .regular ⟨.polynomial 30,[0, 4, 8],⟨areaIndex (0,8,9),true,(399159/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[11, 46, 7],⟨areaIndex (1,2,4),false,(296721/500000)⟩⟩, .regular ⟨.polynomial 67,[36, 9, 22],⟨areaIndex (1,4,9),true,(361283/500000)⟩⟩,
   .regular ⟨.polynomial 68,[9, 50, 23],⟨areaIndex (2,4,9),true,(348093/500000)⟩⟩, .regular ⟨.polynomial 69,[17, 171, 166],⟨areaIndex (3,4,5),true,(56791/200000)⟩⟩,
   .regular ⟨.polynomial 53,[18, 14, 166],⟨areaIndex (3,4,7),true,(324309/1000000)⟩⟩, .regular ⟨.polynomial 70,[168, 165, 11],⟨areaIndex (4,5,9),true,(298001/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[168, 166, 15],⟨areaIndex (4,7,9),true,(324789/1000000)⟩⟩, .support 71 ⟨areaIndex (0,1,9), areaIndex (0,1,7), areaIndex (1,7,9), (1023/1000)⟩ [49, 54] ⟨areaIndex (0,1,9),false,(459161/1000000)⟩,
   .regular ⟨.polynomial 33,[4],⟨areaIndex (2,3,5),false,(143209/200000)⟩⟩, .regular ⟨.polynomial 34,[24],⟨areaIndex (2,3,4),false,(34129/40000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(34129/40000)⟩, ⟨areaIndex (2,3,5),false,(143209/200000)⟩, ⟨areaIndex (0,1,9),false,(459161/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(324789/1000000)⟩, ⟨areaIndex (4,5,9),true,(298001/1000000)⟩, ⟨areaIndex (3,4,7),true,(324309/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(56791/200000)⟩, ⟨areaIndex (2,4,9),true,(348093/500000)⟩, ⟨areaIndex (1,4,9),true,(361283/500000)⟩,
   ⟨areaIndex (1,2,4),false,(296721/500000)⟩, ⟨areaIndex (0,8,9),true,(399159/1000000)⟩, ⟨areaIndex (0,7,8),true,(17263/125000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,0,4, false⟩,[164, 5, 46, 203, 164],⟨areaIndex (0,4,7),false,(431591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[165, 6, 47, 204, 31, 194, 9],⟨areaIndex (1,7,9),true,(43171/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[166, 7, 48, 205, 15, 190, 9],⟨areaIndex (2,7,9),true,(1939/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[45, 23, 14, 206, 205, 9, 176],⟨areaIndex (4,5,7),true,(4439/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[167, 174, 14, 27, 215, 33, 200],⟨areaIndex (1,2,8),true,(7739/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,3,4, false⟩,[168, 175, 15, 28, 43, 184],⟨areaIndex (3,4,8),true,(98193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,1, true⟩,[166, 9, 4, 51, 173, 8],⟨areaIndex (0,1,7),false,(261533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,4, false⟩,[167, 10, 5, 52, 167],⟨areaIndex (1,4,7),false,(99217/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,4, false⟩,[168, 11, 6, 53, 37, 166],⟨areaIndex (2,4,7),false,(77479/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[9, 14, 26, 21, 9],⟨areaIndex (3,4,7),false,(121837/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[50, 30, 194, 22, 221, 220, 53],⟨areaIndex (0,1,7),true,(13627/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,3, true⟩,[169, 14, 8, 28, 217, 175, 38],⟨areaIndex (0,3,7),false,(201513/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(201513/1000000)⟩, ⟨areaIndex (0,1,7),true,(13627/125000)⟩, ⟨areaIndex (3,4,7),false,(121837/250000)⟩,
   ⟨areaIndex (2,4,7),false,(77479/250000)⟩, ⟨areaIndex (1,4,7),false,(99217/250000)⟩, ⟨areaIndex (0,1,7),false,(261533/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(98193/1000000)⟩, ⟨areaIndex (1,2,8),true,(7739/62500)⟩, ⟨areaIndex (4,5,7),true,(4439/31250)⟩,
   ⟨areaIndex (2,7,9),true,(1939/10000)⟩, ⟨areaIndex (1,7,9),true,(43171/250000)⟩, ⟨areaIndex (0,4,7),false,(431591/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,1,3, true⟩,[170, 15, 9, 29, 40, 173, 205],⟨areaIndex (1,3,7),false,(27357/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,9, true⟩,[171, 16, 10, 30, 209, 173],⟨areaIndex (1,7,9),false,(148321/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,3, true⟩,[172, 17, 11, 31, 14, 202],⟨areaIndex (2,3,7),false,(59147/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,9, true⟩,[173, 18, 12, 32, 173],⟨areaIndex (2,7,9),false,(154559/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[174, 19, 13, 33, 174],⟨areaIndex (4,7,9),false,(440007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[52, 36, 14, 201, 43, 40, 54],⟨areaIndex (0,4,7),true,(290451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[53, 37, 15, 202, 47, 40, 26],⟨areaIndex (1,4,7),true,(264413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[9, 191, 39, 13, 229, 228, 8],⟨areaIndex (0,1,8),true,(57503/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,3, true⟩,[3, 39, 190, 192, 184, 8, 47],⟨areaIndex (0,3,8),false,(510633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,4, true⟩,[4, 40, 191, 193, 3, 58],⟨areaIndex (0,4,8),true,(215707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,9, true⟩,[5, 41, 192, 194, 182, 8],⟨areaIndex (1,8,9),false,(72373/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,3, true⟩,[6, 42, 193, 195, 23, 8, 211],⟨areaIndex (2,3,8),false,(2677/5000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(2677/5000)⟩, ⟨areaIndex (1,8,9),false,(72373/125000)⟩, ⟨areaIndex (0,4,8),true,(215707/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(510633/1000000)⟩, ⟨areaIndex (0,1,8),true,(57503/500000)⟩, ⟨areaIndex (1,4,7),true,(264413/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(290451/1000000)⟩, ⟨areaIndex (4,7,9),false,(440007/1000000)⟩, ⟨areaIndex (2,7,9),false,(154559/500000)⟩,
   ⟨areaIndex (2,3,7),false,(59147/200000)⟩, ⟨areaIndex (1,7,9),false,(148321/500000)⟩, ⟨areaIndex (1,3,7),false,(27357/100000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,2,9, true⟩,[7, 43, 194, 196, 182, 8],⟨areaIndex (2,8,9),false,(68069/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,4,5, false⟩,[8, 44, 195, 197, 21, 29],⟨areaIndex (4,5,8),true,(5813/62500)⟩⟩,
   .regular ⟨.polynomial 35,[37, 198],⟨areaIndex (0,3,4),true,(368977/500000)⟩⟩, .regular ⟨.polynomial 36,[38, 199],⟨areaIndex (0,4,9),true,(368977/500000)⟩⟩,
   .regular ⟨.polynomial 72,[192, 231, 10],⟨areaIndex (3,4,7),false,(465449/1000000)⟩⟩, .regular ⟨.polynomial 56,[10, 27, 32],⟨areaIndex (1,4,9),true,(380943/500000)⟩⟩,
   .regular ⟨.polynomial 1,[47, 27, 33],⟨areaIndex (2,4,9),true,(22341/31250)⟩⟩, .regular ⟨.polynomial 58,[25, 209, 5],⟨areaIndex (3,4,5),true,(284201/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[26, 52, 204],⟨areaIndex (3,4,7),true,(324547/1000000)⟩⟩, .regular ⟨.polynomial 73,[7, 203, 49],⟨areaIndex (4,5,9),true,(298009/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[245, 4, 243, 230, 43],⟨areaIndex (0,1,9),true,(27191/200000)⟩⟩, .regular ⟨.polynomial 3,[246, 5, 244, 231, 37],⟨areaIndex (1,2,4),true,(35143/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(35143/200000)⟩, ⟨areaIndex (0,1,9),true,(27191/200000)⟩, ⟨areaIndex (4,5,9),true,(298009/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(324547/1000000)⟩, ⟨areaIndex (3,4,5),true,(284201/1000000)⟩, ⟨areaIndex (2,4,9),true,(22341/31250)⟩,
   ⟨areaIndex (1,4,9),true,(380943/500000)⟩, ⟨areaIndex (3,4,7),false,(465449/1000000)⟩, ⟨areaIndex (0,4,9),true,(368977/500000)⟩,
   ⟨areaIndex (0,3,4),true,(368977/500000)⟩, ⟨areaIndex (4,5,8),true,(5813/62500)⟩, ⟨areaIndex (2,8,9),false,(68069/125000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 59,[0, 224, 232, 226, 194],⟨areaIndex (1,2,3),true,(48717/500000)⟩⟩, .regular ⟨.polynomial 7,[243, 216, 10, 225, 37],⟨areaIndex (0,3,9),true,(52751/500000)⟩⟩,
   .regular ⟨.polynomial 74,[247, 7, 10, 2, 198],⟨areaIndex (0,2,4),true,(229449/1000000)⟩⟩, .regular ⟨.polynomial 75,[248, 5, 241, 9, 202],⟨areaIndex (1,4,5),true,(116273/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[1, 6, 242, 9, 203],⟨areaIndex (2,4,5),true,(76611/500000)⟩⟩, .regular ⟨.polynomial 60,[14, 211, 19, 220, 204],⟨areaIndex (3,4,8),true,(100763/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[24, 212, 14, 214, 25],⟨areaIndex (0,4,8),true,(217363/1000000)⟩⟩, .regular ⟨.polynomial 13,[24, 213, 13, 215, 26],⟨areaIndex (1,4,8),true,(108459/500000)⟩⟩,
   .regular ⟨.polynomial 14,[61, 214, 13, 216, 27],⟨areaIndex (2,4,8),true,(192577/1000000)⟩⟩, .regular ⟨.polynomial 77,[44, 29, 60, 62, 48],⟨areaIndex (0,2,7),false,(3369/10000)⟩⟩,
   .regular ⟨.polynomial 78,[249, 49, 28, 221, 17],⟨areaIndex (0,7,9),true,(122929/1000000)⟩⟩, .regular ⟨.polynomial 61,[39, 31, 45, 64, 50],⟨areaIndex (1,2,7),false,(17087/62500)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,7),false,(17087/62500)⟩, ⟨areaIndex (0,7,9),true,(122929/1000000)⟩, ⟨areaIndex (0,2,7),false,(3369/10000)⟩,
   ⟨areaIndex (2,4,8),true,(192577/1000000)⟩, ⟨areaIndex (1,4,8),true,(108459/500000)⟩, ⟨areaIndex (0,4,8),true,(217363/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(100763/1000000)⟩, ⟨areaIndex (2,4,5),true,(76611/500000)⟩, ⟨areaIndex (1,4,5),true,(116273/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(229449/1000000)⟩, ⟨areaIndex (0,3,9),true,(52751/500000)⟩, ⟨areaIndex (1,2,3),true,(48717/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 62,[60, 220, 232, 15, 39],⟨areaIndex (3,7,8),true,(1483/10000)⟩⟩, .regular ⟨.polynomial 47,[233, 52, 46, 221, 40],⟨areaIndex (7,8,9),true,(2432/15625)⟩⟩,
   .regular ⟨.polynomial 79,[246, 229, 20, 238, 208],⟨areaIndex (1,3,9),true,(95773/1000000)⟩⟩, .regular ⟨.polynomial 17,[32, 13, 54, 261, 21, 254, 215],⟨areaIndex (1,7,9),true,(174139/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[224, 258, 236, 25, 7, 255, 31],⟨areaIndex (2,4,7),true,(105679/500000)⟩⟩, .regular ⟨.polynomial 80,[17, 6, 22, 42, 249, 35, 213],⟨areaIndex (0,2,7),true,(283/2000)⟩⟩,
   .regular ⟨.polynomial 81,[55, 214, 22, 250, 13, 3, 244],⟨areaIndex (1,5,9),false,(863521/1000000)⟩⟩, .regular ⟨.polynomial 82,[218, 56, 257, 243, 21, 261, 245],⟨areaIndex (0,5,9),false,(398467/500000)⟩⟩,
   .regular ⟨.polynomial 19,[259, 25, 231, 17, 18, 3, 56],⟨areaIndex (0,7,9),true,(32267/250000)⟩⟩, .regular ⟨.polynomial 24,[60, 52, 5, 12, 27, 241, 32],⟨areaIndex (1,4,7),true,(16597/62500)⟩⟩,
   .regular ⟨.polynomial 83,[269, 25, 22, 261, 267, 70, 45],⟨areaIndex (0,2,4),true,(58897/250000)⟩⟩, .regular ⟨.polynomial 64,[270, 62, 255, 41, 24, 6, 51],⟨areaIndex (0,2,9),true,(216577/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(216577/1000000)⟩, ⟨areaIndex (0,2,4),true,(58897/250000)⟩, ⟨areaIndex (1,4,7),true,(16597/62500)⟩,
   ⟨areaIndex (0,7,9),true,(32267/250000)⟩, ⟨areaIndex (0,5,9),false,(398467/500000)⟩, ⟨areaIndex (1,5,9),false,(863521/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(283/2000)⟩, ⟨areaIndex (2,4,7),true,(105679/500000)⟩, ⟨areaIndex (1,7,9),true,(174139/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(95773/1000000)⟩, ⟨areaIndex (7,8,9),true,(2432/15625)⟩, ⟨areaIndex (3,7,8),true,(1483/10000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 25,[270, 63, 263, 30, 49, 239, 223],⟨areaIndex (1,3,7),true,(73887/500000)⟩⟩, .regular ⟨.polynomial 26,[267, 64, 264, 30, 7, 240, 224],⟨areaIndex (2,3,7),true,(175347/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[3, 12, 34, 246, 2, 234, 220],⟨areaIndex (0,7,8),true,(151109/1000000)⟩⟩, .regular ⟨.polynomial 28,[27, 13, 33, 247, 259, 235, 221],⟨areaIndex (1,7,8),true,(128719/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[275, 67, 28, 7, 273, 61, 50],⟨areaIndex (0,2,4),true,(247341/1000000)⟩⟩, .regular ⟨.polynomial 85,[19, 64, 12],⟨areaIndex (0,2,4),false,(557133/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 9, 16],⟨areaIndex (0,8,9),true,(17433/40000)⟩⟩, .regular ⟨.polynomial 66,[19, 59, 14],⟨areaIndex (1,2,4),false,(229451/500000)⟩⟩,
   .regular ⟨.polynomial 67,[10, 16, 71],⟨areaIndex (1,4,9),true,(2389/3125)⟩⟩, .regular ⟨.polynomial 86,[5, 46, 19],⟨areaIndex (1,7,9),false,(294617/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[8, 17, 37],⟨areaIndex (2,3,4),true,(177813/250000)⟩⟩, .regular ⟨.polynomial 68,[18, 68, 74],⟨areaIndex (2,4,9),true,(730047/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(730047/1000000)⟩, ⟨areaIndex (2,3,4),true,(177813/250000)⟩, ⟨areaIndex (1,7,9),false,(294617/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(2389/3125)⟩, ⟨areaIndex (1,2,4),false,(229451/500000)⟩, ⟨areaIndex (0,8,9),true,(17433/40000)⟩,
   ⟨areaIndex (0,2,4),false,(557133/1000000)⟩, ⟨areaIndex (0,2,4),true,(247341/1000000)⟩, ⟨areaIndex (1,7,8),true,(128719/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(151109/1000000)⟩, ⟨areaIndex (2,3,7),true,(175347/1000000)⟩, ⟨areaIndex (1,3,7),true,(73887/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 52,[256, 69, 22],⟨areaIndex (2,8,9),true,(110637/250000)⟩⟩, .regular ⟨.polynomial 53,[31, 24, 245],⟨areaIndex (3,4,7),true,(342063/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[246, 244, 24],⟨areaIndex (4,7,9),true,(21353/62500)⟩⟩, .support 71 ⟨areaIndex (0,1,9), areaIndex (0,1,7), areaIndex (1,7,9), (1023/1000)⟩ [5, 68] ⟨areaIndex (0,1,9),false,(197903/500000)⟩,
   .regular ⟨.polynomial 34,[35],⟨areaIndex (2,3,4),false,(423389/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[241, 3, 59, 280, 42, 26, 8],⟨areaIndex (1,7,9),true,(185223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[242, 4, 60, 281, 18, 266, 6],⟨areaIndex (2,7,9),true,(42517/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[242, 4, 22, 61, 242],⟨areaIndex (0,4,7),false,(409473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[243, 5, 23, 62, 291, 44, 276],⟨areaIndex (1,2,7),true,(105129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,4, false⟩,[241, 6, 3, 23, 241],⟨areaIndex (1,4,7),false,(36747/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,4, false⟩,[242, 7, 4, 24, 46, 240],⟨areaIndex (2,4,7),false,(136981/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[59, 34, 267, 21, 294, 293, 63],⟨areaIndex (0,1,7),true,(110299/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(110299/1000000)⟩, ⟨areaIndex (2,4,7),false,(136981/500000)⟩, ⟨areaIndex (1,4,7),false,(36747/100000)⟩,
   ⟨areaIndex (1,2,7),true,(105129/1000000)⟩, ⟨areaIndex (0,4,7),false,(409473/1000000)⟩, ⟨areaIndex (2,7,9),true,(42517/200000)⟩,
   ⟨areaIndex (1,7,9),true,(185223/1000000)⟩, ⟨areaIndex (2,3,4),false,(423389/500000)⟩, ⟨areaIndex (0,1,9),false,(197903/500000)⟩,
   ⟨areaIndex (4,7,9),true,(21353/62500)⟩, ⟨areaIndex (3,4,7),true,(342063/1000000)⟩, ⟨areaIndex (2,8,9),true,(110637/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,4, true⟩,[60, 35, 268, 22, 19, 57, 41],⟨areaIndex (0,4,7),true,(158047/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,3, true⟩,[243, 10, 6, 32, 291, 249, 47],⟨areaIndex (0,3,7),false,(161881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,3, true⟩,[244, 11, 7, 33, 9, 274],⟨areaIndex (2,3,7),false,(259003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,9, true⟩,[245, 12, 8, 34, 245],⟨areaIndex (2,7,9),false,(69281/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[246, 13, 9, 35, 246],⟨areaIndex (4,7,9),false,(406187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,3,4, false⟩,[247, 259, 16, 44, 18, 268],⟨areaIndex (3,4,8),true,(12657/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[65, 40, 11, 274, 54, 46, 21],⟨areaIndex (1,4,7),true,(5847/20000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,3, true⟩,[2, 41, 261, 263, 255, 5, 53],⟨areaIndex (0,3,8),false,(473083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,7, true⟩,[3, 42, 262, 264, 12, 35],⟨areaIndex (0,7,8),false,(96209/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,7, true⟩,[4, 43, 263, 265, 11, 15],⟨areaIndex (1,7,8),false,(156791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,3, true⟩,[5, 44, 264, 266, 17, 7, 282],⟨areaIndex (2,3,8),false,(62129/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[6, 45, 265, 267, 42, 23],⟨areaIndex (2,4,8),true,(107771/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(107771/500000)⟩, ⟨areaIndex (2,3,8),false,(62129/125000)⟩, ⟨areaIndex (1,7,8),false,(156791/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(96209/500000)⟩, ⟨areaIndex (0,3,8),false,(473083/1000000)⟩, ⟨areaIndex (1,4,7),true,(5847/20000)⟩,
   ⟨areaIndex (3,4,8),true,(12657/125000)⟩, ⟨areaIndex (4,7,9),false,(406187/1000000)⟩, ⟨areaIndex (2,7,9),false,(69281/250000)⟩,
   ⟨areaIndex (2,3,7),false,(259003/1000000)⟩, ⟨areaIndex (0,3,7),false,(161881/1000000)⟩, ⟨areaIndex (0,4,7),true,(158047/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,2,9, true⟩,[7, 46, 266, 268, 254, 8],⟨areaIndex (2,8,9),false,(513449/1000000)⟩⟩, .regular ⟨.polynomial 72,[261, 300, 12],⟨areaIndex (3,4,7),false,(219903/500000)⟩⟩,
   .regular ⟨.polynomial 88,[13, 41, 23],⟨areaIndex (0,4,9),true,(78681/100000)⟩⟩, .regular ⟨.polynomial 89,[38, 8, 25],⟨areaIndex (1,3,4),true,(782187/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[9, 22, 25],⟨areaIndex (1,4,9),true,(819221/1000000)⟩⟩, .regular ⟨.polynomial 90,[37, 23, 51],⟨areaIndex (1,8,9),true,(46959/100000)⟩⟩,
   .regular ⟨.polynomial 91,[7, 286, 53],⟨areaIndex (2,3,7),false,(63933/250000)⟩⟩, .regular ⟨.polynomial 1,[50, 24, 28],⟨areaIndex (2,4,9),true,(765591/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[7, 288, 54],⟨areaIndex (2,7,9),false,(264801/1000000)⟩⟩, .regular ⟨.polynomial 57,[8, 289, 26],⟨areaIndex (7,8,9),false,(25983/125000)⟩⟩,
   .regular ⟨.polynomial 40,[16, 57, 278],⟨areaIndex (3,4,7),true,(85639/250000)⟩⟩, .regular ⟨.polynomial 42,[318, 8, 316, 47, 41],⟨areaIndex (0,1,9),true,(43103/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(43103/250000)⟩, ⟨areaIndex (3,4,7),true,(85639/250000)⟩, ⟨areaIndex (7,8,9),false,(25983/125000)⟩,
   ⟨areaIndex (2,7,9),false,(264801/1000000)⟩, ⟨areaIndex (2,4,9),true,(765591/1000000)⟩, ⟨areaIndex (2,3,7),false,(63933/250000)⟩,
   ⟨areaIndex (1,8,9),true,(46959/100000)⟩, ⟨areaIndex (1,4,9),true,(819221/1000000)⟩, ⟨areaIndex (1,3,4),true,(782187/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(78681/100000)⟩, ⟨areaIndex (3,4,7),false,(219903/500000)⟩, ⟨areaIndex (2,8,9),false,(513449/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 92,[316, 9, 0, 310, 52],⟨areaIndex (0,1,4),true,(55969/500000)⟩⟩, .regular ⟨.polynomial 43,[320, 9, 0, 72, 41],⟨areaIndex (0,1,3),true,(91141/500000)⟩⟩,
   .regular ⟨.polynomial 3,[321, 9, 1, 306, 42],⟨areaIndex (0,1,9),true,(94353/500000)⟩⟩, .regular ⟨.polynomial 3,[322, 10, 2, 307, 35],⟨areaIndex (1,2,4),true,(54697/250000)⟩⟩,
   .regular ⟨.polynomial 93,[320, 11, 1, 72, 57],⟨areaIndex (0,1,4),true,(56819/500000)⟩⟩, .regular ⟨.polynomial 94,[1, 297, 32, 17, 30],⟨areaIndex (1,2,8),true,(156981/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[18, 35, 10, 298, 17],⟨areaIndex (2,4,7),true,(227911/1000000)⟩⟩, .regular ⟨.polynomial 74,[2, 11, 16, 3, 275],⟨areaIndex (0,2,4),true,(1811/6250)⟩⟩,
   .regular ⟨.polynomial 10,[0, 41, 17, 1, 274],⟨areaIndex (0,4,7),true,(335271/1000000)⟩⟩, .regular ⟨.polynomial 12,[5, 42, 16, 2, 275],⟨areaIndex (1,4,7),true,(3937/12500)⟩⟩,
   .regular ⟨.polynomial 95,[34, 302, 55, 37, 24],⟨areaIndex (0,2,7),true,(83371/500000)⟩⟩, .regular ⟨.polynomial 96,[35, 12, 322, 1, 39],⟨areaIndex (1,3,7),true,(163807/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(163807/1000000)⟩, ⟨areaIndex (0,2,7),true,(83371/500000)⟩, ⟨areaIndex (1,4,7),true,(3937/12500)⟩,
   ⟨areaIndex (0,4,7),true,(335271/1000000)⟩, ⟨areaIndex (0,2,4),true,(1811/6250)⟩, ⟨areaIndex (2,4,7),true,(227911/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(156981/1000000)⟩, ⟨areaIndex (0,1,4),true,(56819/500000)⟩, ⟨areaIndex (1,2,4),true,(54697/250000)⟩,
   ⟨areaIndex (0,1,9),true,(94353/500000)⟩, ⟨areaIndex (0,1,3),true,(91141/500000)⟩, ⟨areaIndex (0,1,4),true,(55969/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 97,[36, 45, 63, 2, 40],⟨areaIndex (1,7,9),true,(95653/500000)⟩⟩, .regular ⟨.polynomial 98,[2, 296, 324, 42, 18],⟨areaIndex (0,7,9),true,(68973/500000)⟩⟩,
   .regular ⟨.polynomial 99,[3, 294, 5, 306, 39],⟨areaIndex (0,7,8),true,(85207/500000)⟩⟩, .regular ⟨.polynomial 99,[4, 295, 6, 307, 30],⟨areaIndex (2,4,7),true,(121317/500000)⟩⟩,
   .regular ⟨.polynomial 77,[5, 49, 2, 0, 19],⟨areaIndex (0,4,7),true,(341529/1000000)⟩⟩, .regular ⟨.polynomial 78,[328, 50, 0, 300, 27],⟨areaIndex (0,7,9),true,(72231/500000)⟩⟩,
   .regular ⟨.polynomial 100,[45, 298, 8, 310, 32],⟨areaIndex (2,4,7),true,(124587/500000)⟩⟩, .regular ⟨.polynomial 100,[33, 44, 46, 299, 311],⟨areaIndex (1,4,7),false,(356751/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[47, 53, 7, 1, 0],⟨areaIndex (2,7,9),true,(29287/125000)⟩⟩, .regular ⟨.polynomial 61,[1, 24, 48, 54, 2],⟨areaIndex (1,7,9),false,(234981/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[314, 55, 1, 302, 47],⟨areaIndex (7,8,9),true,(195511/1000000)⟩⟩, .regular ⟨.polynomial 101,[38, 34, 64, 315, 0],⟨areaIndex (0,2,8),false,(59603/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(59603/200000)⟩, ⟨areaIndex (7,8,9),true,(195511/1000000)⟩, ⟨areaIndex (1,7,9),false,(234981/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(29287/125000)⟩, ⟨areaIndex (1,4,7),false,(356751/1000000)⟩, ⟨areaIndex (2,4,7),true,(124587/500000)⟩,
   ⟨areaIndex (0,7,9),true,(72231/500000)⟩, ⟨areaIndex (0,4,7),true,(341529/1000000)⟩, ⟨areaIndex (2,4,7),true,(121317/500000)⟩,
   ⟨areaIndex (0,7,8),true,(85207/500000)⟩, ⟨areaIndex (0,7,9),true,(68973/500000)⟩, ⟨areaIndex (1,7,9),true,(95653/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 102,[9, 302, 65, 304, 26],⟨areaIndex (0,4,8),true,(67809/250000)⟩⟩, .regular ⟨.polynomial 103,[19, 2, 31, 317, 36],⟨areaIndex (1,7,8),true,(144831/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[20, 3, 32, 318, 40],⟨areaIndex (2,8,9),true,(474283/1000000)⟩⟩, .regular ⟨.polynomial 104,[1, 305, 33, 307, 29],⟨areaIndex (1,4,8),true,(17181/62500)⟩⟩,
   .regular ⟨.polynomial 105,[320, 306, 1, 308, 30],⟨areaIndex (2,4,8),true,(126903/500000)⟩⟩, .regular ⟨.polynomial 106,[26, 8, 11, 333, 7],⟨areaIndex (0,2,9),true,(24533/100000)⟩⟩,
   .regular ⟨.polynomial 107,[27, 63, 12, 37, 301],⟨areaIndex (1,7,9),true,(103851/500000)⟩⟩, .regular ⟨.polynomial 108,[1, 314, 13, 327, 34],⟨areaIndex (0,3,9),true,(136897/1000000)⟩⟩,
   .regular ⟨.polynomial 109,[336, 315, 1, 328, 35],⟨areaIndex (1,3,9),true,(13201/125000)⟩⟩, .regular ⟨.polynomial 110,[4, 30, 311, 352, 6, 28, 299],⟨areaIndex (0,1,8),true,(133039/1000000)⟩⟩,
   .regular ⟨.polynomial 111,[326, 31, 11, 353, 13, 0, 45],⟨areaIndex (0,1,7),true,(1303/10000)⟩⟩, .regular ⟨.polynomial 112,[23, 5, 318, 354, 2, 24, 13],⟨areaIndex (0,2,3),true,(282767/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(282767/1000000)⟩, ⟨areaIndex (0,1,7),true,(1303/10000)⟩, ⟨areaIndex (0,1,8),true,(133039/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(13201/125000)⟩, ⟨areaIndex (0,3,9),true,(136897/1000000)⟩, ⟨areaIndex (1,7,9),true,(103851/500000)⟩,
   ⟨areaIndex (0,2,9),true,(24533/100000)⟩, ⟨areaIndex (2,4,8),true,(126903/500000)⟩, ⟨areaIndex (1,4,8),true,(17181/62500)⟩,
   ⟨areaIndex (2,8,9),true,(474283/1000000)⟩, ⟨areaIndex (1,7,8),true,(144831/1000000)⟩, ⟨areaIndex (0,4,8),true,(67809/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 113,[316, 355, 10, 28, 8, 25, 12],⟨areaIndex (1,4,7),true,(323647/1000000)⟩⟩, .regular ⟨.polynomial 113,[17, 13, 317, 356, 11, 29, 9],⟨areaIndex (0,2,7),false,(20263/100000)⟩⟩,
   .regular ⟨.polynomial 17,[1, 6, 71, 36, 45, 349, 16],⟨areaIndex (0,3,4),true,(48613/62500)⟩⟩, .regular ⟨.polynomial 18,[319, 3, 331, 0, 10, 350, 55],⟨areaIndex (2,4,7),true,(16149/62500)⟩⟩,
   .regular ⟨.polynomial 48,[0, 8, 73, 4, 44, 351, 312],⟨areaIndex (2,7,9),true,(239343/1000000)⟩⟩, .regular ⟨.polynomial 114,[333, 50, 18, 33, 0, 16, 52],⟨areaIndex (0,4,7),true,(94821/250000)⟩⟩,
   .regular ⟨.polynomial 80,[38, 24, 46, 7, 346, 0, 4],⟨areaIndex (1,4,9),true,(25699/31250)⟩⟩, .regular ⟨.polynomial 115,[54, 23, 20, 39, 2, 15, 0],⟨areaIndex (2,7,8),false,(45359/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,7,8),false,(45359/500000)⟩, ⟨areaIndex (1,4,9),true,(25699/31250)⟩, ⟨areaIndex (0,4,7),true,(94821/250000)⟩,
   ⟨areaIndex (2,7,9),true,(239343/1000000)⟩, ⟨areaIndex (2,4,7),true,(16149/62500)⟩, ⟨areaIndex (0,3,4),true,(48613/62500)⟩,
   ⟨areaIndex (0,2,7),false,(20263/100000)⟩, ⟨areaIndex (1,4,7),true,(323647/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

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
  exact false_of_endpoints (l := 336) (u := 0)
    (index := areaIndex (2,7,8)) (low := (93/1000))
    (high := (45359/500000)) hb26
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RppmppStage0
