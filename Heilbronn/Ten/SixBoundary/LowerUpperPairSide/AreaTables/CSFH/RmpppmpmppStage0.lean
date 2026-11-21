module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpppmpmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppmpmppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(487657/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((167511/500000),(218651/250000)), ((316103/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((440973/1000000),(907/1000)), ((148799/1000000),(2599/4000)), ((123701/1000000),(665099/1000000)), ((446293/1000000),(895503/1000000)), ((71/100),(1)), ((119863/1000000),(157/250))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (3,5,7) true, Bracket.fact (1,4,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(53851/62500)⟩, ⟨areaIndex (2,4,9),false,(81402773/125000000)⟩, ⟨areaIndex (2,4,5),false,(438584313781/500000000000)⟩,
   ⟨areaIndex (2,3,4),false,(330769523/500000000)⟩, ⟨areaIndex (1,5,9),false,(48034073/50000000)⟩, ⟨areaIndex (1,4,5),false,(218651/250000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(159782598889/200000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(192442835187/250000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(611380160911/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(857340143911/1000000000000)⟩, ⟨areaIndex (0,1,9),false,(570439300951/1000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(15578523/125000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(167511/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(176983709727/500000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(133182822201/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (53851/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (81402773/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (438584313781/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (330769523/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (48034073/50000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (218651/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (159782598889/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (192442835187/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (611380160911/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (857340143911/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (570439300951/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (15578523/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (167511/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (176983709727/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (133182822201/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (2,4,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,5,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,0,2,7,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,1,2,7,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,1,7,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨7,0,3,5,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,0,1,2,5⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨9,0,1,5,7⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨9,0,2,5,7⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 0 5 2 4 7 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 7 1 2 5 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 0 8 1 2 5 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 1 3 2 4 5 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 2 4 0 1 3 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 4 0 5 7 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 2 4 1 5 7 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 3 4 2 5 7 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 3 7 1 2 5 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 4 7 1 2 5 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 4 8 0 1 3 5

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 5 8 2 4 7 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 5 9 0 2 4 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 5 9 0 2 4 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 7 8 0 2 5 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,1,3,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (0,2,3,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,3,7,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,4,5,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,4,7,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,5,7,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,7,8,9)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (1,3,4,7)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (1,4,5,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (2,3,4,7)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (2,4,5,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def terms44 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((1),[(4,5,7),(5,7,9)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(4,5,9)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 4) (c := 3) (d := 9) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms47 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms50 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,5,9)]), ((-1),[(0,7,8)]), ((-1),[(5,7,8)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms52 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation53 : Relation := .fan (0,1,3) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (0,3,9) 7

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .fan (0,4,5) 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (2,3,4) 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (2,4,5) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (3,5,7) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (4,5,7) 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (5,7,9) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 0 3 1 2 5 9

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 2 4 3 5 7 8

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 2 4 5 7 8 9

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 4 8 0 2 3 5

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 7 9 2 3 4 5

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (3,5,7,8)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (4,5,7,8)

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (5,7,8,9)

def clause73 : Clause := [(relation73.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   clause44_holds S hbox hs,
   clause45_holds S hbox hs,
   clause46_holds S hs,
   clause47_holds S hs,
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,
   clause51_holds S hs,
   clause52_holds S hs,
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 43, 17],⟨areaIndex (0,5,7),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 33, 28],⟨areaIndex (4,7,9),false,(465223/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 32, 29],⟨areaIndex (5,7,9),false,(21113/31250)⟩⟩, .regular ⟨.polynomial 3,[57, 40, 54, 43, 11],⟨areaIndex (0,1,9),true,(23583/250000)⟩⟩,
   .regular ⟨.polynomial 3,[58, 41, 55, 44, 18],⟨areaIndex (1,2,5),true,(64153/500000)⟩⟩, .regular ⟨.polynomial 4,[59, 36, 53, 45, 17],⟨areaIndex (1,2,4),true,(96283/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[39, 33, 38, 35, 7],⟨areaIndex (2,5,7),true,(18369/125000)⟩⟩, .regular ⟨.polynomial 6,[55, 28, 53, 39, 9],⟨areaIndex (0,4,7),true,(71083/500000)⟩⟩,
   .regular ⟨.polynomial 7,[59, 37, 52, 3, 12],⟨areaIndex (0,2,5),true,(2498/15625)⟩⟩, .regular ⟨.polynomial 8,[0, 26, 53, 2, 9],⟨areaIndex (0,5,7),true,(42533/250000)⟩⟩,
   .regular ⟨.polynomial 9,[0, 26, 54, 28, 7],⟨areaIndex (0,5,8),true,(118949/1000000)⟩⟩, .regular ⟨.polynomial 10,[6, 28, 48, 4, 11],⟨areaIndex (1,5,7),true,(159911/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(159911/1000000)⟩, ⟨areaIndex (0,5,8),true,(118949/1000000)⟩, ⟨areaIndex (0,5,7),true,(42533/250000)⟩,
   ⟨areaIndex (0,2,5),true,(2498/15625)⟩, ⟨areaIndex (0,4,7),true,(71083/500000)⟩, ⟨areaIndex (2,5,7),true,(18369/125000)⟩,
   ⟨areaIndex (1,2,4),true,(96283/1000000)⟩, ⟨areaIndex (1,2,5),true,(64153/500000)⟩, ⟨areaIndex (0,1,9),true,(23583/250000)⟩,
   ⟨areaIndex (5,7,9),false,(21113/31250)⟩, ⟨areaIndex (4,7,9),false,(465223/1000000)⟩, ⟨areaIndex (0,5,7),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[0, 28, 49, 30, 9],⟨areaIndex (1,5,8),true,(58771/500000)⟩⟩, .regular ⟨.polynomial 12,[60, 30, 56, 36, 12],⟨areaIndex (3,7,9),true,(51063/500000)⟩⟩,
   .regular ⟨.polynomial 13,[6, 31, 57, 35, 13],⟨areaIndex (4,7,9),true,(129121/1000000)⟩⟩, .regular ⟨.polynomial 14,[11, 44, 59, 55, 19],⟨areaIndex (0,2,9),true,(135329/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[12, 33, 59, 53, 25],⟨areaIndex (1,7,9),true,(51617/500000)⟩⟩, .regular ⟨.polynomial 16,[1, 34, 60, 46, 26],⟨areaIndex (2,7,9),true,(11623/100000)⟩⟩,
   .regular ⟨.polynomial 17,[52, 37, 47, 42, 19],⟨areaIndex (3,5,9),true,(58453/500000)⟩⟩, .regular ⟨.polynomial 18,[51, 63, 4, 10, 1, 65, 20],⟨areaIndex (0,5,7),true,(180603/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[15, 63, 49, 70, 60, 0, 24],⟨areaIndex (0,2,7),true,(97087/1000000)⟩⟩, .regular ⟨.polynomial 20,[16, 63, 50, 70, 61, 10, 25],⟨areaIndex (0,2,8),true,(115961/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[55, 60, 43, 63, 54, 61, 29],⟨areaIndex (2,5,7),true,(19033/125000)⟩⟩, .regular ⟨.polynomial 22,[76, 55, 61, 71, 70, 17, 26],⟨areaIndex (0,1,7),true,(51259/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(51259/500000)⟩, ⟨areaIndex (2,5,7),true,(19033/125000)⟩, ⟨areaIndex (0,2,8),true,(115961/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(97087/1000000)⟩, ⟨areaIndex (0,5,7),true,(180603/1000000)⟩, ⟨areaIndex (3,5,9),true,(58453/500000)⟩,
   ⟨areaIndex (2,7,9),true,(11623/100000)⟩, ⟨areaIndex (1,7,9),true,(51617/500000)⟩, ⟨areaIndex (0,2,9),true,(135329/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(129121/1000000)⟩, ⟨areaIndex (3,7,9),true,(51063/500000)⟩, ⟨areaIndex (1,5,8),true,(58771/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[41, 72, 67, 57, 68, 56, 25],⟨areaIndex (0,5,7),true,(298601/1000000)⟩⟩, .regular ⟨.polynomial 23,[42, 73, 68, 58, 69, 57, 24],⟨areaIndex (2,4,9),true,(95671/250000)⟩⟩,
   .regular ⟨.polynomial 24,[43, 20, 9, 59, 63, 58, 27],⟨areaIndex (1,5,7),true,(193467/1000000)⟩⟩, .regular ⟨.polynomial 25,[4, 51, 44, 63, 9, 53, 27],⟨areaIndex (3,4,7),true,(119323/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[23, 14, 57, 66, 68, 51, 32],⟨areaIndex (2,3,7),true,(13479/125000)⟩⟩, .regular ⟨.polynomial 27,[24, 14, 66, 61, 69, 50, 29],⟨areaIndex (1,4,7),true,(497/4000)⟩⟩,
   .regular ⟨.polynomial 28,[83, 50, 69, 75, 81, 55, 41],⟨areaIndex (1,4,8),true,(112639/1000000)⟩⟩, .regular ⟨.polynomial 29,[63, 47, 13, 51, 5, 49, 29],⟨areaIndex (2,5,8),true,(59163/500000)⟩⟩,
   .regular ⟨.polynomial 30,[80, 49, 64, 76, 11, 51, 32],⟨areaIndex (0,4,7),true,(203569/1000000)⟩⟩, .regular ⟨.polynomial 31,[81, 49, 78, 62, 11, 52, 42],⟨areaIndex (2,4,8),true,(63577/500000)⟩⟩,
   .regular ⟨.polynomial 32,[25, 49, 78, 62, 18, 52, 34],⟨areaIndex (0,7,8),true,(106771/1000000)⟩⟩, .regular ⟨.polynomial 33,[11, 82, 73],⟨areaIndex (0,1,3),true,(144259/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(144259/500000)⟩, ⟨areaIndex (0,7,8),true,(106771/1000000)⟩, ⟨areaIndex (2,4,8),true,(63577/500000)⟩,
   ⟨areaIndex (0,4,7),true,(203569/1000000)⟩, ⟨areaIndex (2,5,8),true,(59163/500000)⟩, ⟨areaIndex (1,4,8),true,(112639/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(497/4000)⟩, ⟨areaIndex (2,3,7),true,(13479/125000)⟩, ⟨areaIndex (3,4,7),true,(119323/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(193467/1000000)⟩, ⟨areaIndex (2,4,9),true,(95671/250000)⟩, ⟨areaIndex (0,5,7),true,(298601/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[15, 83, 7],⟨areaIndex (0,2,3),true,(297919/1000000)⟩⟩, .regular ⟨.polynomial 35,[84, 80, 23],⟨areaIndex (0,3,9),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 36,[83, 27, 58],⟨areaIndex (0,4,5),true,(304949/1000000)⟩⟩, .regular ⟨.polynomial 37,[6, 82, 24],⟨areaIndex (0,4,9),true,(42569/100000)⟩⟩,
   .regular ⟨.polynomial 38,[15, 49, 83],⟨areaIndex (5,7,9),false,(61067/125000)⟩⟩, .regular ⟨.polynomial 39,[6, 84, 56],⟨areaIndex (0,8,9),true,(292771/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[80, 12, 14],⟨areaIndex (1,3,4),true,(336573/1000000)⟩⟩, .regular ⟨.polynomial 41,[12, 30, 63],⟨areaIndex (1,4,5),true,(323181/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[15, 76, 16],⟨areaIndex (2,3,4),true,(64031/200000)⟩⟩, .regular ⟨.polynomial 43,[11, 13, 65],⟨areaIndex (2,4,5),true,(4231/12500)⟩⟩,
   .regular ⟨.polynomial 44,[20],⟨areaIndex (2,4,5),false,(154329/250000)⟩⟩, .regular ⟨.polynomial 45,[76],⟨areaIndex (4,5,9),false,(153/500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(153/500)⟩, ⟨areaIndex (2,4,5),false,(154329/250000)⟩, ⟨areaIndex (2,4,5),true,(4231/12500)⟩,
   ⟨areaIndex (2,3,4),true,(64031/200000)⟩, ⟨areaIndex (1,4,5),true,(323181/1000000)⟩, ⟨areaIndex (1,3,4),true,(336573/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(292771/1000000)⟩, ⟨areaIndex (5,7,9),false,(61067/125000)⟩, ⟨areaIndex (0,4,9),true,(42569/100000)⟩,
   ⟨areaIndex (0,4,5),true,(304949/1000000)⟩, ⟨areaIndex (0,3,9),true,(144063/500000)⟩, ⟨areaIndex (0,2,3),true,(297919/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.support 46 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [69, 7] ⟨areaIndex (4,5,9),true,(72881/500000)⟩, .regular ⟨.polynomial 47,[10],⟨areaIndex (0,2,5),true,(304949/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[76],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 49,[5],⟨areaIndex (2,3,4),false,(8269/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[65, 23, 99, 31, 97, 18, 77],⟨areaIndex (4,7,8),true,(1511/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[63, 73, 42, 98, 17, 10, 92],⟨areaIndex (1,3,8),true,(86233/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[64, 74, 43, 99, 17, 9, 89],⟨areaIndex (2,3,8),true,(349207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[65, 75, 44, 100, 102, 27, 78],⟨areaIndex (3,7,8),true,(119539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[65, 73, 99, 31, 110, 51, 96],⟨areaIndex (1,2,7),true,(9673/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,9, true⟩,[66, 74, 100, 32, 19, 38],⟨areaIndex (3,7,9),true,(103687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[67, 75, 101, 33, 18, 9],⟨areaIndex (4,7,9),true,(18793/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[65, 82, 32, 97, 99, 93, 88],⟨areaIndex (2,7,9),true,(149447/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(149447/1000000)⟩, ⟨areaIndex (4,7,9),true,(18793/125000)⟩, ⟨areaIndex (3,7,9),true,(103687/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(9673/100000)⟩, ⟨areaIndex (3,7,8),true,(119539/1000000)⟩, ⟨areaIndex (2,3,8),true,(349207/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(86233/250000)⟩, ⟨areaIndex (4,7,8),true,(1511/15625)⟩, ⟨areaIndex (2,3,4),false,(8269/12500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(304949/1000000)⟩, ⟨areaIndex (4,5,9),true,(72881/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[66, 82, 47, 6, 100, 94, 89],⟨areaIndex (2,8,9),true,(151181/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[66, 81, 48, 30, 4, 93, 38],⟨areaIndex (2,7,8),true,(101029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[66, 79, 45, 35, 19, 88, 86],⟨areaIndex (3,4,7),true,(81869/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[11, 0, 95, 34, 117, 27, 115],⟨areaIndex (0,1,7),true,(127037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[13, 86, 32, 9, 27, 14],⟨areaIndex (0,2,8),true,(6251/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[66, 6, 5, 97, 15, 26, 109],⟨areaIndex (0,5,7),true,(90127/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[67, 7, 6, 98, 1, 111, 24],⟨areaIndex (0,7,8),true,(17017/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[68, 8, 7, 99, 62, 23, 104],⟨areaIndex (1,5,7),true,(253813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[69, 9, 8, 100, 22, 97],⟨areaIndex (2,5,7),true,(35357/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[70, 10, 9, 101, 22, 21],⟨areaIndex (4,5,7),false,(53899/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[70, 87, 10, 1, 25, 96, 94],⟨areaIndex (3,4,7),true,(33311/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[71, 87, 10, 39, 26, 97, 95],⟨areaIndex (3,4,8),true,(58759/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(58759/500000)⟩, ⟨areaIndex (3,4,7),true,(33311/200000)⟩, ⟨areaIndex (4,5,7),false,(53899/125000)⟩,
   ⟨areaIndex (2,5,7),true,(35357/200000)⟩, ⟨areaIndex (1,5,7),true,(253813/1000000)⟩, ⟨areaIndex (0,7,8),true,(17017/125000)⟩,
   ⟨areaIndex (0,5,7),true,(90127/250000)⟩, ⟨areaIndex (0,2,8),true,(6251/40000)⟩, ⟨areaIndex (0,1,7),true,(127037/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(81869/500000)⟩, ⟨areaIndex (2,7,8),true,(101029/1000000)⟩, ⟨areaIndex (2,8,9),true,(151181/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,7,9, false⟩,[2, 90, 19, 92, 13, 89],⟨areaIndex (7,8,9),true,(47499/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,0,5, true⟩,[32, 0, 89, 91, 7, 117],⟨areaIndex (0,5,8),true,(200741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[33, 1, 90, 92, 5, 103],⟨areaIndex (2,5,8),true,(82883/500000)⟩⟩, .regular ⟨.polynomial 50,[8, 93],⟨areaIndex (0,5,9),true,(367993/500000)⟩⟩,
   .regular ⟨.polynomial 51,[14, 94],⟨areaIndex (2,3,5),true,(700879/1000000)⟩⟩, .regular ⟨.polynomial 52,[15, 95],⟨areaIndex (2,5,9),true,(700879/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[14, 125, 116],⟨areaIndex (0,1,3),true,(313037/1000000)⟩⟩, .regular ⟨.polynomial 54,[126, 122, 21],⟨areaIndex (0,3,9),true,(289687/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[125, 6, 100],⟨areaIndex (0,4,5),true,(386741/1000000)⟩⟩, .regular ⟨.polynomial 0,[90, 15, 124],⟨areaIndex (5,7,9),false,(426629/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[53, 114, 11],⟨areaIndex (2,3,4),true,(367387/1000000)⟩⟩, .regular ⟨.polynomial 57,[49, 8, 103],⟨areaIndex (2,4,5),true,(1206/3125)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(1206/3125)⟩, ⟨areaIndex (2,3,4),true,(367387/1000000)⟩, ⟨areaIndex (5,7,9),false,(426629/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(386741/1000000)⟩, ⟨areaIndex (0,3,9),true,(289687/1000000)⟩, ⟨areaIndex (0,1,3),true,(313037/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(700879/1000000)⟩, ⟨areaIndex (2,3,5),true,(700879/1000000)⟩, ⟨areaIndex (0,5,9),true,(367993/500000)⟩,
   ⟨areaIndex (2,5,8),true,(82883/500000)⟩, ⟨areaIndex (0,5,8),true,(200741/1000000)⟩, ⟨areaIndex (7,8,9),true,(47499/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 58,[106, 28, 102],⟨areaIndex (3,5,7),true,(305539/1000000)⟩⟩, .regular ⟨.polynomial 59,[105, 32, 103],⟨areaIndex (4,5,7),true,(17669/62500)⟩⟩,
   .regular ⟨.polynomial 60,[104, 102, 13],⟨areaIndex (5,7,9),true,(140499/500000)⟩⟩, .regular ⟨.polynomial 61,[141, 9, 37, 127, 99],⟨areaIndex (1,2,5),true,(153001/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[4, 28, 120, 10, 89],⟨areaIndex (2,5,7),true,(37731/200000)⟩⟩, .regular ⟨.polynomial 6,[137, 3, 8, 121, 42],⟨areaIndex (0,4,7),true,(44073/200000)⟩⟩,
   .regular ⟨.polynomial 62,[40, 116, 9, 13, 43],⟨areaIndex (0,3,5),true,(485033/1000000)⟩⟩, .regular ⟨.polynomial 9,[25, 107, 15, 109, 9],⟨areaIndex (0,5,8),true,(119511/500000)⟩⟩,
   .regular ⟨.polynomial 63,[15, 108, 17, 73, 92],⟨areaIndex (3,5,8),true,(49071/500000)⟩⟩, .regular ⟨.polynomial 64,[4, 109, 15, 111, 11],⟨areaIndex (2,5,8),true,(193907/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[8, 110, 45, 112, 12],⟨areaIndex (4,5,8),true,(467/5000)⟩⟩, .regular ⟨.polynomial 12,[142, 8, 138, 10, 94],⟨areaIndex (3,7,9),true,(26837/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(26837/250000)⟩, ⟨areaIndex (4,5,8),true,(467/5000)⟩, ⟨areaIndex (2,5,8),true,(193907/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(49071/500000)⟩, ⟨areaIndex (0,5,8),true,(119511/500000)⟩, ⟨areaIndex (0,3,5),true,(485033/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(44073/200000)⟩, ⟨areaIndex (2,5,7),true,(37731/200000)⟩, ⟨areaIndex (1,2,5),true,(153001/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(140499/500000)⟩, ⟨areaIndex (4,5,7),true,(17669/62500)⟩, ⟨areaIndex (3,5,7),true,(305539/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 66,[8, 16, 18, 17, 136, 5, 100],⟨areaIndex (0,2,3),true,(321471/1000000)⟩⟩, .regular ⟨.polynomial 23,[10, 145, 140, 13, 21, 129, 96],⟨areaIndex (2,4,9),true,(16043/40000)⟩⟩,
   .regular ⟨.polynomial 67,[13, 64, 116, 15, 5, 130, 51],⟨areaIndex (3,7,8),true,(133067/1000000)⟩⟩, .regular ⟨.polynomial 68,[117, 1, 115, 131, 12, 65, 52],⟨areaIndex (7,8,9),true,(132313/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[3, 5, 23, 145, 50, 28, 111],⟨areaIndex (2,4,8),true,(14889/100000)⟩⟩, .regular ⟨.polynomial 70,[18, 14, 127, 41, 17, 5, 50],⟨areaIndex (4,7,9),true,(174819/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[147, 10, 7],⟨areaIndex (0,4,5),true,(212711/500000)⟩⟩, .regular ⟨.polynomial 37,[13, 146, 1],⟨areaIndex (0,4,9),true,(61023/125000)⟩⟩,
   .regular ⟨.polynomial 43,[3, 10, 9],⟨areaIndex (2,4,5),true,(436197/1000000)⟩⟩, .regular ⟨.polynomial 71,[12, 6, 123],⟨areaIndex (3,5,7),true,(324209/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[11, 53, 124],⟨areaIndex (4,5,7),true,(8847/31250)⟩⟩, .regular ⟨.polynomial 73,[125, 123, 7],⟨areaIndex (5,7,9),true,(318313/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(318313/1000000)⟩, ⟨areaIndex (4,5,7),true,(8847/31250)⟩, ⟨areaIndex (3,5,7),true,(324209/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(436197/1000000)⟩, ⟨areaIndex (0,4,9),true,(61023/125000)⟩, ⟨areaIndex (0,4,5),true,(212711/500000)⟩,
   ⟨areaIndex (4,7,9),true,(174819/1000000)⟩, ⟨areaIndex (2,4,8),true,(14889/100000)⟩, ⟨areaIndex (7,8,9),true,(132313/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(133067/1000000)⟩, ⟨areaIndex (2,4,9),true,(16043/40000)⟩, ⟨areaIndex (0,2,3),true,(321471/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 44,[3],⟨areaIndex (2,4,9),false,(563803/1000000)⟩⟩, .support 46 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [2, 27] ⟨areaIndex (4,5,9),true,(165039/1000000)⟩,
   .regular ⟨.polynomial 47,[7],⟨areaIndex (0,2,5),true,(212711/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,0,5, false⟩,[120, 3, 154, 45, 120],⟨areaIndex (0,5,7),false,(58603/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[121, 4, 155, 46, 8, 2],⟨areaIndex (4,7,9),true,(193997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[119, 7, 45, 151, 153, 147, 35],⟨areaIndex (2,7,9),true,(150093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[5, 1, 0, 146, 3, 11, 38],⟨areaIndex (0,5,7),true,(476649/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(476649/1000000)⟩, ⟨areaIndex (2,7,9),true,(150093/1000000)⟩, ⟨areaIndex (4,7,9),true,(193997/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(58603/125000)⟩, ⟨areaIndex (0,2,5),true,(212711/500000)⟩, ⟨areaIndex (4,5,9),true,(165039/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(563803/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 3)
    (index := areaIndex (0,5,7)) (low := (476649/1000000))
    (high := (58603/125000)) hb10
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppmpmppStage0
