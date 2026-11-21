module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpppmpmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppmpmpmStage0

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
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (3,5,7) true, Bracket.fact (1,4,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,4,9),false,(81402773/125000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (2,3,4),false,(330769523/500000000)⟩, ⟨areaIndex (1,8,9),false,(798694557237/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(218651/250000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(159782598889/200000000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(192442835187/250000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(611380160911/1000000000000)⟩,
   ⟨areaIndex (0,2,3),false,(857340143911/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(735009403951/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(167511/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(176983709727/500000000000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(133182822201/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (81402773/125000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (330769523/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (798694557237/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (735009403951/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (167511/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (176983709727/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (133182822201/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 1 3 2 4 5 7

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 2 4 0 1 3 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 2 4 0 5 7 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 4 1 3 5 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 3 5 0 2 4 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 3 5 1 2 4 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 4 8 0 1 3 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,1,3,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,5,7,9)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (1,3,4,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,4,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,5,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def terms17 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (0,1,3) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,4,5) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,5,9) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (2,3,4) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,4,5) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,5,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (2,8,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (3,5,7) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (3,5,9) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (4,5,7) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨5,0,4,8,9⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 0 8 2 3 4 5

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 1 3 0 2 5 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 4 7 1 2 3 5

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 4 8 0 2 3 5

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 4 8 0 3 5 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (0,2,3,7)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (0,4,5,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (2,3,4,7)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (2,4,5,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (4,5,8,9)

def clause48 : Clause := [(relation48.index facts false).getD []]

def terms49 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation50 : Relation := .fan (2,4,9) 7

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 2 3 4 5 7 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 2 4 3 5 8 9

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 5 9 2 3 4 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (3,5,8,9)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (1,3,4) 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (1,4,5) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 7 8 0 2 4 5

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (0,7,8,9)

def clause60 : Clause := [(relation60.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   clause17_holds S hbox hs,
   clause18_holds S hbox hs,
   clause19_holds S hbox hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   clause49_holds S hs,
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[59, 41, 56, 44, 13],⟨areaIndex (1,2,5),true,(49789/500000)⟩⟩, .regular ⟨.polynomial 1,[60, 32, 55, 43, 12],⟨areaIndex (1,2,4),true,(96283/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[46, 24, 43, 36, 4],⟨areaIndex (1,3,9),true,(93731/1000000)⟩⟩, .regular ⟨.polynomial 3,[44, 18, 42, 26, 3],⟨areaIndex (1,5,8),true,(111151/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[40, 19, 34, 27, 4],⟨areaIndex (2,5,8),true,(111151/1000000)⟩⟩, .regular ⟨.polynomial 5,[38, 45, 26, 49, 37, 46, 12],⟨areaIndex (2,5,7),true,(19033/125000)⟩⟩,
   .regular ⟨.polynomial 6,[64, 38, 46, 60, 57, 4, 9],⟨areaIndex (0,1,7),true,(51259/500000)⟩⟩, .regular ⟨.polynomial 7,[23, 61, 52, 40, 53, 39, 8],⟨areaIndex (0,5,7),true,(138237/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[49, 40, 32, 6, 48, 41, 11],⟨areaIndex (1,5,7),true,(185267/1000000)⟩⟩, .regular ⟨.polynomial 9,[63, 32, 57, 45, 61, 37, 19],⟨areaIndex (2,4,8),true,(1507/12500)⟩⟩,
   .regular ⟨.polynomial 10,[8, 34, 42, 51, 53, 38, 12],⟨areaIndex (1,4,7),true,(103639/1000000)⟩⟩, .regular ⟨.polynomial 11,[69, 31, 52, 59, 67, 37, 21],⟨areaIndex (1,4,8),true,(112639/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(112639/1000000)⟩, ⟨areaIndex (1,4,7),true,(103639/1000000)⟩, ⟨areaIndex (2,4,8),true,(1507/12500)⟩,
   ⟨areaIndex (1,5,7),true,(185267/1000000)⟩, ⟨areaIndex (0,5,7),true,(138237/1000000)⟩, ⟨areaIndex (0,1,7),true,(51259/500000)⟩,
   ⟨areaIndex (2,5,7),true,(19033/125000)⟩, ⟨areaIndex (2,5,8),true,(111151/1000000)⟩, ⟨areaIndex (1,5,8),true,(111151/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(93731/1000000)⟩, ⟨areaIndex (1,2,4),true,(96283/1000000)⟩, ⟨areaIndex (1,2,5),true,(49789/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[5, 63, 52],⟨areaIndex (0,1,3),true,(144259/500000)⟩⟩, .regular ⟨.polynomial 13,[5, 58, 29],⟨areaIndex (0,5,9),true,(324237/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[54, 3, 41],⟨areaIndex (1,3,4),true,(289639/1000000)⟩⟩, .regular ⟨.polynomial 15,[3, 11, 35],⟨areaIndex (1,4,5),true,(31679/100000)⟩⟩,
   .regular ⟨.polynomial 16,[10, 45, 32],⟨areaIndex (2,5,9),true,(42283/125000)⟩⟩, .regular ⟨.polynomial 17,[48],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 18,[37],⟨areaIndex (2,5,9),false,(721/1000)⟩⟩, .regular ⟨.polynomial 18,[2],⟨areaIndex (4,5,9),false,(82717/125000)⟩⟩,
   .regular ⟨.polynomial 19,[48],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 20,[70],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 21,[50],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 21,[59],⟨areaIndex (3,4,5),false,(153/500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,5,9),false,(82717/125000)⟩, ⟨areaIndex (2,5,9),false,(721/1000)⟩,
   ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,5,9),true,(42283/125000)⟩, ⟨areaIndex (1,4,5),true,(31679/100000)⟩,
   ⟨areaIndex (1,3,4),true,(289639/1000000)⟩, ⟨areaIndex (0,5,9),true,(324237/1000000)⟩, ⟨areaIndex (0,1,3),true,(144259/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[36, 59, 75, 77, 72, 14, 50],⟨areaIndex (4,7,8),true,(95989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[34, 45, 72, 73, 84, 23, 24],⟨areaIndex (1,2,8),true,(94191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[35, 46, 73, 74, 13, 11, 67],⟨areaIndex (1,3,8),true,(337641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[36, 47, 74, 75, 20, 16, 18],⟨areaIndex (1,7,8),true,(2253/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[37, 48, 75, 76, 79, 55, 52],⟨areaIndex (3,7,8),true,(115471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[38, 49, 76, 77, 79, 54, 51],⟨areaIndex (3,8,9),true,(137943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[38, 46, 75, 22, 89, 29, 72],⟨areaIndex (1,2,7),true,(18739/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[37, 55, 22, 71, 73, 65, 14],⟨areaIndex (2,7,9),true,(23207/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[37, 52, 28, 20, 1, 64, 26],⟨areaIndex (2,7,8),true,(50353/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[37, 47, 71, 5, 18, 59, 58],⟨areaIndex (3,4,7),true,(14487/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[37, 0, 66, 69, 93, 21, 91],⟨areaIndex (0,1,7),true,(25227/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[38, 1, 67, 70, 34, 76, 19],⟨areaIndex (1,5,7),true,(106839/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(106839/500000)⟩, ⟨areaIndex (0,1,7),true,(25227/200000)⟩, ⟨areaIndex (3,4,7),true,(14487/125000)⟩,
   ⟨areaIndex (2,7,8),true,(50353/500000)⟩, ⟨areaIndex (2,7,9),true,(23207/200000)⟩, ⟨areaIndex (1,2,7),true,(18739/200000)⟩,
   ⟨areaIndex (3,8,9),true,(137943/1000000)⟩, ⟨areaIndex (3,7,8),true,(115471/1000000)⟩, ⟨areaIndex (1,7,8),true,(2253/20000)⟩,
   ⟨areaIndex (1,3,8),true,(337641/1000000)⟩, ⟨areaIndex (1,2,8),true,(94191/1000000)⟩, ⟨areaIndex (4,7,8),true,(95989/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[39, 2, 68, 71, 10, 9, 24],⟨areaIndex (1,7,8),true,(2047/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[40, 3, 69, 72, 14, 65],⟨areaIndex (3,5,7),false,(9983/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[41, 4, 70, 73, 20, 14],⟨areaIndex (4,5,7),false,(5613/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[21, 59, 34, 29, 40, 20],⟨areaIndex (2,8,9),false,(617243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[41, 58, 8, 72, 18, 89, 26],⟨areaIndex (0,5,7),true,(14273/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 55, 9, 8, 78, 67, 66],⟨areaIndex (3,4,7),true,(1891/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 59, 13, 65, 78, 36],⟨areaIndex (2,5,8),true,(61591/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,3, true⟩,[22, 58, 13, 66, 49, 40],⟨areaIndex (1,3,8),false,(4657/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 61, 19, 64, 98, 22, 97],⟨areaIndex (0,2,8),true,(168047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[6, 62, 20, 65, 94, 4],⟨areaIndex (0,5,8),true,(93523/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 63],⟨areaIndex (1,3,5),true,(365429/500000)⟩⟩, .regular ⟨.polynomial 23,[14, 64],⟨areaIndex (2,3,5),true,(175139/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(175139/250000)⟩, ⟨areaIndex (1,3,5),true,(365429/500000)⟩, ⟨areaIndex (0,5,8),true,(93523/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(168047/1000000)⟩, ⟨areaIndex (1,3,8),false,(4657/6250)⟩, ⟨areaIndex (2,5,8),true,(61591/500000)⟩,
   ⟨areaIndex (3,4,7),true,(1891/15625)⟩, ⟨areaIndex (0,5,7),true,(14273/50000)⟩, ⟨areaIndex (2,8,9),false,(617243/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(5613/10000)⟩, ⟨areaIndex (3,5,7),false,(9983/15625)⟩, ⟨areaIndex (1,7,8),true,(2047/15625)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 24,[13, 99, 88],⟨areaIndex (0,1,3),true,(62427/200000)⟩⟩, .regular ⟨.polynomial 25,[97, 3, 69],⟨areaIndex (0,4,5),true,(279523/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 95, 66],⟨areaIndex (0,5,9),true,(23573/50000)⟩⟩, .regular ⟨.polynomial 27,[86, 83, 9],⟨areaIndex (2,3,4),true,(19189/62500)⟩⟩,
   .regular ⟨.polynomial 28,[42, 9, 72],⟨areaIndex (2,4,5),true,(168371/500000)⟩⟩, .regular ⟨.polynomial 29,[47, 21, 69],⟨areaIndex (2,5,9),true,(361299/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[21, 22, 68],⟨areaIndex (2,8,9),true,(309741/1000000)⟩⟩, .regular ⟨.polynomial 31,[78, 26, 72],⟨areaIndex (3,5,7),true,(301471/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[79, 26, 71],⟨areaIndex (3,5,9),true,(323943/1000000)⟩⟩, .regular ⟨.polynomial 33,[77, 32, 74],⟨areaIndex (4,5,7),true,(281989/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[117, 10, 36, 102, 70],⟨areaIndex (1,2,5),true,(106257/1000000)⟩⟩, .regular ⟨.polynomial 35,[0, 93, 101, 11, 40],⟨areaIndex (1,2,3),true,(26017/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(26017/250000)⟩, ⟨areaIndex (1,2,5),true,(106257/1000000)⟩, ⟨areaIndex (4,5,7),true,(281989/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(323943/1000000)⟩, ⟨areaIndex (3,5,7),true,(301471/1000000)⟩, ⟨areaIndex (2,8,9),true,(309741/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(361299/1000000)⟩, ⟨areaIndex (2,4,5),true,(168371/500000)⟩, ⟨areaIndex (2,3,4),true,(19189/62500)⟩,
   ⟨areaIndex (0,5,9),true,(23573/50000)⟩, ⟨areaIndex (0,4,5),true,(279523/1000000)⟩, ⟨areaIndex (0,1,3),true,(62427/200000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[0, 4, 100, 12, 66],⟨areaIndex (2,3,7),true,(97483/1000000)⟩⟩, .regular ⟨.polynomial 37,[11, 76, 10, 81, 41],⟨areaIndex (0,5,8),true,(52771/500000)⟩⟩,
   .regular ⟨.polynomial 38,[15, 79, 26, 85, 24],⟨areaIndex (1,5,8),true,(68743/500000)⟩⟩, .regular ⟨.polynomial 4,[15, 78, 9, 86, 42],⟨areaIndex (2,5,8),true,(125457/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[12, 2, 92, 19, 16, 112, 46],⟨areaIndex (0,3,8),true,(156981/1000000)⟩⟩, .regular ⟨.polynomial 40,[43, 105, 59, 16, 24, 5, 71],⟨areaIndex (0,2,7),true,(20841/200000)⟩⟩,
   .regular ⟨.polynomial 5,[13, 106, 8, 6, 98, 19, 73],⟨areaIndex (2,5,7),true,(161009/1000000)⟩⟩, .regular ⟨.polynomial 41,[7, 9, 20, 99, 8, 25, 44],⟨areaIndex (1,4,7),true,(1898/15625)⟩⟩,
   .regular ⟨.polynomial 11,[19, 88, 21, 116, 124, 94, 78],⟨areaIndex (1,4,8),true,(24007/200000)⟩⟩, .regular ⟨.polynomial 42,[124, 89, 21, 117, 47, 95, 79],⟨areaIndex (2,4,8),true,(26597/200000)⟩⟩,
   .regular ⟨.polynomial 43,[13, 118, 19, 96, 120, 90, 80],⟨areaIndex (4,8,9),true,(113527/1000000)⟩⟩, .regular ⟨.polynomial 44,[5, 122, 10],⟨areaIndex (0,2,3),true,(9209/31250)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(9209/31250)⟩, ⟨areaIndex (4,8,9),true,(113527/1000000)⟩, ⟨areaIndex (2,4,8),true,(26597/200000)⟩,
   ⟨areaIndex (1,4,8),true,(24007/200000)⟩, ⟨areaIndex (1,4,7),true,(1898/15625)⟩, ⟨areaIndex (2,5,7),true,(161009/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(20841/200000)⟩, ⟨areaIndex (0,3,8),true,(156981/1000000)⟩, ⟨areaIndex (2,5,8),true,(125457/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(68743/500000)⟩, ⟨areaIndex (0,5,8),true,(52771/500000)⟩, ⟨areaIndex (2,3,7),true,(97483/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[120, 10, 92],⟨areaIndex (0,4,5),true,(145771/500000)⟩⟩, .regular ⟨.polynomial 14,[113, 5, 31],⟨areaIndex (1,3,4),true,(41937/125000)⟩⟩,
   .regular ⟨.polynomial 15,[5, 11, 94],⟨areaIndex (1,4,5),true,(350521/1000000)⟩⟩, .regular ⟨.polynomial 46,[14, 107, 33],⟨areaIndex (2,3,4),true,(311507/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 12, 96],⟨areaIndex (2,4,5),true,(175721/500000)⟩⟩, .regular ⟨.polynomial 16,[10, 45, 93],⟨areaIndex (2,5,9),true,(92511/250000)⟩⟩,
   .regular ⟨.polynomial 48,[98, 7, 93],⟨areaIndex (4,5,9),true,(299527/1000000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (2,4,9),false,(324279/500000)⟩⟩,
   .regular ⟨.polynomial 18,[1],⟨areaIndex (2,5,9),false,(700473/1000000)⟩⟩, .regular ⟨.polynomial 18,[3],⟨areaIndex (4,5,9),false,(157489/250000)⟩⟩,
   .regular ⟨.polynomial 20,[9],⟨areaIndex (0,2,5),true,(145771/500000)⟩⟩, .regular ⟨.polynomial 21,[35],⟨areaIndex (3,4,5),false,(74861/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(74861/250000)⟩, ⟨areaIndex (0,2,5),true,(145771/500000)⟩, ⟨areaIndex (4,5,9),false,(157489/250000)⟩,
   ⟨areaIndex (2,5,9),false,(700473/1000000)⟩, ⟨areaIndex (2,4,9),false,(324279/500000)⟩, ⟨areaIndex (4,5,9),true,(299527/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(92511/250000)⟩, ⟨areaIndex (2,4,5),true,(175721/500000)⟩, ⟨areaIndex (2,3,4),true,(311507/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(350521/1000000)⟩, ⟨areaIndex (1,3,4),true,(41937/125000)⟩, ⟨areaIndex (0,4,5),true,(145771/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 49,[8],⟨areaIndex (2,4,5),false,(688493/1000000)⟩⟩, .regular ⟨.polynomial 49,[8],⟨areaIndex (2,3,4),false,(324279/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[98, 25, 137, 20, 134, 16, 112],⟨areaIndex (4,7,8),true,(97337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[97, 110, 25, 22, 146, 27, 28],⟨areaIndex (1,2,8),true,(96691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[97, 108, 26, 136, 39, 14, 41],⟨areaIndex (1,3,8),true,(182963/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[98, 109, 27, 137, 54, 21, 53],⟨areaIndex (1,7,8),true,(5327/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[99, 110, 28, 138, 18, 14, 42],⟨areaIndex (2,3,8),true,(346029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[100, 111, 29, 139, 25, 123, 24],⟨areaIndex (2,7,8),true,(10257/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[101, 112, 30, 140, 143, 50, 36],⟨areaIndex (3,7,8),true,(30507/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[102, 113, 31, 141, 143, 118, 36],⟨areaIndex (3,8,9),true,(143373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[50, 1, 4, 134, 136, 128, 39],⟨areaIndex (2,7,9),true,(120051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[99, 109, 133, 5, 21, 121, 120],⟨areaIndex (3,4,7),true,(30309/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(30309/250000)⟩, ⟨areaIndex (2,7,9),true,(120051/1000000)⟩, ⟨areaIndex (3,8,9),true,(143373/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(30507/250000)⟩, ⟨areaIndex (2,7,8),true,(10257/100000)⟩, ⟨areaIndex (2,3,8),true,(346029/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(5327/40000)⟩, ⟨areaIndex (1,3,8),true,(182963/500000)⟩, ⟨areaIndex (1,2,8),true,(96691/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(97337/1000000)⟩, ⟨areaIndex (2,3,4),false,(324279/500000)⟩, ⟨areaIndex (2,4,5),false,(688493/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 0, 128, 35, 37, 49, 21],⟨areaIndex (1,5,7),true,(29067/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[11, 1, 129, 36, 9, 8, 28],⟨areaIndex (1,7,8),true,(69403/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 2, 130, 37, 75, 126],⟨areaIndex (3,5,7),false,(313317/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[13, 3, 131, 38, 14, 15],⟨areaIndex (4,5,7),false,(26461/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[77, 44, 33, 39, 159, 51, 156],⟨areaIndex (0,1,7),true,(1319/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[78, 124, 37, 10, 41, 107],⟨areaIndex (1,3,8),false,(741011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[17, 122, 38, 32, 22, 21],⟨areaIndex (2,8,9),false,(119279/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[23, 121, 8, 135, 20, 30, 52],⟨areaIndex (0,5,7),true,(317341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 118, 9, 12, 28, 130, 129],⟨areaIndex (3,4,7),true,(127073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[6, 122, 12, 128, 57, 38],⟨areaIndex (2,5,8),true,(63933/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[6, 123, 19, 126, 160, 23, 40],⟨areaIndex (0,2,8),true,(182551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[25, 122, 36, 127, 34, 56],⟨areaIndex (0,5,8),true,(112641/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(112641/1000000)⟩, ⟨areaIndex (0,2,8),true,(182551/1000000)⟩, ⟨areaIndex (2,5,8),true,(63933/500000)⟩,
   ⟨areaIndex (3,4,7),true,(127073/1000000)⟩, ⟨areaIndex (0,5,7),true,(317341/1000000)⟩, ⟨areaIndex (2,8,9),false,(119279/200000)⟩,
   ⟨areaIndex (1,3,8),false,(741011/1000000)⟩, ⟨areaIndex (0,1,7),true,(1319/10000)⟩, ⟨areaIndex (4,5,7),false,(26461/50000)⟩,
   ⟨areaIndex (3,5,7),false,(313317/500000)⟩, ⟨areaIndex (1,7,8),true,(69403/500000)⟩, ⟨areaIndex (1,5,7),true,(29067/125000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[26, 123, 37, 128, 28, 27],⟨areaIndex (2,8,9),false,(589399/1000000)⟩⟩, .regular ⟨.polynomial 22,[11, 126],⟨areaIndex (1,3,5),true,(23083/31250)⟩⟩,
   .regular ⟨.polynomial 23,[18, 127],⟨areaIndex (2,3,5),true,(35121/50000)⟩⟩, .regular ⟨.polynomial 24,[10, 162, 151],⟨areaIndex (0,1,3),true,(3179/10000)⟩⟩,
   .regular ⟨.polynomial 25,[160, 4, 132],⟨areaIndex (0,4,5),true,(298641/1000000)⟩⟩, .regular ⟨.polynomial 26,[9, 158, 129],⟨areaIndex (0,5,9),true,(503341/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[53, 146, 9],⟨areaIndex (2,3,4),true,(79389/250000)⟩⟩, .regular ⟨.polynomial 28,[45, 9, 135],⟨areaIndex (2,4,5),true,(353851/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[148, 21, 134],⟨areaIndex (2,4,9),true,(306051/1000000)⟩⟩, .regular ⟨.polynomial 30,[25, 22, 131],⟨areaIndex (2,8,9),true,(315621/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[141, 25, 135],⟨areaIndex (3,5,7),true,(77007/250000)⟩⟩, .regular ⟨.polynomial 32,[142, 25, 134],⟨areaIndex (3,5,9),true,(329373/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(329373/1000000)⟩, ⟨areaIndex (3,5,7),true,(77007/250000)⟩, ⟨areaIndex (2,8,9),true,(315621/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(306051/1000000)⟩, ⟨areaIndex (2,4,5),true,(353851/1000000)⟩, ⟨areaIndex (2,3,4),true,(79389/250000)⟩,
   ⟨areaIndex (0,5,9),true,(503341/1000000)⟩, ⟨areaIndex (0,4,5),true,(298641/1000000)⟩, ⟨areaIndex (0,1,3),true,(3179/10000)⟩,
   ⟨areaIndex (2,3,5),true,(35121/50000)⟩, ⟨areaIndex (1,3,5),true,(23083/31250)⟩, ⟨areaIndex (2,8,9),false,(589399/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 33,[140, 33, 137],⟨areaIndex (4,5,7),true,(283337/1000000)⟩⟩, .regular ⟨.polynomial 34,[180, 10, 38, 61, 133],⟨areaIndex (1,2,5),true,(111583/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[0, 156, 164, 11, 41],⟨areaIndex (1,2,3),true,(108073/1000000)⟩⟩, .regular ⟨.polynomial 36,[0, 4, 163, 12, 129],⟨areaIndex (2,3,7),true,(99593/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 139, 10, 144, 42],⟨areaIndex (0,5,8),true,(29599/250000)⟩⟩, .regular ⟨.polynomial 38,[15, 142, 28, 148, 26],⟨areaIndex (1,5,8),true,(18017/125000)⟩⟩,
   .regular ⟨.polynomial 51,[15, 143, 59, 149, 27],⟨areaIndex (2,5,8),true,(128143/1000000)⟩⟩, .regular ⟨.polynomial 39,[12, 2, 155, 20, 16, 175, 42],⟨areaIndex (0,3,8),true,(174147/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[45, 168, 61, 16, 24, 5, 134],⟨areaIndex (0,2,7),true,(113711/1000000)⟩⟩, .regular ⟨.polynomial 5,[13, 169, 8, 6, 161, 19, 136],⟨areaIndex (2,5,7),true,(33101/200000)⟩⟩,
   .regular ⟨.polynomial 52,[9, 164, 146, 15, 51, 6, 107],⟨areaIndex (4,7,9),true,(47251/500000)⟩⟩, .regular ⟨.polynomial 53,[154, 14, 146, 16, 11, 61, 46],⟨areaIndex (3,8,9),true,(73927/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(73927/500000)⟩, ⟨areaIndex (4,7,9),true,(47251/500000)⟩, ⟨areaIndex (2,5,7),true,(33101/200000)⟩,
   ⟨areaIndex (0,2,7),true,(113711/1000000)⟩, ⟨areaIndex (0,3,8),true,(174147/1000000)⟩, ⟨areaIndex (2,5,8),true,(128143/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(18017/125000)⟩, ⟨areaIndex (0,5,8),true,(29599/250000)⟩, ⟨areaIndex (2,3,7),true,(99593/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(108073/1000000)⟩, ⟨areaIndex (1,2,5),true,(111583/1000000)⟩, ⟨areaIndex (4,5,7),true,(283337/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 41,[9, 11, 22, 164, 10, 27, 109],⟨areaIndex (1,4,7),true,(31283/250000)⟩⟩, .regular ⟨.polynomial 11,[21, 153, 23, 181, 189, 159, 143],⟨areaIndex (1,4,8),true,(30367/250000)⟩⟩,
   .regular ⟨.polynomial 42,[62, 154, 23, 182, 51, 160, 144],⟨areaIndex (2,4,8),true,(27233/200000)⟩⟩, .regular ⟨.polynomial 43,[15, 183, 21, 161, 185, 155, 145],⟨areaIndex (4,8,9),true,(117469/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[21, 152, 168, 16, 12, 57, 55],⟨areaIndex (3,4,7),true,(128477/1000000)⟩⟩, .regular ⟨.polynomial 44,[8, 188, 13],⟨areaIndex (0,2,3),true,(4786/15625)⟩⟩,
   .regular ⟨.polynomial 45,[186, 13, 158],⟨areaIndex (0,4,5),true,(76099/250000)⟩⟩, .regular ⟨.polynomial 14,[179, 6, 2],⟨areaIndex (1,3,4),true,(346609/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 14, 160],⟨areaIndex (1,4,5),true,(89651/250000)⟩⟩, .regular ⟨.polynomial 46,[17, 173, 4],⟨areaIndex (2,3,4),true,(32107/100000)⟩⟩,
   .regular ⟨.polynomial 47,[7, 15, 162],⟨areaIndex (2,4,5),true,(89327/250000)⟩⟩, .regular ⟨.polynomial 16,[13, 48, 159],⟨areaIndex (2,5,9),true,(94639/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(94639/250000)⟩, ⟨areaIndex (2,4,5),true,(89327/250000)⟩, ⟨areaIndex (2,3,4),true,(32107/100000)⟩,
   ⟨areaIndex (1,4,5),true,(89651/250000)⟩, ⟨areaIndex (1,3,4),true,(346609/1000000)⟩, ⟨areaIndex (0,4,5),true,(76099/250000)⟩,
   ⟨areaIndex (0,2,3),true,(4786/15625)⟩, ⟨areaIndex (3,4,7),true,(128477/1000000)⟩, ⟨areaIndex (4,8,9),true,(117469/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(27233/200000)⟩, ⟨areaIndex (1,4,8),true,(30367/250000)⟩, ⟨areaIndex (1,4,7),true,(31283/250000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 55,[167, 12, 159],⟨areaIndex (3,5,9),true,(166927/500000)⟩⟩, .regular ⟨.polynomial 48,[165, 9, 160],⟨areaIndex (4,5,9),true,(303469/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[3],⟨areaIndex (2,4,9),false,(160673/250000)⟩⟩, .regular ⟨.polynomial 18,[1],⟨areaIndex (2,5,9),false,(696531/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[4],⟨areaIndex (4,5,9),false,(155361/250000)⟩⟩, .regular ⟨.polynomial 20,[10],⟨areaIndex (0,2,5),true,(76099/250000)⟩⟩,
   .regular ⟨.polynomial 49,[8],⟨areaIndex (2,4,5),false,(67893/100000)⟩⟩, .regular ⟨.polynomial 49,[8],⟨areaIndex (2,3,4),false,(160673/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[164, 28, 203, 23, 200, 17, 178],⟨areaIndex (4,7,8),true,(48841/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[163, 176, 28, 25, 212, 30, 31],⟨areaIndex (1,2,8),true,(6169/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[163, 174, 29, 202, 42, 14, 44],⟨areaIndex (1,3,8),true,(373149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[164, 175, 30, 203, 54, 22, 58],⟨areaIndex (1,7,8),true,(5557/40000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(5557/40000)⟩, ⟨areaIndex (1,3,8),true,(373149/1000000)⟩, ⟨areaIndex (1,2,8),true,(6169/62500)⟩,
   ⟨areaIndex (4,7,8),true,(48841/500000)⟩, ⟨areaIndex (2,3,4),false,(160673/250000)⟩, ⟨areaIndex (2,4,5),false,(67893/100000)⟩,
   ⟨areaIndex (0,2,5),true,(76099/250000)⟩, ⟨areaIndex (4,5,9),false,(155361/250000)⟩, ⟨areaIndex (2,5,9),false,(696531/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(160673/250000)⟩, ⟨areaIndex (4,5,9),true,(303469/1000000)⟩, ⟨areaIndex (3,5,9),true,(166927/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[165, 176, 31, 204, 18, 14, 45],⟨areaIndex (2,3,8),true,(356431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[166, 177, 32, 205, 28, 189, 27],⟨areaIndex (2,7,8),true,(104261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[167, 178, 33, 206, 209, 21, 39],⟨areaIndex (3,7,8),true,(24887/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[167, 175, 204, 55, 218, 37, 201],⟨areaIndex (1,2,7),true,(94963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[58, 1, 4, 200, 202, 194, 42],⟨areaIndex (2,7,9),true,(120939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 24, 193, 37, 39, 51, 20],⟨areaIndex (1,5,7),true,(240601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[10, 25, 194, 38, 8, 7, 28],⟨areaIndex (1,7,8),true,(17743/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 26, 195, 39, 140, 191],⟨areaIndex (3,5,7),false,(77599/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[141, 45, 34, 40, 223, 52, 220],⟨areaIndex (0,1,7),true,(67019/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[142, 188, 38, 8, 42, 171],⟨areaIndex (1,3,8),false,(184417/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[19, 35, 5, 198, 16, 27, 52],⟨areaIndex (0,5,7),true,(5206/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[58, 181, 6, 9, 25, 193, 192],⟨areaIndex (3,4,7),true,(64493/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(64493/500000)⟩, ⟨areaIndex (0,5,7),true,(5206/15625)⟩, ⟨areaIndex (1,3,8),false,(184417/250000)⟩,
   ⟨areaIndex (0,1,7),true,(67019/500000)⟩, ⟨areaIndex (3,5,7),false,(77599/125000)⟩, ⟨areaIndex (1,7,8),true,(17743/125000)⟩,
   ⟨areaIndex (1,5,7),true,(240601/1000000)⟩, ⟨areaIndex (2,7,9),true,(120939/1000000)⟩, ⟨areaIndex (1,2,7),true,(94963/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(24887/200000)⟩, ⟨areaIndex (2,7,8),true,(104261/1000000)⟩, ⟨areaIndex (2,3,8),true,(356431/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[4, 185, 9, 191, 45, 46, 8],⟨areaIndex (1,2,8),true,(50129/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 186, 10, 192, 59, 7],⟨areaIndex (1,5,8),true,(146701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[6, 187, 11, 193, 59, 40],⟨areaIndex (2,5,8),true,(65011/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[22, 186, 35, 191, 32, 57],⟨areaIndex (0,5,8),true,(120879/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 189],⟨areaIndex (1,3,5),true,(370897/500000)⟩⟩, .regular ⟨.polynomial 23,[15, 190],⟨areaIndex (2,3,5),true,(704111/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[9, 225, 214],⟨areaIndex (0,1,3),true,(160019/500000)⟩⟩, .regular ⟨.polynomial 25,[223, 3, 195],⟨areaIndex (0,4,5),true,(306879/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 221, 192],⟨areaIndex (0,5,9),true,(32449/62500)⟩⟩, .regular ⟨.polynomial 56,[217, 44, 9],⟨areaIndex (1,3,4),true,(173559/500000)⟩⟩,
   .regular ⟨.polynomial 57,[44, 8, 198],⟨areaIndex (1,4,5),true,(361169/1000000)⟩⟩, .regular ⟨.polynomial 27,[55, 211, 11],⟨areaIndex (2,3,4),true,(321579/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(321579/1000000)⟩, ⟨areaIndex (1,4,5),true,(361169/1000000)⟩, ⟨areaIndex (1,3,4),true,(173559/500000)⟩,
   ⟨areaIndex (0,5,9),true,(32449/62500)⟩, ⟨areaIndex (0,4,5),true,(306879/1000000)⟩, ⟨areaIndex (0,1,3),true,(160019/500000)⟩,
   ⟨areaIndex (2,3,5),true,(704111/1000000)⟩, ⟨areaIndex (1,3,5),true,(370897/500000)⟩, ⟨areaIndex (0,5,8),true,(120879/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(65011/500000)⟩, ⟨areaIndex (1,5,8),true,(146701/1000000)⟩, ⟨areaIndex (1,2,8),true,(50129/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 28,[45, 9, 200],⟨areaIndex (2,4,5),true,(359187/1000000)⟩⟩, .regular ⟨.polynomial 50,[213, 20, 50],⟨areaIndex (2,4,9),true,(308441/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[24, 21, 196],⟨areaIndex (2,8,9),true,(1591/5000)⟩⟩, .regular ⟨.polynomial 31,[206, 24, 200],⟨areaIndex (3,5,7),true,(62087/200000)⟩⟩,
   .regular ⟨.polynomial 33,[204, 31, 201],⟨areaIndex (4,5,7),true,(141841/500000)⟩⟩, .regular ⟨.polynomial 58,[10, 6, 241, 7, 191],⟨areaIndex (0,1,4),true,(149337/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[245, 12, 36, 63, 198],⟨areaIndex (1,2,5),true,(114749/1000000)⟩⟩, .regular ⟨.polynomial 35,[0, 221, 229, 13, 39],⟨areaIndex (1,2,3),true,(109333/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[0, 4, 228, 14, 194],⟨areaIndex (2,3,7),true,(10041/100000)⟩⟩, .regular ⟨.polynomial 37,[13, 204, 12, 209, 40],⟨areaIndex (0,5,8),true,(123621/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[17, 207, 28, 213, 26],⟨areaIndex (1,5,8),true,(147171/1000000)⟩⟩, .regular ⟨.polynomial 51,[17, 208, 61, 214, 27],⟨areaIndex (2,5,8),true,(5211/40000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(5211/40000)⟩, ⟨areaIndex (1,5,8),true,(147171/1000000)⟩, ⟨areaIndex (0,5,8),true,(123621/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(10041/100000)⟩, ⟨areaIndex (1,2,3),true,(109333/1000000)⟩, ⟨areaIndex (1,2,5),true,(114749/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(149337/1000000)⟩, ⟨areaIndex (4,5,7),true,(141841/500000)⟩, ⟨areaIndex (3,5,7),true,(62087/200000)⟩,
   ⟨areaIndex (2,8,9),true,(1591/5000)⟩, ⟨areaIndex (2,4,9),true,(308441/1000000)⟩, ⟨areaIndex (2,4,5),true,(359187/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 40,[42, 232, 62, 17, 25, 4, 198],⟨areaIndex (0,2,7),true,(118873/1000000)⟩⟩, .regular ⟨.polynomial 5,[12, 233, 8, 5, 225, 20, 200],⟨areaIndex (2,5,7),true,(33397/200000)⟩⟩,
   .regular ⟨.polynomial 52,[9, 228, 210, 14, 48, 5, 171],⟨areaIndex (4,7,9),true,(11957/125000)⟩⟩, .regular ⟨.polynomial 53,[218, 13, 210, 15, 50, 60, 44],⟨areaIndex (3,8,9),true,(153257/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[8, 11, 23, 228, 9, 28, 173],⟨areaIndex (1,4,7),true,(5063/40000)⟩⟩, .regular ⟨.polynomial 11,[22, 217, 24, 245, 253, 223, 207],⟨areaIndex (1,4,8),true,(4881/40000)⟩⟩,
   .regular ⟨.polynomial 42,[60, 218, 24, 246, 48, 224, 208],⟨areaIndex (2,4,8),true,(138929/1000000)⟩⟩, .regular ⟨.polynomial 43,[54, 247, 22, 225, 249, 219, 209],⟨areaIndex (4,8,9),true,(119617/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[20, 216, 232, 55, 11, 54, 52],⟨areaIndex (3,4,7),true,(131259/1000000)⟩⟩, .regular ⟨.polynomial 44,[8, 252, 12],⟨areaIndex (0,2,3),true,(312283/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[250, 12, 222],⟨areaIndex (0,4,5),true,(309621/1000000)⟩⟩, .regular ⟨.polynomial 14,[243, 6, 2],⟨areaIndex (1,3,4),true,(175417/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(175417/500000)⟩, ⟨areaIndex (0,4,5),true,(309621/1000000)⟩, ⟨areaIndex (0,2,3),true,(312283/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(131259/1000000)⟩, ⟨areaIndex (4,8,9),true,(119617/1000000)⟩, ⟨areaIndex (2,4,8),true,(138929/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(4881/40000)⟩, ⟨areaIndex (1,4,7),true,(5063/40000)⟩, ⟨areaIndex (3,8,9),true,(153257/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(11957/125000)⟩, ⟨areaIndex (2,5,7),true,(33397/200000)⟩, ⟨areaIndex (0,2,7),true,(118873/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 15,[6, 13, 224],⟨areaIndex (1,4,5),true,(90549/250000)⟩⟩, .regular ⟨.polynomial 46,[16, 237, 4],⟨areaIndex (2,3,4),true,(324669/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[7, 14, 226],⟨areaIndex (2,4,5),true,(90551/250000)⟩⟩, .regular ⟨.polynomial 16,[13, 46, 223],⟨areaIndex (2,5,9),true,(95231/250000)⟩⟩,
   .regular ⟨.polynomial 55,[231, 12, 223],⟨areaIndex (3,5,9),true,(339257/1000000)⟩⟩, .regular ⟨.polynomial 48,[229, 9, 224],⟨areaIndex (4,5,9),true,(305617/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[3],⟨areaIndex (2,4,9),false,(159449/250000)⟩⟩, .regular ⟨.polynomial 18,[1],⟨areaIndex (2,5,9),false,(694383/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[4],⟨areaIndex (4,5,9),false,(154769/250000)⟩⟩, .regular ⟨.polynomial 20,[10],⟨areaIndex (0,2,5),true,(309621/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[8],⟨areaIndex (2,4,5),false,(675331/1000000)⟩⟩, .regular ⟨.polynomial 49,[8],⟨areaIndex (2,3,4),false,(159449/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(159449/250000)⟩, ⟨areaIndex (2,4,5),false,(675331/1000000)⟩, ⟨areaIndex (0,2,5),true,(309621/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(154769/250000)⟩, ⟨areaIndex (2,5,9),false,(694383/1000000)⟩, ⟨areaIndex (2,4,9),false,(159449/250000)⟩,
   ⟨areaIndex (4,5,9),true,(305617/1000000)⟩, ⟨areaIndex (3,5,9),true,(339257/1000000)⟩, ⟨areaIndex (2,5,9),true,(95231/250000)⟩,
   ⟨areaIndex (2,4,5),true,(90551/250000)⟩, ⟨areaIndex (2,3,4),true,(324669/1000000)⟩, ⟨areaIndex (1,4,5),true,(90549/250000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[228, 27, 267, 23, 264, 17, 242],⟨areaIndex (4,7,8),true,(48991/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[226, 237, 27, 265, 42, 13, 44],⟨areaIndex (1,3,8),true,(187969/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[227, 238, 28, 266, 16, 12, 44],⟨areaIndex (2,3,8),true,(36161/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[228, 239, 29, 267, 26, 251, 25],⟨areaIndex (2,7,8),true,(13133/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[229, 240, 30, 268, 271, 19, 36],⟨areaIndex (3,7,8),true,(125413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[229, 237, 266, 54, 280, 34, 263],⟨areaIndex (1,2,7),true,(47649/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[56, 1, 59, 262, 264, 256, 39],⟨areaIndex (2,7,9),true,(121391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 22, 255, 34, 282, 48, 37],⟨areaIndex (0,1,7),true,(67487/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 23, 256, 35, 37, 51, 19],⟨areaIndex (1,5,7),true,(245137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 24, 257, 36, 56, 7, 27],⟨areaIndex (1,7,8),true,(143883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 25, 258, 37, 203, 254],⟨areaIndex (3,5,7),false,(308657/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[204, 250, 35, 8, 39, 233],⟨areaIndex (1,3,8),false,(735211/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(735211/1000000)⟩, ⟨areaIndex (3,5,7),false,(308657/500000)⟩, ⟨areaIndex (1,7,8),true,(143883/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(245137/1000000)⟩, ⟨areaIndex (0,1,7),true,(67487/500000)⟩, ⟨areaIndex (2,7,9),true,(121391/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(47649/500000)⟩, ⟨areaIndex (3,7,8),true,(125413/1000000)⟩, ⟨areaIndex (2,7,8),true,(13133/125000)⟩,
   ⟨areaIndex (2,3,8),true,(36161/100000)⟩, ⟨areaIndex (1,3,8),true,(187969/500000)⟩, ⟨areaIndex (4,7,8),true,(48991/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[17, 33, 5, 260, 14, 25, 51],⟨areaIndex (0,5,7),true,(170089/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 246, 8, 252, 41, 42, 7],⟨areaIndex (1,2,8),true,(25341/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 247, 9, 253, 57, 5],⟨areaIndex (1,5,8),true,(148683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 248, 10, 254, 57, 37],⟨areaIndex (2,5,8),true,(4101/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[19, 247, 32, 252, 29, 55],⟨areaIndex (0,5,8),true,(62253/500000)⟩⟩, .regular ⟨.polynomial 22,[7, 250],⟨areaIndex (1,3,5),true,(743733/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[14, 251],⟨areaIndex (2,3,5),true,(352457/500000)⟩⟩, .regular ⟨.polynomial 24,[11, 286, 275],⟨areaIndex (0,1,3),true,(160487/500000)⟩⟩,
   .regular ⟨.polynomial 25,[284, 3, 256],⟨areaIndex (0,4,5),true,(155253/500000)⟩⟩, .regular ⟨.polynomial 26,[8, 282, 253],⟨areaIndex (0,5,9),true,(263089/500000)⟩⟩,
   .regular ⟨.polynomial 57,[40, 7, 258],⟨areaIndex (1,4,5),true,(90927/250000)⟩⟩, .regular ⟨.polynomial 28,[40, 7, 259],⟨areaIndex (2,4,5),true,(363161/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(363161/1000000)⟩, ⟨areaIndex (1,4,5),true,(90927/250000)⟩, ⟨areaIndex (0,5,9),true,(263089/500000)⟩,
   ⟨areaIndex (0,4,5),true,(155253/500000)⟩, ⟨areaIndex (0,1,3),true,(160487/500000)⟩, ⟨areaIndex (2,3,5),true,(352457/500000)⟩,
   ⟨areaIndex (1,3,5),true,(743733/1000000)⟩, ⟨areaIndex (0,5,8),true,(62253/500000)⟩, ⟨areaIndex (2,5,8),true,(4101/31250)⟩,
   ⟨areaIndex (1,5,8),true,(148683/1000000)⟩, ⟨areaIndex (1,2,8),true,(25341/250000)⟩, ⟨areaIndex (0,5,7),true,(170089/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 50,[272, 17, 45],⟨areaIndex (2,4,9),true,(310047/1000000)⟩⟩, .regular ⟨.polynomial 30,[21, 18, 255],⟨areaIndex (2,8,9),true,(63891/200000)⟩⟩,
   .regular ⟨.polynomial 31,[265, 21, 259],⟨areaIndex (3,5,7),true,(311413/1000000)⟩⟩, .regular ⟨.polynomial 33,[263, 26, 260],⟨areaIndex (4,5,7),true,(141991/500000)⟩⟩,
   .regular ⟨.polynomial 58,[8, 5, 300, 40, 250],⟨areaIndex (0,1,4),true,(150851/1000000)⟩⟩, .regular ⟨.polynomial 34,[304, 10, 31, 57, 257],⟨areaIndex (1,2,5),true,(2319/20000)⟩⟩,
   .regular ⟨.polynomial 35,[0, 280, 288, 11, 34],⟨areaIndex (1,2,3),true,(109939/1000000)⟩⟩, .regular ⟨.polynomial 36,[0, 4, 287, 12, 253],⟨areaIndex (2,3,7),true,(6299/62500)⟩⟩,
   .regular ⟨.polynomial 37,[11, 263, 10, 268, 35],⟨areaIndex (0,5,8),true,(125689/1000000)⟩⟩, .regular ⟨.polynomial 38,[15, 266, 24, 272, 22],⟨areaIndex (1,5,8),true,(5959/40000)⟩⟩,
   .regular ⟨.polynomial 51,[15, 267, 56, 273, 23],⟨areaIndex (2,5,8),true,(131353/1000000)⟩⟩, .regular ⟨.polynomial 40,[37, 291, 57, 15, 22, 4, 257],⟨areaIndex (0,2,7),true,(6049/50000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(6049/50000)⟩, ⟨areaIndex (2,5,8),true,(131353/1000000)⟩, ⟨areaIndex (1,5,8),true,(5959/40000)⟩,
   ⟨areaIndex (0,5,8),true,(125689/1000000)⟩, ⟨areaIndex (2,3,7),true,(6299/62500)⟩, ⟨areaIndex (1,2,3),true,(109939/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(2319/20000)⟩, ⟨areaIndex (0,1,4),true,(150851/1000000)⟩, ⟨areaIndex (4,5,7),true,(141991/500000)⟩,
   ⟨areaIndex (3,5,7),true,(311413/1000000)⟩, ⟨areaIndex (2,8,9),true,(63891/200000)⟩, ⟨areaIndex (2,4,9),true,(310047/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 5,[12, 292, 8, 5, 284, 18, 259],⟨areaIndex (2,5,7),true,(16793/100000)⟩⟩, .regular ⟨.polynomial 52,[9, 287, 269, 47, 43, 5, 230],⟨areaIndex (4,7,9),true,(6023/62500)⟩⟩,
   .regular ⟨.polynomial 53,[277, 13, 269, 48, 45, 55, 39],⟨areaIndex (3,8,9),true,(78599/500000)⟩⟩, .regular ⟨.polynomial 41,[8, 11, 21, 287, 9, 54, 232],⟨areaIndex (1,4,7),true,(127461/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[20, 276, 22, 304, 312, 282, 266],⟨areaIndex (1,4,8),true,(122329/1000000)⟩⟩, .regular ⟨.polynomial 42,[55, 277, 22, 305, 43, 283, 267],⟨areaIndex (2,4,8),true,(70099/500000)⟩⟩,
   .regular ⟨.polynomial 43,[49, 306, 20, 284, 308, 278, 268],⟨areaIndex (4,8,9),true,(120927/1000000)⟩⟩, .regular ⟨.polynomial 54,[53, 275, 291, 50, 11, 49, 47],⟨areaIndex (3,4,7),true,(66639/500000)⟩⟩,
   .regular ⟨.polynomial 44,[8, 311, 12],⟨areaIndex (0,2,3),true,(78691/250000)⟩⟩, .regular ⟨.polynomial 45,[309, 12, 281],⟨areaIndex (0,4,5),true,(311689/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[302, 6, 2],⟨areaIndex (1,3,4),true,(353739/1000000)⟩⟩, .regular ⟨.polynomial 15,[6, 13, 283],⟨areaIndex (1,4,5),true,(22769/62500)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(22769/62500)⟩, ⟨areaIndex (1,3,4),true,(353739/1000000)⟩, ⟨areaIndex (0,4,5),true,(311689/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(78691/250000)⟩, ⟨areaIndex (3,4,7),true,(66639/500000)⟩, ⟨areaIndex (4,8,9),true,(120927/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(70099/500000)⟩, ⟨areaIndex (1,4,8),true,(122329/1000000)⟩, ⟨areaIndex (1,4,7),true,(127461/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(78599/500000)⟩, ⟨areaIndex (4,7,9),true,(6023/62500)⟩, ⟨areaIndex (2,5,7),true,(16793/100000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 46,[16, 296, 4],⟨areaIndex (2,3,4),true,(163531/500000)⟩⟩, .regular ⟨.polynomial 47,[7, 14, 285],⟨areaIndex (2,4,5),true,(364551/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[13, 43, 282],⟨areaIndex (2,5,9),true,(382321/1000000)⟩⟩, .regular ⟨.polynomial 55,[290, 12, 282],⟨areaIndex (3,5,9),true,(171599/500000)⟩⟩,
   .regular ⟨.polynomial 48,[288, 9, 283],⟨areaIndex (4,5,9),true,(306927/1000000)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (2,4,9),false,(635449/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[1],⟨areaIndex (2,5,9),false,(693073/1000000)⟩⟩, .regular ⟨.polynomial 18,[4],⟨areaIndex (4,5,9),false,(617679/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[10],⟨areaIndex (0,2,5),true,(311689/1000000)⟩⟩, .regular ⟨.polynomial 49,[8],⟨areaIndex (2,4,5),false,(336469/500000)⟩⟩,
   .regular ⟨.polynomial 49,[8],⟨areaIndex (2,3,4),false,(635449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[287, 27, 326, 23, 323, 17, 301],⟨areaIndex (4,7,8),true,(98119/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(98119/1000000)⟩, ⟨areaIndex (2,3,4),false,(635449/1000000)⟩, ⟨areaIndex (2,4,5),false,(336469/500000)⟩,
   ⟨areaIndex (0,2,5),true,(311689/1000000)⟩, ⟨areaIndex (4,5,9),false,(617679/1000000)⟩, ⟨areaIndex (2,5,9),false,(693073/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(635449/1000000)⟩, ⟨areaIndex (4,5,9),true,(306927/1000000)⟩, ⟨areaIndex (3,5,9),true,(171599/500000)⟩,
   ⟨areaIndex (2,5,9),true,(382321/1000000)⟩, ⟨areaIndex (2,4,5),true,(364551/1000000)⟩, ⟨areaIndex (2,3,4),true,(163531/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[285, 296, 27, 324, 40, 13, 42],⟨areaIndex (1,3,8),true,(377399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[286, 297, 28, 325, 16, 12, 42],⟨areaIndex (2,3,8),true,(90977/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[287, 298, 29, 326, 26, 310, 25],⟨areaIndex (2,7,8),true,(105433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[288, 299, 30, 327, 330, 19, 36],⟨areaIndex (3,7,8),true,(31491/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[288, 296, 325, 51, 339, 34, 322],⟨areaIndex (1,2,7),true,(3817/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[53, 1, 55, 321, 323, 315, 39],⟨areaIndex (2,7,9),true,(24329/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 22, 314, 34, 341, 46, 37],⟨areaIndex (0,1,7),true,(6777/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 23, 315, 35, 37, 49, 19],⟨areaIndex (1,5,7),true,(247217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 24, 316, 36, 54, 7, 27],⟨areaIndex (1,7,8),true,(145087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 25, 317, 37, 262, 313],⟨areaIndex (3,5,7),false,(123131/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[263, 309, 35, 8, 39, 292],⟨areaIndex (1,3,8),false,(183493/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[17, 33, 5, 319, 14, 25, 49],⟨areaIndex (0,5,7),true,(8577/25000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(8577/25000)⟩, ⟨areaIndex (1,3,8),false,(183493/250000)⟩, ⟨areaIndex (3,5,7),false,(123131/200000)⟩,
   ⟨areaIndex (1,7,8),true,(145087/1000000)⟩, ⟨areaIndex (1,5,7),true,(247217/1000000)⟩, ⟨areaIndex (0,1,7),true,(6777/50000)⟩,
   ⟨areaIndex (2,7,9),true,(24329/200000)⟩, ⟨areaIndex (1,2,7),true,(3817/40000)⟩, ⟨areaIndex (3,7,8),true,(31491/250000)⟩,
   ⟨areaIndex (2,7,8),true,(105433/1000000)⟩, ⟨areaIndex (2,3,8),true,(90977/250000)⟩, ⟨areaIndex (1,3,8),true,(377399/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 305, 8, 311, 41, 42, 7],⟨areaIndex (1,2,8),true,(12727/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 306, 9, 312, 55, 5],⟨areaIndex (1,5,8),true,(149691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 307, 10, 313, 55, 37],⟨areaIndex (2,5,8),true,(2637/20000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[19, 306, 32, 311, 29, 53],⟨areaIndex (0,5,8),true,(15769/125000)⟩⟩,
   .regular ⟨.polynomial 22,[7, 309],⟨areaIndex (1,3,5),true,(744937/1000000)⟩⟩, .regular ⟨.polynomial 23,[14, 310],⟨areaIndex (2,3,5),true,(705283/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[11, 345, 334],⟨areaIndex (0,1,3),true,(16077/50000)⟩⟩, .regular ⟨.polynomial 25,[343, 3, 315],⟨areaIndex (0,4,5),true,(39019/125000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 341, 312],⟨areaIndex (0,5,9),true,(13227/25000)⟩⟩, .regular ⟨.polynomial 57,[40, 7, 317],⟨areaIndex (1,4,5),true,(18251/50000)⟩⟩,
   .regular ⟨.polynomial 28,[40, 7, 318],⟨areaIndex (2,4,5),true,(45631/125000)⟩⟩, .regular ⟨.polynomial 50,[331, 17, 45],⟨areaIndex (2,4,9),true,(311013/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(311013/1000000)⟩, ⟨areaIndex (2,4,5),true,(45631/125000)⟩, ⟨areaIndex (1,4,5),true,(18251/50000)⟩,
   ⟨areaIndex (0,5,9),true,(13227/25000)⟩, ⟨areaIndex (0,4,5),true,(39019/125000)⟩, ⟨areaIndex (0,1,3),true,(16077/50000)⟩,
   ⟨areaIndex (2,3,5),true,(705283/1000000)⟩, ⟨areaIndex (1,3,5),true,(744937/1000000)⟩, ⟨areaIndex (0,5,8),true,(15769/125000)⟩,
   ⟨areaIndex (2,5,8),true,(2637/20000)⟩, ⟨areaIndex (1,5,8),true,(149691/1000000)⟩, ⟨areaIndex (1,2,8),true,(12727/125000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 30,[21, 18, 314],⟨areaIndex (2,8,9),true,(160039/500000)⟩⟩, .regular ⟨.polynomial 31,[324, 21, 318],⟨areaIndex (3,5,7),true,(77991/250000)⟩⟩,
   .regular ⟨.polynomial 33,[322, 26, 319],⟨areaIndex (4,5,7),true,(284119/1000000)⟩⟩, .regular ⟨.polynomial 58,[8, 5, 359, 40, 309],⟨areaIndex (0,1,4),true,(151757/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[363, 10, 31, 57, 316],⟨areaIndex (1,2,5),true,(58237/500000)⟩⟩, .regular ⟨.polynomial 35,[0, 339, 347, 11, 34],⟨areaIndex (1,2,3),true,(110267/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[0, 4, 346, 12, 312],⟨areaIndex (2,3,7),true,(100983/1000000)⟩⟩, .regular ⟨.polynomial 37,[11, 322, 10, 327, 35],⟨areaIndex (0,5,8),true,(63329/500000)⟩⟩,
   .regular ⟨.polynomial 38,[15, 325, 24, 331, 22],⟨areaIndex (1,5,8),true,(149873/1000000)⟩⟩, .regular ⟨.polynomial 51,[15, 326, 56, 332, 23],⟨areaIndex (2,5,8),true,(65953/500000)⟩⟩,
   .regular ⟨.polynomial 40,[37, 350, 57, 15, 22, 4, 316],⟨areaIndex (0,2,7),true,(122013/1000000)⟩⟩, .regular ⟨.polynomial 5,[12, 351, 8, 5, 343, 18, 318],⟨areaIndex (2,5,7),true,(6737/40000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(6737/40000)⟩, ⟨areaIndex (0,2,7),true,(122013/1000000)⟩, ⟨areaIndex (2,5,8),true,(65953/500000)⟩,
   ⟨areaIndex (1,5,8),true,(149873/1000000)⟩, ⟨areaIndex (0,5,8),true,(63329/500000)⟩, ⟨areaIndex (2,3,7),true,(100983/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(110267/1000000)⟩, ⟨areaIndex (1,2,5),true,(58237/500000)⟩, ⟨areaIndex (0,1,4),true,(151757/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(284119/1000000)⟩, ⟨areaIndex (3,5,7),true,(77991/250000)⟩, ⟨areaIndex (2,8,9),true,(160039/500000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 52,[9, 346, 328, 47, 43, 5, 289],⟨areaIndex (4,7,9),true,(2421/25000)⟩⟩, .regular ⟨.polynomial 53,[336, 13, 328, 48, 45, 55, 39],⟨areaIndex (3,8,9),true,(79841/500000)⟩⟩,
   .regular ⟨.polynomial 41,[8, 11, 21, 346, 9, 54, 291],⟨areaIndex (1,4,7),true,(128039/1000000)⟩⟩, .regular ⟨.polynomial 11,[20, 335, 22, 363, 371, 341, 325],⟨areaIndex (1,4,8),true,(30629/250000)⟩⟩,
   .regular ⟨.polynomial 42,[55, 336, 22, 364, 43, 342, 326],⟨areaIndex (2,4,8),true,(70359/500000)⟩⟩, .regular ⟨.polynomial 43,[49, 365, 20, 343, 367, 337, 327],⟨areaIndex (4,8,9),true,(2433/20000)⟩⟩,
   .regular ⟨.polynomial 54,[53, 334, 350, 50, 11, 49, 47],⟨areaIndex (3,4,7),true,(134659/1000000)⟩⟩, .regular ⟨.polynomial 44,[8, 370, 12],⟨areaIndex (0,2,3),true,(78999/250000)⟩⟩,
   .regular ⟨.polynomial 45,[368, 12, 340],⟨areaIndex (0,4,5),true,(156329/500000)⟩⟩, .regular ⟨.polynomial 14,[361, 6, 2],⟨areaIndex (1,3,4),true,(177849/500000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 13, 342],⟨areaIndex (1,4,5),true,(365389/1000000)⟩⟩, .regular ⟨.polynomial 46,[16, 355, 4],⟨areaIndex (2,3,4),true,(164321/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(164321/500000)⟩, ⟨areaIndex (1,4,5),true,(365389/1000000)⟩, ⟨areaIndex (1,3,4),true,(177849/500000)⟩,
   ⟨areaIndex (0,4,5),true,(156329/500000)⟩, ⟨areaIndex (0,2,3),true,(78999/250000)⟩, ⟨areaIndex (3,4,7),true,(134659/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(2433/20000)⟩, ⟨areaIndex (2,4,8),true,(70359/500000)⟩, ⟨areaIndex (1,4,8),true,(30629/250000)⟩,
   ⟨areaIndex (1,4,7),true,(128039/1000000)⟩, ⟨areaIndex (3,8,9),true,(79841/500000)⟩, ⟨areaIndex (4,7,9),true,(2421/25000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 47,[7, 14, 344],⟨areaIndex (2,4,5),true,(45703/125000)⟩⟩, .regular ⟨.polynomial 16,[13, 43, 341],⟨areaIndex (2,5,9),true,(38307/100000)⟩⟩,
   .regular ⟨.polynomial 55,[349, 12, 341],⟨areaIndex (3,5,9),true,(172841/500000)⟩⟩, .regular ⟨.polynomial 48,[347, 9, 342],⟨areaIndex (4,5,9),true,(6153/20000)⟩⟩,
   .regular ⟨.polynomial 17,[3],⟨areaIndex (2,4,9),false,(79297/125000)⟩⟩, .regular ⟨.polynomial 18,[1],⟨areaIndex (2,5,9),false,(13847/20000)⟩⟩,
   .regular ⟨.polynomial 18,[4],⟨areaIndex (4,5,9),false,(61693/100000)⟩⟩, .regular ⟨.polynomial 20,[10],⟨areaIndex (0,2,5),true,(156329/500000)⟩⟩,
   .regular ⟨.polynomial 49,[8],⟨areaIndex (2,4,5),false,(335679/500000)⟩⟩, .regular ⟨.polynomial 49,[8],⟨areaIndex (2,3,4),false,(79297/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[346, 27, 385, 23, 382, 17, 360],⟨areaIndex (4,7,8),true,(1534/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[344, 355, 27, 383, 40, 13, 42],⟨areaIndex (1,3,8),true,(378313/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(378313/1000000)⟩, ⟨areaIndex (4,7,8),true,(1534/15625)⟩, ⟨areaIndex (2,3,4),false,(79297/125000)⟩,
   ⟨areaIndex (2,4,5),false,(335679/500000)⟩, ⟨areaIndex (0,2,5),true,(156329/500000)⟩, ⟨areaIndex (4,5,9),false,(61693/100000)⟩,
   ⟨areaIndex (2,5,9),false,(13847/20000)⟩, ⟨areaIndex (2,4,9),false,(79297/125000)⟩, ⟨areaIndex (4,5,9),true,(6153/20000)⟩,
   ⟨areaIndex (3,5,9),true,(172841/500000)⟩, ⟨areaIndex (2,5,9),true,(38307/100000)⟩, ⟨areaIndex (2,4,5),true,(45703/125000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[345, 356, 28, 384, 16, 12, 42],⟨areaIndex (2,3,8),true,(91277/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[346, 357, 29, 385, 26, 369, 25],⟨areaIndex (2,7,8),true,(105617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[347, 358, 30, 386, 389, 19, 36],⟨areaIndex (3,7,8),true,(31577/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[347, 355, 384, 51, 398, 34, 381],⟨areaIndex (1,2,7),true,(2387/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[53, 1, 55, 380, 382, 374, 39],⟨areaIndex (2,7,9),true,(30443/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 22, 373, 34, 400, 46, 37],⟨areaIndex (0,1,7),true,(135857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 23, 374, 35, 37, 49, 19],⟨areaIndex (1,5,7),true,(24823/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 24, 375, 36, 54, 7, 27],⟨areaIndex (1,7,8),true,(29129/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 25, 376, 37, 321, 372],⟨areaIndex (3,5,7),false,(614849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[322, 368, 35, 8, 39, 351],⟨areaIndex (1,3,8),false,(146667/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[17, 33, 5, 378, 14, 25, 49],⟨areaIndex (0,5,7),true,(68877/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 364, 8, 370, 41, 42, 7],⟨areaIndex (1,2,8),true,(102029/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(102029/1000000)⟩, ⟨areaIndex (0,5,7),true,(68877/200000)⟩, ⟨areaIndex (1,3,8),false,(146667/200000)⟩,
   ⟨areaIndex (3,5,7),false,(614849/1000000)⟩, ⟨areaIndex (1,7,8),true,(29129/200000)⟩, ⟨areaIndex (1,5,7),true,(24823/100000)⟩,
   ⟨areaIndex (0,1,7),true,(135857/1000000)⟩, ⟨areaIndex (2,7,9),true,(30443/250000)⟩, ⟨areaIndex (1,2,7),true,(2387/25000)⟩,
   ⟨areaIndex (3,7,8),true,(31577/250000)⟩, ⟨areaIndex (2,7,8),true,(105617/1000000)⟩, ⟨areaIndex (2,3,8),true,(91277/250000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 365, 9, 371, 55, 5],⟨areaIndex (1,5,8),true,(150223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 366, 10, 372, 55, 37],⟨areaIndex (2,5,8),true,(66077/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[19, 365, 32, 370, 29, 53],⟨areaIndex (0,5,8),true,(126889/1000000)⟩⟩, .regular ⟨.polynomial 22,[7, 368],⟨areaIndex (1,3,5),true,(149099/200000)⟩⟩,
   .regular ⟨.polynomial 23,[14, 369],⟨areaIndex (2,3,5),true,(705467/1000000)⟩⟩, .regular ⟨.polynomial 24,[11, 404, 393],⟨areaIndex (0,1,3),true,(321857/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[402, 3, 374],⟨areaIndex (0,4,5),true,(312889/1000000)⟩⟩, .regular ⟨.polynomial 26,[8, 400, 371],⟨areaIndex (0,5,9),true,(106077/200000)⟩⟩,
   .regular ⟨.polynomial 57,[40, 7, 376],⟨areaIndex (1,4,5),true,(365739/1000000)⟩⟩, .regular ⟨.polynomial 28,[40, 7, 377],⟨areaIndex (2,4,5),true,(22867/62500)⟩⟩,
   .regular ⟨.polynomial 50,[390, 17, 45],⟨areaIndex (2,4,9),true,(77903/250000)⟩⟩, .regular ⟨.polynomial 30,[21, 18, 373],⟨areaIndex (2,8,9),true,(320389/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(320389/1000000)⟩, ⟨areaIndex (2,4,9),true,(77903/250000)⟩, ⟨areaIndex (2,4,5),true,(22867/62500)⟩,
   ⟨areaIndex (1,4,5),true,(365739/1000000)⟩, ⟨areaIndex (0,5,9),true,(106077/200000)⟩, ⟨areaIndex (0,4,5),true,(312889/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(321857/1000000)⟩, ⟨areaIndex (2,3,5),true,(705467/1000000)⟩, ⟨areaIndex (1,3,5),true,(149099/200000)⟩,
   ⟨areaIndex (0,5,8),true,(126889/1000000)⟩, ⟨areaIndex (2,5,8),true,(66077/500000)⟩, ⟨areaIndex (1,5,8),true,(150223/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 31,[383, 21, 377],⟨areaIndex (3,5,7),true,(78077/250000)⟩⟩, .regular ⟨.polynomial 33,[381, 26, 378],⟨areaIndex (4,5,7),true,(17761/62500)⟩⟩,
   .regular ⟨.polynomial 58,[8, 5, 418, 40, 368],⟨areaIndex (0,1,4),true,(38073/250000)⟩⟩, .regular ⟨.polynomial 34,[422, 10, 31, 57, 375],⟨areaIndex (1,2,5),true,(58369/500000)⟩⟩,
   .regular ⟨.polynomial 35,[0, 398, 406, 11, 34],⟨areaIndex (1,2,3),true,(55221/500000)⟩⟩, .regular ⟨.polynomial 36,[0, 4, 405, 12, 371],⟨areaIndex (2,3,7),true,(50547/500000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 381, 10, 386, 35],⟨areaIndex (0,5,8),true,(1589/12500)⟩⟩, .regular ⟨.polynomial 38,[15, 384, 24, 390, 22],⟨areaIndex (1,5,8),true,(150307/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[15, 385, 56, 391, 23],⟨areaIndex (2,5,8),true,(132181/1000000)⟩⟩, .regular ⟨.polynomial 40,[37, 409, 57, 15, 22, 4, 375],⟨areaIndex (0,2,7),true,(30631/250000)⟩⟩,
   .regular ⟨.polynomial 5,[12, 410, 8, 5, 402, 18, 377],⟨areaIndex (2,5,7),true,(10541/62500)⟩⟩, .regular ⟨.polynomial 52,[9, 405, 387, 47, 43, 5, 348],⟨areaIndex (4,7,9),true,(48563/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(48563/500000)⟩, ⟨areaIndex (2,5,7),true,(10541/62500)⟩, ⟨areaIndex (0,2,7),true,(30631/250000)⟩,
   ⟨areaIndex (2,5,8),true,(132181/1000000)⟩, ⟨areaIndex (1,5,8),true,(150307/1000000)⟩, ⟨areaIndex (0,5,8),true,(1589/12500)⟩,
   ⟨areaIndex (2,3,7),true,(50547/500000)⟩, ⟨areaIndex (1,2,3),true,(55221/500000)⟩, ⟨areaIndex (1,2,5),true,(58369/500000)⟩,
   ⟨areaIndex (0,1,4),true,(38073/250000)⟩, ⟨areaIndex (4,5,7),true,(17761/62500)⟩, ⟨areaIndex (3,5,7),true,(78077/250000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 53,[395, 13, 387, 48, 45, 55, 39],⟨areaIndex (3,8,9),true,(80573/500000)⟩⟩, .regular ⟨.polynomial 41,[8, 11, 21, 405, 9, 54, 350],⟨areaIndex (1,4,7),true,(64187/500000)⟩⟩,
   .regular ⟨.polynomial 11,[20, 394, 22, 422, 430, 400, 384],⟨areaIndex (1,4,8),true,(122609/1000000)⟩⟩, .regular ⟨.polynomial 42,[55, 395, 22, 423, 43, 401, 385],⟨areaIndex (2,4,8),true,(14097/100000)⟩⟩,
   .regular ⟨.polynomial 43,[49, 424, 20, 402, 426, 396, 386],⟨areaIndex (4,8,9),true,(2441/20000)⟩⟩, .regular ⟨.polynomial 54,[53, 393, 409, 50, 11, 49, 47],⟨areaIndex (3,4,7),true,(271/2000)⟩⟩,
   .regular ⟨.polynomial 44,[8, 429, 12],⟨areaIndex (0,2,3),true,(158309/500000)⟩⟩, .regular ⟨.polynomial 45,[427, 12, 399],⟨areaIndex (0,4,5),true,(1957/6250)⟩⟩,
   .regular ⟨.polynomial 14,[420, 6, 2],⟨areaIndex (1,3,4),true,(178437/500000)⟩⟩, .regular ⟨.polynomial 15,[6, 13, 401],⟨areaIndex (1,4,5),true,(91479/250000)⟩⟩,
   .regular ⟨.polynomial 46,[16, 414, 4],⟨areaIndex (2,3,4),true,(164797/500000)⟩⟩, .regular ⟨.polynomial 47,[7, 14, 403],⟨areaIndex (2,4,5),true,(366151/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(366151/1000000)⟩, ⟨areaIndex (2,3,4),true,(164797/500000)⟩, ⟨areaIndex (1,4,5),true,(91479/250000)⟩,
   ⟨areaIndex (1,3,4),true,(178437/500000)⟩, ⟨areaIndex (0,4,5),true,(1957/6250)⟩, ⟨areaIndex (0,2,3),true,(158309/500000)⟩,
   ⟨areaIndex (3,4,7),true,(271/2000)⟩, ⟨areaIndex (4,8,9),true,(2441/20000)⟩, ⟨areaIndex (2,4,8),true,(14097/100000)⟩,
   ⟨areaIndex (1,4,8),true,(122609/1000000)⟩, ⟨areaIndex (1,4,7),true,(64187/500000)⟩, ⟨areaIndex (3,8,9),true,(80573/500000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 16,[13, 43, 400],⟨areaIndex (2,5,9),true,(95857/250000)⟩⟩, .regular ⟨.polynomial 55,[408, 12, 400],⟨areaIndex (3,5,9),true,(173573/500000)⟩⟩,
   .regular ⟨.polynomial 48,[406, 9, 401],⟨areaIndex (4,5,9),true,(6161/20000)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (2,4,9),false,(633849/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[1],⟨areaIndex (2,5,9),false,(13839/20000)⟩⟩, .regular ⟨.polynomial 18,[4],⟨areaIndex (4,5,9),false,(154143/250000)⟩⟩,
   .regular ⟨.polynomial 20,[10],⟨areaIndex (0,2,5),true,(1957/6250)⟩⟩, .regular ⟨.polynomial 49,[8],⟨areaIndex (2,4,5),false,(335203/500000)⟩⟩,
   .regular ⟨.polynomial 49,[8],⟨areaIndex (2,3,4),false,(633849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[405, 27, 444, 23, 441, 17, 419],⟨areaIndex (4,7,8),true,(98203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[403, 414, 27, 442, 40, 13, 42],⟨areaIndex (1,3,8),true,(378821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[404, 415, 28, 443, 16, 12, 42],⟨areaIndex (2,3,8),true,(365739/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(365739/1000000)⟩, ⟨areaIndex (1,3,8),true,(378821/1000000)⟩, ⟨areaIndex (4,7,8),true,(98203/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(633849/1000000)⟩, ⟨areaIndex (2,4,5),false,(335203/500000)⟩, ⟨areaIndex (0,2,5),true,(1957/6250)⟩,
   ⟨areaIndex (4,5,9),false,(154143/250000)⟩, ⟨areaIndex (2,5,9),false,(13839/20000)⟩, ⟨areaIndex (2,4,9),false,(633849/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(6161/20000)⟩, ⟨areaIndex (3,5,9),true,(173573/500000)⟩, ⟨areaIndex (2,5,9),true,(95857/250000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[405, 416, 29, 444, 26, 428, 25],⟨areaIndex (2,7,8),true,(105707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[406, 417, 30, 445, 448, 19, 36],⟨areaIndex (3,7,8),true,(63257/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[406, 414, 443, 51, 457, 34, 440],⟨areaIndex (1,2,7),true,(23877/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[53, 1, 55, 439, 441, 433, 39],⟨areaIndex (2,7,9),true,(30459/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 22, 432, 34, 459, 46, 37],⟨areaIndex (0,1,7),true,(27207/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 23, 433, 35, 37, 49, 19],⟨areaIndex (1,5,7),true,(62183/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 24, 434, 36, 54, 7, 27],⟨areaIndex (1,7,8),true,(145923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 25, 435, 37, 380, 431],⟨areaIndex (3,5,7),false,(614431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[381, 427, 35, 8, 39, 410],⟨areaIndex (1,3,8),false,(733017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[17, 33, 5, 437, 14, 25, 49],⟨areaIndex (0,5,7),true,(344997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 423, 8, 429, 41, 42, 7],⟨areaIndex (1,2,8),true,(102139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 424, 9, 430, 55, 5],⟨areaIndex (1,5,8),true,(30097/200000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(30097/200000)⟩, ⟨areaIndex (1,2,8),true,(102139/1000000)⟩, ⟨areaIndex (0,5,7),true,(344997/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(733017/1000000)⟩, ⟨areaIndex (3,5,7),false,(614431/1000000)⟩, ⟨areaIndex (1,7,8),true,(145923/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(62183/250000)⟩, ⟨areaIndex (0,1,7),true,(27207/200000)⟩, ⟨areaIndex (2,7,9),true,(30459/250000)⟩,
   ⟨areaIndex (1,2,7),true,(23877/250000)⟩, ⟨areaIndex (3,7,8),true,(63257/500000)⟩, ⟨areaIndex (2,7,8),true,(105707/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 425, 10, 431, 55, 37],⟨areaIndex (2,5,8),true,(66153/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[19, 424, 32, 429, 29, 53],⟨areaIndex (0,5,8),true,(127229/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[7, 427],⟨areaIndex (1,3,5),true,(745773/1000000)⟩⟩, .regular ⟨.polynomial 23,[14, 428],⟨areaIndex (2,3,5),true,(705557/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[11, 463, 452],⟨areaIndex (0,1,3),true,(64407/200000)⟩⟩, .regular ⟨.polynomial 25,[461, 3, 433],⟨areaIndex (0,4,5),true,(313229/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 459, 430],⟨areaIndex (0,5,9),true,(530997/1000000)⟩⟩, .regular ⟨.polynomial 57,[40, 7, 435],⟨areaIndex (1,4,5),true,(183047/500000)⟩⟩,
   .regular ⟨.polynomial 28,[40, 7, 436],⟨areaIndex (2,4,5),true,(91569/250000)⟩⟩, .regular ⟨.polynomial 50,[449, 17, 45],⟨areaIndex (2,4,9),true,(155981/500000)⟩⟩,
   .regular ⟨.polynomial 30,[21, 18, 432],⟨areaIndex (2,8,9),true,(320543/1000000)⟩⟩, .regular ⟨.polynomial 31,[442, 21, 436],⟨areaIndex (3,5,7),true,(156257/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(156257/500000)⟩, ⟨areaIndex (2,8,9),true,(320543/1000000)⟩, ⟨areaIndex (2,4,9),true,(155981/500000)⟩,
   ⟨areaIndex (2,4,5),true,(91569/250000)⟩, ⟨areaIndex (1,4,5),true,(183047/500000)⟩, ⟨areaIndex (0,5,9),true,(530997/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(313229/1000000)⟩, ⟨areaIndex (0,1,3),true,(64407/200000)⟩, ⟨areaIndex (2,3,5),true,(705557/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(745773/1000000)⟩, ⟨areaIndex (0,5,8),true,(127229/1000000)⟩, ⟨areaIndex (2,5,8),true,(66153/500000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 33,[440, 26, 437],⟨areaIndex (4,5,7),true,(284203/1000000)⟩⟩, .regular ⟨.polynomial 58,[8, 5, 477, 40, 427],⟨areaIndex (0,1,4),true,(19073/125000)⟩⟩,
   .regular ⟨.polynomial 34,[481, 10, 31, 57, 434],⟨areaIndex (1,2,5),true,(116871/1000000)⟩⟩, .regular ⟨.polynomial 35,[0, 457, 465, 11, 34],⟨areaIndex (1,2,3),true,(13817/125000)⟩⟩,
   .regular ⟨.polynomial 36,[0, 4, 464, 12, 430],⟨areaIndex (2,3,7),true,(20231/200000)⟩⟩, .regular ⟨.polynomial 37,[11, 440, 10, 445, 35],⟨areaIndex (0,5,8),true,(127337/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[14, 443, 55, 449, 22],⟨areaIndex (2,5,8),true,(827/6250)⟩⟩, .regular ⟨.polynomial 40,[36, 467, 56, 14, 21, 3, 433],⟨areaIndex (0,2,7),true,(61387/500000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 468, 7, 4, 460, 17, 435],⟨areaIndex (2,5,7),true,(168773/1000000)⟩⟩, .regular ⟨.polynomial 52,[8, 463, 445, 46, 42, 4, 406],⟨areaIndex (4,7,9),true,(24323/250000)⟩⟩,
   .regular ⟨.polynomial 53,[453, 12, 445, 47, 44, 54, 38],⟨areaIndex (3,8,9),true,(80997/500000)⟩⟩, .regular ⟨.polynomial 41,[7, 10, 20, 463, 8, 53, 408],⟨areaIndex (1,4,7),true,(32141/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(32141/250000)⟩, ⟨areaIndex (3,8,9),true,(80997/500000)⟩, ⟨areaIndex (4,7,9),true,(24323/250000)⟩,
   ⟨areaIndex (2,5,7),true,(168773/1000000)⟩, ⟨areaIndex (0,2,7),true,(61387/500000)⟩, ⟨areaIndex (2,5,8),true,(827/6250)⟩,
   ⟨areaIndex (0,5,8),true,(127337/1000000)⟩, ⟨areaIndex (2,3,7),true,(20231/200000)⟩, ⟨areaIndex (1,2,3),true,(13817/125000)⟩,
   ⟨areaIndex (1,2,5),true,(116871/1000000)⟩, ⟨areaIndex (0,1,4),true,(19073/125000)⟩, ⟨areaIndex (4,5,7),true,(284203/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 11,[19, 452, 21, 480, 488, 458, 442],⟨areaIndex (1,4,8),true,(122657/1000000)⟩⟩, .regular ⟨.polynomial 42,[54, 453, 21, 481, 42, 459, 443],⟨areaIndex (2,4,8),true,(70547/500000)⟩⟩,
   .regular ⟨.polynomial 43,[48, 482, 19, 460, 484, 454, 444],⟨areaIndex (4,8,9),true,(122269/1000000)⟩⟩, .regular ⟨.polynomial 54,[52, 451, 467, 49, 10, 48, 46],⟨areaIndex (3,4,7),true,(135989/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[8, 487, 11],⟨areaIndex (0,2,3),true,(316929/1000000)⟩⟩, .regular ⟨.polynomial 45,[485, 11, 457],⟨areaIndex (0,4,5),true,(313337/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[478, 6, 2],⟨areaIndex (1,3,4),true,(357553/1000000)⟩⟩, .regular ⟨.polynomial 46,[14, 471, 3],⟨areaIndex (2,3,4),true,(10317/31250)⟩⟩,
   .regular ⟨.polynomial 47,[6, 13, 460],⟨areaIndex (2,4,5),true,(183207/500000)⟩⟩, .regular ⟨.polynomial 16,[12, 41, 457],⟨areaIndex (2,5,9),true,(383609/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[465, 11, 457],⟨areaIndex (3,5,9),true,(173997/500000)⟩⟩, .regular ⟨.polynomial 48,[463, 8, 458],⟨areaIndex (4,5,9),true,(308269/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(308269/1000000)⟩, ⟨areaIndex (3,5,9),true,(173997/500000)⟩, ⟨areaIndex (2,5,9),true,(383609/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(183207/500000)⟩, ⟨areaIndex (2,3,4),true,(10317/31250)⟩, ⟨areaIndex (1,3,4),true,(357553/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(313337/1000000)⟩, ⟨areaIndex (0,2,3),true,(316929/1000000)⟩, ⟨areaIndex (3,4,7),true,(135989/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(122269/1000000)⟩, ⟨areaIndex (2,4,8),true,(70547/500000)⟩, ⟨areaIndex (1,4,8),true,(122657/1000000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 17,[3],⟨areaIndex (2,4,9),false,(316793/500000)⟩⟩, .regular ⟨.polynomial 18,[1],⟨areaIndex (2,5,9),false,(691731/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[4],⟨areaIndex (4,5,9),false,(616391/1000000)⟩⟩, .regular ⟨.polynomial 20,[9],⟨areaIndex (0,2,5),true,(313337/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[8],⟨areaIndex (2,4,5),false,(20933/31250)⟩⟩, .regular ⟨.polynomial 49,[8],⟨areaIndex (2,3,4),false,(316793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[462, 25, 501, 22, 498, 16, 476],⟨areaIndex (4,7,8),true,(12277/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[460, 471, 25, 499, 38, 12, 40],⟨areaIndex (1,3,8),true,(11847/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[461, 472, 26, 500, 15, 12, 40],⟨areaIndex (2,3,8),true,(366067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[462, 473, 27, 501, 25, 485, 24],⟨areaIndex (2,7,8),true,(105751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[463, 474, 28, 502, 505, 18, 34],⟨areaIndex (3,7,8),true,(126631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[463, 471, 500, 49, 514, 32, 497],⟨areaIndex (1,2,7),true,(47761/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(47761/500000)⟩, ⟨areaIndex (3,7,8),true,(126631/1000000)⟩, ⟨areaIndex (2,7,8),true,(105751/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(366067/1000000)⟩, ⟨areaIndex (1,3,8),true,(11847/31250)⟩, ⟨areaIndex (4,7,8),true,(12277/125000)⟩,
   ⟨areaIndex (2,3,4),false,(316793/500000)⟩, ⟨areaIndex (2,4,5),false,(20933/31250)⟩, ⟨areaIndex (0,2,5),true,(313337/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(616391/1000000)⟩, ⟨areaIndex (2,5,9),false,(691731/1000000)⟩, ⟨areaIndex (2,4,9),false,(316793/500000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[51, 1, 53, 496, 498, 490, 37],⟨areaIndex (2,7,9),true,(121869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 21, 489, 32, 516, 44, 35],⟨areaIndex (0,1,7),true,(136131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[8, 22, 490, 33, 51, 6, 25],⟨areaIndex (1,7,8),true,(36517/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 23, 491, 34, 436, 487],⟨areaIndex (3,5,7),false,(614213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[437, 483, 33, 7, 36, 466],⟨areaIndex (1,3,8),false,(91607/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[16, 31, 4, 493, 13, 23, 46],⟨areaIndex (0,5,7),true,(69057/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 479, 7, 485, 38, 39, 6],⟨areaIndex (1,2,8),true,(25549/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 480, 8, 486, 51, 34],⟨areaIndex (2,5,8),true,(26477/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[17, 479, 29, 484, 26, 49],⟨areaIndex (0,5,8),true,(127391/1000000)⟩⟩, .regular ⟨.polynomial 22,[6, 482],⟨areaIndex (1,3,5),true,(372959/500000)⟩⟩,
   .regular ⟨.polynomial 23,[12, 483],⟨areaIndex (2,3,5),true,(705601/1000000)⟩⟩, .regular ⟨.polynomial 24,[9, 518, 507],⟨areaIndex (0,1,3),true,(322131/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(322131/1000000)⟩, ⟨areaIndex (2,3,5),true,(705601/1000000)⟩, ⟨areaIndex (1,3,5),true,(372959/500000)⟩,
   ⟨areaIndex (0,5,8),true,(127391/1000000)⟩, ⟨areaIndex (2,5,8),true,(26477/200000)⟩, ⟨areaIndex (1,2,8),true,(25549/250000)⟩,
   ⟨areaIndex (0,5,7),true,(69057/200000)⟩, ⟨areaIndex (1,3,8),false,(91607/125000)⟩, ⟨areaIndex (3,5,7),false,(614213/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(36517/250000)⟩, ⟨areaIndex (0,1,7),true,(136131/1000000)⟩, ⟨areaIndex (2,7,9),true,(121869/1000000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 25,[516, 3, 488],⟨areaIndex (0,4,5),true,(313391/1000000)⟩⟩, .regular ⟨.polynomial 26,[7, 514, 485],⟨areaIndex (0,5,9),true,(106257/200000)⟩⟩,
   .regular ⟨.polynomial 28,[36, 6, 490],⟨areaIndex (2,4,5),true,(366479/1000000)⟩⟩, .regular ⟨.polynomial 50,[503, 14, 41],⟨areaIndex (2,4,9),true,(312161/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[18, 15, 486],⟨areaIndex (2,8,9),true,(16031/50000)⟩⟩, .regular ⟨.polynomial 31,[496, 18, 490],⟨areaIndex (3,5,7),true,(312631/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[494, 23, 491],⟨areaIndex (4,5,7),true,(35527/125000)⟩⟩, .regular ⟨.polynomial 34,[534, 8, 27, 51, 487],⟨areaIndex (1,2,5),true,(58469/500000)⟩⟩,
   .regular ⟨.polynomial 35,[0, 510, 518, 9, 30],⟨areaIndex (1,2,3),true,(55293/500000)⟩⟩, .regular ⟨.polynomial 36,[0, 3, 517, 10, 483],⟨areaIndex (2,3,7),true,(25297/250000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 493, 8, 498, 31],⟨areaIndex (0,5,8),true,(127443/1000000)⟩⟩, .regular ⟨.polynomial 51,[12, 496, 50, 502, 19],⟨areaIndex (2,5,8),true,(132391/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(132391/1000000)⟩, ⟨areaIndex (0,5,8),true,(127443/1000000)⟩, ⟨areaIndex (2,3,7),true,(25297/250000)⟩,
   ⟨areaIndex (1,2,3),true,(55293/500000)⟩, ⟨areaIndex (1,2,5),true,(58469/500000)⟩, ⟨areaIndex (4,5,7),true,(35527/125000)⟩,
   ⟨areaIndex (3,5,7),true,(312631/1000000)⟩, ⟨areaIndex (2,8,9),true,(16031/50000)⟩, ⟨areaIndex (2,4,9),true,(312161/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(366479/1000000)⟩, ⟨areaIndex (0,5,9),true,(106257/200000)⟩, ⟨areaIndex (0,4,5),true,(313391/1000000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 40,[32, 520, 51, 12, 18, 3, 486],⟨areaIndex (0,2,7),true,(122899/1000000)⟩⟩, .regular ⟨.polynomial 5,[10, 521, 6, 4, 513, 15, 488],⟨areaIndex (2,5,7),true,(168833/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[7, 516, 498, 42, 38, 4, 459],⟨areaIndex (4,7,9),true,(19477/200000)⟩⟩, .regular ⟨.polynomial 53,[506, 11, 498, 43, 40, 49, 34],⟨areaIndex (3,8,9),true,(81237/500000)⟩⟩,
   .regular ⟨.polynomial 41,[7, 9, 18, 516, 8, 48, 461],⟨areaIndex (1,4,7),true,(128669/1000000)⟩⟩, .regular ⟨.polynomial 11,[17, 505, 19, 533, 541, 511, 495],⟨areaIndex (1,4,8),true,(61341/500000)⟩⟩,
   .regular ⟨.polynomial 42,[49, 506, 19, 534, 38, 512, 496],⟨areaIndex (2,4,8),true,(70577/500000)⟩⟩, .regular ⟨.polynomial 43,[44, 535, 17, 513, 537, 507, 497],⟨areaIndex (4,8,9),true,(122389/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[48, 504, 520, 45, 10, 44, 42],⟨areaIndex (3,4,7),true,(68133/500000)⟩⟩, .regular ⟨.polynomial 45,[537, 10, 509],⟨areaIndex (0,4,5),true,(313443/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[530, 5, 1],⟨areaIndex (1,3,4),true,(71587/200000)⟩⟩, .regular ⟨.polynomial 46,[13, 523, 2],⟨areaIndex (2,3,4),true,(165227/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(165227/500000)⟩, ⟨areaIndex (1,3,4),true,(71587/200000)⟩, ⟨areaIndex (0,4,5),true,(313443/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(68133/500000)⟩, ⟨areaIndex (4,8,9),true,(122389/1000000)⟩, ⟨areaIndex (2,4,8),true,(70577/500000)⟩,
   ⟨areaIndex (1,4,8),true,(61341/500000)⟩, ⟨areaIndex (1,4,7),true,(128669/1000000)⟩, ⟨areaIndex (3,8,9),true,(81237/500000)⟩,
   ⟨areaIndex (4,7,9),true,(19477/200000)⟩, ⟨areaIndex (2,5,7),true,(168833/1000000)⟩, ⟨areaIndex (0,2,7),true,(122899/1000000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 47,[5, 12, 512],⟨areaIndex (2,4,5),true,(73309/200000)⟩⟩, .regular ⟨.polynomial 16,[11, 36, 509],⟨areaIndex (2,5,9),true,(191851/500000)⟩⟩,
   .regular ⟨.polynomial 55,[517, 10, 509],⟨areaIndex (3,5,9),true,(174237/500000)⟩⟩, .regular ⟨.polynomial 48,[515, 7, 510],⟨areaIndex (4,5,9),true,(308389/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[3],⟨areaIndex (2,4,9),false,(126691/200000)⟩⟩, .regular ⟨.polynomial 18,[1],⟨areaIndex (2,5,9),false,(691611/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[4],⟨areaIndex (4,5,9),false,(308149/500000)⟩⟩, .regular ⟨.polynomial 20,[9],⟨areaIndex (0,2,5),true,(313443/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[8],⟨areaIndex (2,4,5),false,(334773/500000)⟩⟩, .regular ⟨.polynomial 49,[8],⟨areaIndex (2,3,4),false,(126691/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[514, 24, 553, 21, 550, 15, 528],⟨areaIndex (4,7,8),true,(98223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[512, 523, 24, 551, 35, 12, 37],⟨areaIndex (1,3,8),true,(189629/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(189629/500000)⟩, ⟨areaIndex (4,7,8),true,(98223/1000000)⟩, ⟨areaIndex (2,3,4),false,(126691/200000)⟩,
   ⟨areaIndex (2,4,5),false,(334773/500000)⟩, ⟨areaIndex (0,2,5),true,(313443/1000000)⟩, ⟨areaIndex (4,5,9),false,(308149/500000)⟩,
   ⟨areaIndex (2,5,9),false,(691611/1000000)⟩, ⟨areaIndex (2,4,9),false,(126691/200000)⟩, ⟨areaIndex (4,5,9),true,(308389/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(174237/500000)⟩, ⟨areaIndex (2,5,9),true,(191851/500000)⟩, ⟨areaIndex (2,4,5),true,(73309/200000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[513, 524, 25, 552, 23, 536, 22],⟨areaIndex (2,7,8),true,(52887/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[514, 525, 26, 553, 556, 16, 31],⟨areaIndex (3,7,8),true,(126697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[45, 0, 47, 546, 548, 540, 33],⟨areaIndex (2,7,9),true,(24377/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[5, 18, 539, 29, 44, 3, 21],⟨areaIndex (1,7,8),true,(4567/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 19, 540, 30, 485, 536],⟨areaIndex (3,5,7),false,(6141/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[12, 26, 2, 541, 9, 19, 39],⟨areaIndex (0,5,7),true,(13817/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 527, 4, 533, 43, 28],⟨areaIndex (2,5,8),true,(5297/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[12, 526, 23, 531, 21, 41],⟨areaIndex (0,5,8),true,(12747/100000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 529],⟨areaIndex (1,3,5),true,(372997/500000)⟩⟩, .regular ⟨.polynomial 23,[8, 530],⟨areaIndex (2,3,5),true,(88203/125000)⟩⟩,
   .regular ⟨.polynomial 25,[562, 2, 534],⟨areaIndex (0,4,5),true,(31347/100000)⟩⟩, .regular ⟨.polynomial 26,[5, 560, 531],⟨areaIndex (0,5,9),true,(21257/40000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(21257/40000)⟩, ⟨areaIndex (0,4,5),true,(31347/100000)⟩, ⟨areaIndex (2,3,5),true,(88203/125000)⟩,
   ⟨areaIndex (1,3,5),true,(372997/500000)⟩, ⟨areaIndex (0,5,8),true,(12747/100000)⟩, ⟨areaIndex (2,5,8),true,(5297/40000)⟩,
   ⟨areaIndex (0,5,7),true,(13817/40000)⟩, ⟨areaIndex (3,5,7),false,(6141/10000)⟩, ⟨areaIndex (1,7,8),true,(4567/31250)⟩,
   ⟨areaIndex (2,7,9),true,(24377/200000)⟩, ⟨areaIndex (3,7,8),true,(126697/1000000)⟩, ⟨areaIndex (2,7,8),true,(52887/500000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 28,[29, 5, 536],⟨areaIndex (2,4,5),true,(366579/1000000)⟩⟩, .regular ⟨.polynomial 50,[549, 10, 34],⟨areaIndex (2,4,9),true,(31227/100000)⟩⟩,
   .regular ⟨.polynomial 31,[541, 12, 535],⟨areaIndex (3,5,7),true,(312697/1000000)⟩⟩, .regular ⟨.polynomial 33,[539, 16, 536],⟨areaIndex (4,5,7),true,(284223/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[579, 6, 20, 43, 532],⟨areaIndex (1,2,5),true,(29243/250000)⟩⟩, .regular ⟨.polynomial 35,[0, 555, 563, 7, 23],⟨areaIndex (1,2,3),true,(110613/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[0, 3, 562, 8, 528],⟨areaIndex (2,3,7),true,(50603/500000)⟩⟩, .regular ⟨.polynomial 37,[8, 538, 7, 543, 24],⟨areaIndex (0,5,8),true,(25499/200000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 564, 4, 2, 556, 11, 531],⟨areaIndex (2,5,7),true,(5277/31250)⟩⟩, .regular ⟨.polynomial 53,[548, 7, 540, 33, 30, 38, 24],⟨areaIndex (3,8,9),true,(162739/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[31, 574, 10, 552, 576, 546, 536],⟨areaIndex (4,8,9),true,(24491/200000)⟩⟩, .regular ⟨.polynomial 54,[35, 543, 559, 32, 4, 31, 29],⟨areaIndex (3,4,7),true,(68211/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(68211/500000)⟩, ⟨areaIndex (4,8,9),true,(24491/200000)⟩, ⟨areaIndex (3,8,9),true,(162739/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(5277/31250)⟩, ⟨areaIndex (0,5,8),true,(25499/200000)⟩, ⟨areaIndex (2,3,7),true,(50603/500000)⟩,
   ⟨areaIndex (1,2,3),true,(110613/1000000)⟩, ⟨areaIndex (1,2,5),true,(29243/250000)⟩, ⟨areaIndex (4,5,7),true,(284223/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(312697/1000000)⟩, ⟨areaIndex (2,4,9),true,(31227/100000)⟩, ⟨areaIndex (2,4,5),true,(366579/1000000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 59,[582, 545, 13, 23, 28, 25, 27],⟨areaIndex (0,7,8),true,(14467/100000)⟩⟩, .regular ⟨.polynomial 45,[577, 5, 549],⟨areaIndex (0,4,5),true,(62699/200000)⟩⟩,
   .regular ⟨.polynomial 60,[1, 575, 544],⟨areaIndex (0,8,9),true,(33067/100000)⟩⟩, .regular ⟨.polynomial 46,[8, 563, 3],⟨areaIndex (2,3,4),true,(82657/250000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 25, 548],⟨areaIndex (2,5,9),true,(383749/1000000)⟩⟩, .regular ⟨.polynomial 55,[556, 7, 548],⟨areaIndex (3,5,9),true,(348739/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[1],⟨areaIndex (4,5,9),false,(616251/1000000)⟩⟩, .regular ⟨.polynomial 49,[3],⟨areaIndex (2,4,5),false,(167343/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[1, 551, 9, 556, 6, 20],⟨areaIndex (0,5,8),true,(127509/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(127509/1000000)⟩, ⟨areaIndex (2,4,5),false,(167343/250000)⟩, ⟨areaIndex (4,5,9),false,(616251/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(348739/1000000)⟩, ⟨areaIndex (2,5,9),true,(383749/1000000)⟩, ⟨areaIndex (2,3,4),true,(82657/250000)⟩,
   ⟨areaIndex (0,8,9),true,(33067/100000)⟩, ⟨areaIndex (0,4,5),true,(62699/200000)⟩, ⟨areaIndex (0,7,8),true,(14467/100000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(62699/200000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(127509/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(21257/40000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(33067/100000)⟩,
   ⟨areaIndex (2,4,5),false,(167343/250000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(312697/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(348739/1000000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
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
  have hb40 := replayFast_sound hs hx hr hb39 steps39_checked
  have hb41 := replayFast_sound hs hx hr hb40 steps40_checked
  have hb42 := replayFast_sound hs hx hr hb41 steps41_checked
  have hb43 := replayFast_sound hs hx hr hb42 steps42_checked
  have hb44 := replayFast_sound hs hx hr hb43 steps43_checked
  have hb45 := replayFast_sound hs hx hr hb44 steps44_checked
  have hsub : exported.all (state44.contains) = true := by decide +kernel
  intro e he
  exact hb45 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppmpmpmStage0
