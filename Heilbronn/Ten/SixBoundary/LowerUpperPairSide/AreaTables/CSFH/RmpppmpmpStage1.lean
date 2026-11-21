module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpppmpmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppmpmpStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(121933/250000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((167477/500000),(874759/1000000)), ((632131/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((440919/1000000),(907/1000)), ((74389/500000),(650027/1000000)), ((123633/1000000),(166309/250000)), ((445929/1000000),(895503/1000000)), ((71/100),(1)), ((119863/1000000),(157/250))]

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
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,4,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(17958759/25000000)⟩, ⟨areaIndex (2,5,9),false,(53851/62500)⟩, ⟨areaIndex (2,4,9),false,(81408111/125000000)⟩,
   ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(330800361/500000000)⟩, ⟨areaIndex (1,8,9),false,(798702707921/1000000000000)⟩,
   ⟨areaIndex (1,4,5),false,(874759/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(159788256013/200000000000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(769907761983/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(152847260659/250000000000)⟩, ⟨areaIndex (0,2,3),false,(214337256409/250000000000)⟩, ⟨areaIndex (0,1,3),false,(183760041169/250000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(167477/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(44241435041/125000000000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(133174671517/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (17958759/25000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (53851/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (81408111/125000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (330800361/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (798702707921/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (874759/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (159788256013/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (769907761983/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (152847260659/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (214337256409/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (183760041169/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (167477/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (44241435041/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (133174671517/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 3 2 4 5 7

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 2 4 0 1 3 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 4 0 5 7 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 4 0 7 8 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 4 1 3 5 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 3 5 0 2 4 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 3 5 1 2 4 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 4 8 0 1 3 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,1,3,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,5,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,7,8,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (1,3,4,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,4,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,5,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def terms21 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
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

def terms24 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (0,1,3) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,4,5) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,5,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (0,8,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (2,4,5) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,4,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (2,8,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (3,5,7) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (4,5,7) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨5,0,4,7,8⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 1 3 0 2 5 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 4 8 0 2 3 5

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,2,3,7)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,4,5,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (1,3,5,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (2,3,4,7)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (2,4,5,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def terms45 : SignedPoly := [((1),[(4,5,7),(5,7,9)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(4,5,9)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 4) (c := 3) (d := 9) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms46 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation47 : Relation := .fan (1,3,4) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (1,4,5) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def terms50 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   clause21_holds S hbox hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   clause45_holds S hs,
   clause46_holds S hs,
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   clause50_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 34, 28],⟨areaIndex (3,5,7),false,(194851/250000)⟩⟩, .regular ⟨.polynomial 1,[58, 40, 55, 43, 15],⟨areaIndex (1,2,5),true,(49787/500000)⟩⟩,
   .regular ⟨.polynomial 2,[59, 31, 54, 42, 14],⟨areaIndex (1,2,4),true,(24069/250000)⟩⟩, .regular ⟨.polynomial 3,[38, 34, 37, 35, 7],⟨areaIndex (2,5,7),true,(72319/500000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 26, 43, 0, 7],⟨areaIndex (1,5,7),true,(8297/62500)⟩⟩, .regular ⟨.polynomial 5,[44, 22, 0, 26, 4],⟨areaIndex (1,5,8),true,(98649/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[41, 23, 2, 27, 5],⟨areaIndex (2,5,8),true,(100067/1000000)⟩⟩, .regular ⟨.polynomial 7,[39, 45, 27, 49, 38, 46, 15],⟨areaIndex (2,5,7),true,(152251/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[64, 39, 46, 60, 57, 5, 12],⟨areaIndex (0,1,7),true,(102503/1000000)⟩⟩, .regular ⟨.polynomial 9,[25, 61, 53, 41, 54, 40, 11],⟨areaIndex (0,5,7),true,(138213/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[25, 62, 53, 41, 54, 40, 12],⟨areaIndex (0,7,8),true,(51831/500000)⟩⟩, .regular ⟨.polynomial 11,[50, 42, 33, 8, 49, 43, 15],⟨areaIndex (1,5,7),true,(92619/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(92619/500000)⟩, ⟨areaIndex (0,7,8),true,(51831/500000)⟩, ⟨areaIndex (0,5,7),true,(138213/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(102503/1000000)⟩, ⟨areaIndex (2,5,7),true,(152251/1000000)⟩, ⟨areaIndex (2,5,8),true,(100067/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(98649/1000000)⟩, ⟨areaIndex (1,5,7),true,(8297/62500)⟩, ⟨areaIndex (2,5,7),true,(72319/500000)⟩,
   ⟨areaIndex (1,2,4),true,(24069/250000)⟩, ⟨areaIndex (1,2,5),true,(49787/500000)⟩, ⟨areaIndex (3,5,7),false,(194851/250000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[64, 33, 59, 47, 62, 38, 23],⟨areaIndex (2,4,8),true,(30139/250000)⟩⟩, .regular ⟨.polynomial 13,[10, 35, 44, 52, 54, 39, 16],⟨areaIndex (1,4,7),true,(103637/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[70, 33, 53, 61, 68, 38, 25],⟨areaIndex (1,4,8),true,(112639/1000000)⟩⟩, .regular ⟨.polynomial 15,[6, 64, 53],⟨areaIndex (0,1,3),true,(288503/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 60, 32],⟨areaIndex (0,5,9),true,(324213/1000000)⟩⟩, .regular ⟨.polynomial 17,[6, 61, 32],⟨areaIndex (0,8,9),true,(144831/500000)⟩⟩,
   .regular ⟨.polynomial 18,[56, 4, 43],⟨areaIndex (1,3,4),true,(289637/1000000)⟩⟩, .regular ⟨.polynomial 19,[4, 13, 38],⟨areaIndex (1,4,5),true,(9509/31250)⟩⟩,
   .regular ⟨.polynomial 20,[12, 47, 36],⟨areaIndex (2,5,9),true,(338251/1000000)⟩⟩, .regular ⟨.polynomial 21,[50],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 22,[70],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 23,[49],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩,
   ⟨areaIndex (2,5,9),true,(338251/1000000)⟩, ⟨areaIndex (1,4,5),true,(9509/31250)⟩, ⟨areaIndex (1,3,4),true,(289637/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(144831/500000)⟩, ⟨areaIndex (0,5,9),true,(324213/1000000)⟩, ⟨areaIndex (0,1,3),true,(288503/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(112639/1000000)⟩, ⟨areaIndex (1,4,7),true,(103637/1000000)⟩, ⟨areaIndex (2,4,8),true,(30139/250000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[59],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[38, 59, 74, 76, 72, 12, 49],⟨areaIndex (4,7,8),true,(95989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[36, 45, 72, 73, 83, 23, 24],⟨areaIndex (1,2,8),true,(94189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[37, 46, 73, 74, 11, 8, 66],⟨areaIndex (1,3,8),true,(337621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[38, 47, 74, 75, 19, 14, 16],⟨areaIndex (1,7,8),true,(112633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[39, 48, 75, 76, 82, 65, 64],⟨areaIndex (2,3,8),true,(329129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[40, 49, 76, 77, 79, 55, 52],⟨areaIndex (3,7,8),true,(115467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[40, 47, 75, 21, 88, 29, 71],⟨areaIndex (1,2,7),true,(46847/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[39, 54, 20, 70, 72, 65, 11],⟨areaIndex (2,7,9),true,(58017/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[39, 52, 27, 18, 1, 64, 25],⟨areaIndex (2,7,8),true,(100703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[39, 49, 71, 5, 15, 58, 57],⟨areaIndex (3,4,7),true,(14487/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[39, 0, 66, 69, 92, 19, 90],⟨areaIndex (0,1,7),true,(7883/62500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(7883/62500)⟩, ⟨areaIndex (3,4,7),true,(14487/125000)⟩, ⟨areaIndex (2,7,8),true,(100703/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(58017/500000)⟩, ⟨areaIndex (1,2,7),true,(46847/500000)⟩, ⟨areaIndex (3,7,8),true,(115467/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(329129/1000000)⟩, ⟨areaIndex (1,7,8),true,(112633/1000000)⟩, ⟨areaIndex (1,3,8),true,(337621/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(94189/1000000)⟩, ⟨areaIndex (4,7,8),true,(95989/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[40, 1, 67, 70, 34, 75, 16],⟨areaIndex (1,5,7),true,(211907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[41, 2, 68, 71, 10, 9, 22],⟨areaIndex (1,7,8),true,(131001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[42, 3, 69, 72, 14, 64],⟨areaIndex (3,5,7),false,(638937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[43, 4, 70, 73, 17, 14],⟨areaIndex (4,5,7),false,(112263/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[16, 61, 33, 10, 93, 17],⟨areaIndex (0,2,8),true,(132023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[43, 59, 8, 72, 18, 89, 24],⟨areaIndex (0,5,7),true,(17841/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[44, 60, 9, 73, 1, 89, 24],⟨areaIndex (0,7,8),true,(25331/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[43, 58, 10, 9, 79, 67, 66],⟨areaIndex (3,4,7),true,(2927/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[5, 61, 13, 65, 79, 36],⟨areaIndex (2,5,8),true,(4927/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 62, 19, 64, 97, 22, 96],⟨areaIndex (0,2,8),true,(168039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[6, 63, 20, 65, 94, 4],⟨areaIndex (0,5,8),true,(1169/12500)⟩⟩, .regular ⟨.polynomial 24,[9, 64],⟨areaIndex (1,3,5),true,(730851/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(730851/1000000)⟩, ⟨areaIndex (0,5,8),true,(1169/12500)⟩, ⟨areaIndex (0,2,8),true,(168039/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(4927/40000)⟩, ⟨areaIndex (3,4,7),true,(2927/25000)⟩, ⟨areaIndex (0,7,8),true,(25331/200000)⟩,
   ⟨areaIndex (0,5,7),true,(17841/62500)⟩, ⟨areaIndex (0,2,8),true,(132023/1000000)⟩, ⟨areaIndex (4,5,7),false,(112263/200000)⟩,
   ⟨areaIndex (3,5,7),false,(638937/1000000)⟩, ⟨areaIndex (1,7,8),true,(131001/1000000)⟩, ⟨areaIndex (1,5,7),true,(211907/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 25,[14, 65],⟨areaIndex (2,3,5),true,(700553/1000000)⟩⟩, .regular ⟨.polynomial 26,[13, 98, 87],⟨areaIndex (0,1,3),true,(4877/15625)⟩⟩,
   .regular ⟨.polynomial 27,[97, 3, 69],⟨areaIndex (0,4,5),true,(1747/6250)⟩⟩, .regular ⟨.polynomial 28,[9, 95, 67],⟨areaIndex (0,5,9),true,(14733/31250)⟩⟩,
   .regular ⟨.polynomial 28,[61, 10, 96],⟨areaIndex (5,7,9),false,(501681/1000000)⟩⟩, .regular ⟨.polynomial 29,[10, 97, 68],⟨areaIndex (0,8,9),true,(62531/200000)⟩⟩,
   .regular ⟨.polynomial 30,[41, 9, 73],⟨areaIndex (2,4,5),true,(336731/1000000)⟩⟩, .regular ⟨.polynomial 31,[86, 22, 73],⟨areaIndex (2,4,9),true,(151017/500000)⟩⟩,
   .regular ⟨.polynomial 32,[22, 23, 71],⟨areaIndex (2,8,9),true,(309737/1000000)⟩⟩, .regular ⟨.polynomial 33,[78, 26, 74],⟨areaIndex (3,5,7),true,(301467/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[77, 32, 75],⟨areaIndex (4,5,7),true,(281989/1000000)⟩⟩, .regular ⟨.polynomial 35,[116, 10, 36, 101, 72],⟨areaIndex (1,2,5),true,(21251/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(21251/200000)⟩, ⟨areaIndex (4,5,7),true,(281989/1000000)⟩, ⟨areaIndex (3,5,7),true,(301467/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(309737/1000000)⟩, ⟨areaIndex (2,4,9),true,(151017/500000)⟩, ⟨areaIndex (2,4,5),true,(336731/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(62531/200000)⟩, ⟨areaIndex (5,7,9),false,(501681/1000000)⟩, ⟨areaIndex (0,5,9),true,(14733/31250)⟩,
   ⟨areaIndex (0,4,5),true,(1747/6250)⟩, ⟨areaIndex (0,1,3),true,(4877/15625)⟩, ⟨areaIndex (2,3,5),true,(700553/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 2,[117, 4, 112, 100, 72],⟨areaIndex (1,2,4),true,(4989/50000)⟩⟩, .regular ⟨.polynomial 36,[103, 3, 99, 12, 68],⟨areaIndex (2,3,7),true,(2941/31250)⟩⟩,
   .regular ⟨.polynomial 37,[11, 79, 20, 81, 22],⟨areaIndex (0,5,8),true,(46803/500000)⟩⟩, .regular ⟨.polynomial 5,[15, 80, 26, 84, 24],⟨areaIndex (1,5,8),true,(68611/500000)⟩⟩,
   .regular ⟨.polynomial 6,[15, 81, 56, 85, 25],⟨areaIndex (2,5,8),true,(124129/1000000)⟩⟩, .regular ⟨.polynomial 38,[42, 103, 57, 15, 23, 107, 72],⟨areaIndex (0,2,7),true,(101009/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[11, 104, 7, 108, 97, 18, 74],⟨areaIndex (2,5,7),true,(31419/200000)⟩⟩, .regular ⟨.polynomial 13,[6, 9, 98, 19, 35, 93, 43],⟨areaIndex (1,4,7),true,(11771/100000)⟩⟩,
   .regular ⟨.polynomial 14,[18, 87, 20, 115, 122, 92, 79],⟨areaIndex (1,4,8),true,(120033/1000000)⟩⟩, .regular ⟨.polynomial 39,[122, 88, 20, 116, 46, 93, 80],⟨areaIndex (2,4,8),true,(26597/200000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 119, 8],⟨areaIndex (0,2,3),true,(288121/1000000)⟩⟩, .regular ⟨.polynomial 41,[118, 8, 90],⟨areaIndex (0,4,5),true,(139803/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(139803/500000)⟩, ⟨areaIndex (0,2,3),true,(288121/1000000)⟩, ⟨areaIndex (2,4,8),true,(26597/200000)⟩,
   ⟨areaIndex (1,4,8),true,(120033/1000000)⟩, ⟨areaIndex (1,4,7),true,(11771/100000)⟩, ⟨areaIndex (2,5,7),true,(31419/200000)⟩,
   ⟨areaIndex (0,2,7),true,(101009/1000000)⟩, ⟨areaIndex (2,5,8),true,(124129/1000000)⟩, ⟨areaIndex (1,5,8),true,(68611/500000)⟩,
   ⟨areaIndex (0,5,8),true,(46803/500000)⟩, ⟨areaIndex (2,3,7),true,(2941/31250)⟩, ⟨areaIndex (1,2,4),true,(4989/50000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 18,[110, 4, 28],⟨areaIndex (1,3,4),true,(32779/100000)⟩⟩, .regular ⟨.polynomial 42,[80, 9, 94],⟨areaIndex (1,3,8),false,(759949/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 10, 93],⟨areaIndex (1,4,5),true,(70051/200000)⟩⟩, .regular ⟨.polynomial 43,[13, 106, 31],⟨areaIndex (2,3,4),true,(4753/15625)⟩⟩,
   .regular ⟨.polynomial 44,[6, 11, 95],⟨areaIndex (2,4,5),true,(175057/500000)⟩⟩, .regular ⟨.polynomial 21,[0],⟨areaIndex (2,4,9),false,(324943/500000)⟩⟩,
   .support 45 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [19, 25] ⟨areaIndex (4,5,9),true,(143701/1000000)⟩, .regular ⟨.polynomial 22,[7],⟨areaIndex (0,2,5),true,(139803/500000)⟩⟩,
   .regular ⟨.polynomial 23,[31],⟨areaIndex (3,4,5),false,(299447/1000000)⟩⟩, .regular ⟨.polynomial 46,[5],⟨areaIndex (2,4,5),false,(10872/15625)⟩⟩,
   .regular ⟨.polynomial 46,[5],⟨areaIndex (2,3,4),false,(324943/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[96, 21, 132, 17, 130, 13, 107],⟨areaIndex (4,7,8),true,(97337/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(97337/1000000)⟩, ⟨areaIndex (2,3,4),false,(324943/500000)⟩, ⟨areaIndex (2,4,5),false,(10872/15625)⟩,
   ⟨areaIndex (3,4,5),false,(299447/1000000)⟩, ⟨areaIndex (0,2,5),true,(139803/500000)⟩, ⟨areaIndex (4,5,9),true,(143701/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(324943/500000)⟩, ⟨areaIndex (2,4,5),true,(175057/500000)⟩, ⟨areaIndex (2,3,4),true,(4753/15625)⟩,
   ⟨areaIndex (1,4,5),true,(70051/200000)⟩, ⟨areaIndex (1,3,8),false,(759949/1000000)⟩, ⟨areaIndex (1,3,4),true,(32779/100000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[94, 103, 21, 131, 141, 23, 24],⟨areaIndex (1,2,8),true,(3817/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[95, 104, 22, 132, 35, 12, 37],⟨areaIndex (1,3,8),true,(364611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[96, 105, 23, 133, 15, 10, 37],⟨areaIndex (2,3,8),true,(169947/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[97, 106, 24, 134, 136, 43, 29],⟨areaIndex (3,7,8),true,(121109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[97, 104, 132, 46, 145, 28, 128],⟨areaIndex (1,2,7),true,(59/625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[15, 1, 51, 127, 129, 122, 32],⟨areaIndex (2,7,9),true,(119523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[96, 109, 26, 21, 1, 121, 23],⟨areaIndex (2,7,8),true,(101943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[96, 106, 128, 53, 18, 115, 114],⟨areaIndex (3,4,7),true,(60169/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 0, 123, 30, 32, 44, 17],⟨areaIndex (1,5,7),true,(23097/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[10, 1, 124, 31, 8, 7, 24],⟨areaIndex (1,7,8),true,(137509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 2, 125, 32, 70, 120],⟨areaIndex (3,5,7),false,(316197/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 3, 126, 33, 13, 14],⟨areaIndex (4,5,7),false,(269163/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(269163/500000)⟩, ⟨areaIndex (3,5,7),false,(316197/500000)⟩, ⟨areaIndex (1,7,8),true,(137509/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(23097/100000)⟩, ⟨areaIndex (3,4,7),true,(60169/500000)⟩, ⟨areaIndex (2,7,8),true,(101943/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(119523/1000000)⟩, ⟨areaIndex (1,2,7),true,(59/625)⟩, ⟨areaIndex (3,7,8),true,(121109/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(169947/500000)⟩, ⟨areaIndex (1,3,8),true,(364611/1000000)⟩, ⟨areaIndex (1,2,8),true,(3817/40000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[72, 38, 29, 34, 153, 46, 150],⟨areaIndex (0,1,7),true,(130953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[73, 118, 32, 10, 139, 104],⟨areaIndex (1,3,8),false,(185899/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[16, 117, 33, 28, 20, 99],⟨areaIndex (2,8,9),false,(708683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[21, 117, 9, 130, 19, 27, 47],⟨areaIndex (0,5,7),true,(15353/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[22, 118, 10, 131, 54, 147, 46],⟨areaIndex (0,7,8),true,(135171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[2, 116, 11, 10, 25, 125, 124],⟨areaIndex (3,4,7),true,(60357/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[7, 119, 14, 123, 54, 9],⟨areaIndex (1,5,8),true,(28289/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[8, 120, 15, 124, 54, 36],⟨areaIndex (2,5,8),true,(1009/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[8, 121, 20, 123, 156, 24, 38],⟨areaIndex (0,2,8),true,(44249/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[9, 122, 21, 124, 33, 5],⟨areaIndex (0,5,8),true,(101351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[10, 123, 22, 125, 45, 46, 17],⟨areaIndex (1,2,8),true,(1523/15625)⟩⟩, .regular ⟨.polynomial 24,[13, 124],⟨areaIndex (1,3,5),true,(737359/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(737359/1000000)⟩, ⟨areaIndex (1,2,8),true,(1523/15625)⟩, ⟨areaIndex (0,5,8),true,(101351/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(44249/250000)⟩, ⟨areaIndex (2,5,8),true,(1009/8000)⟩, ⟨areaIndex (1,5,8),true,(28289/200000)⟩,
   ⟨areaIndex (3,4,7),true,(60357/500000)⟩, ⟨areaIndex (0,7,8),true,(135171/1000000)⟩, ⟨areaIndex (0,5,7),true,(15353/50000)⟩,
   ⟨areaIndex (2,8,9),false,(708683/1000000)⟩, ⟨areaIndex (1,3,8),false,(185899/250000)⟩, ⟨areaIndex (0,1,7),true,(130953/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 25,[17, 125],⟨areaIndex (2,3,5),true,(701793/1000000)⟩⟩, .regular ⟨.polynomial 26,[12, 158, 147],⟨areaIndex (0,1,3),true,(316953/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[157, 4, 129],⟨areaIndex (0,4,5),true,(287351/1000000)⟩⟩, .regular ⟨.polynomial 28,[11, 155, 127],⟨areaIndex (0,5,9),true,(24653/50000)⟩⟩,
   .regular ⟨.polynomial 28,[121, 12, 156],⟨areaIndex (5,7,9),false,(480077/1000000)⟩⟩, .regular ⟨.polynomial 29,[12, 157, 128],⟨areaIndex (0,8,9),true,(321171/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[152, 46, 12],⟨areaIndex (1,3,4),true,(10357/31250)⟩⟩, .regular ⟨.polynomial 48,[46, 12, 134],⟨areaIndex (1,4,5),true,(177239/500000)⟩⟩,
   .regular ⟨.polynomial 30,[46, 12, 135],⟨areaIndex (2,4,5),true,(35211/100000)⟩⟩, .regular ⟨.polynomial 31,[148, 27, 135],⟨areaIndex (2,4,9),true,(305523/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[27, 28, 133],⟨areaIndex (2,8,9),true,(157233/500000)⟩⟩, .regular ⟨.polynomial 33,[140, 31, 136],⟨areaIndex (3,5,7),true,(307109/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(307109/1000000)⟩, ⟨areaIndex (2,8,9),true,(157233/500000)⟩, ⟨areaIndex (2,4,9),true,(305523/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(35211/100000)⟩, ⟨areaIndex (1,4,5),true,(177239/500000)⟩, ⟨areaIndex (1,3,4),true,(10357/31250)⟩,
   ⟨areaIndex (0,8,9),true,(321171/1000000)⟩, ⟨areaIndex (5,7,9),false,(480077/1000000)⟩, ⟨areaIndex (0,5,9),true,(24653/50000)⟩,
   ⟨areaIndex (0,4,5),true,(287351/1000000)⟩, ⟨areaIndex (0,1,3),true,(316953/1000000)⟩, ⟨areaIndex (2,3,5),true,(701793/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 34,[139, 36, 137],⟨areaIndex (4,5,7),true,(283337/1000000)⟩⟩, .regular ⟨.polynomial 49,[11, 5, 175, 6, 128],⟨areaIndex (0,1,4),true,(36149/250000)⟩⟩,
   .regular ⟨.polynomial 35,[179, 13, 42, 164, 135],⟨areaIndex (1,2,5),true,(13307/125000)⟩⟩, .regular ⟨.polynomial 2,[180, 5, 175, 163, 135],⟨areaIndex (1,2,4),true,(100311/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[166, 4, 162, 15, 131],⟨areaIndex (2,3,7),true,(94759/1000000)⟩⟩, .regular ⟨.polynomial 37,[14, 142, 25, 144, 29],⟨areaIndex (0,5,8),true,(102689/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[18, 143, 33, 147, 31],⟨areaIndex (1,5,8),true,(71201/500000)⟩⟩, .regular ⟨.polynomial 6,[18, 144, 60, 148, 32],⟨areaIndex (2,5,8),true,(31577/250000)⟩⟩,
   .regular ⟨.polynomial 38,[48, 166, 61, 18, 28, 170, 135],⟨areaIndex (0,2,7),true,(105387/1000000)⟩⟩, .regular ⟨.polynomial 7,[12, 167, 8, 171, 160, 21, 137],⟨areaIndex (2,5,7),true,(799/5000)⟩⟩,
   .regular ⟨.polynomial 13,[6, 10, 161, 22, 41, 156, 106],⟨areaIndex (1,4,7),true,(477/4000)⟩⟩, .regular ⟨.polynomial 14,[21, 150, 23, 178, 185, 155, 142],⟨areaIndex (1,4,8),true,(121231/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(121231/1000000)⟩, ⟨areaIndex (1,4,7),true,(477/4000)⟩, ⟨areaIndex (2,5,7),true,(799/5000)⟩,
   ⟨areaIndex (0,2,7),true,(105387/1000000)⟩, ⟨areaIndex (2,5,8),true,(31577/250000)⟩, ⟨areaIndex (1,5,8),true,(71201/500000)⟩,
   ⟨areaIndex (0,5,8),true,(102689/1000000)⟩, ⟨areaIndex (2,3,7),true,(94759/1000000)⟩, ⟨areaIndex (1,2,4),true,(100311/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(13307/125000)⟩, ⟨areaIndex (0,1,4),true,(36149/250000)⟩, ⟨areaIndex (4,5,7),true,(283337/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 39,[61, 151, 23, 179, 52, 156, 143],⟨areaIndex (2,4,8),true,(2096/15625)⟩⟩, .regular ⟨.polynomial 40,[4, 182, 8],⟨areaIndex (0,2,3),true,(146573/500000)⟩⟩,
   .regular ⟨.polynomial 41,[181, 8, 153],⟨areaIndex (0,4,5),true,(288689/1000000)⟩⟩, .regular ⟨.polynomial 18,[173, 4, 33],⟨areaIndex (1,3,4),true,(83241/250000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 9, 155],⟨areaIndex (1,4,5),true,(356633/1000000)⟩⟩, .regular ⟨.polynomial 43,[12, 168, 35],⟨areaIndex (2,3,4),true,(308473/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[5, 10, 157],⟨areaIndex (2,4,5),true,(88363/250000)⟩⟩, .regular ⟨.polynomial 21,[0],⟨areaIndex (2,4,9),false,(161637/250000)⟩⟩,
   .regular ⟨.polynomial 50,[61],⟨areaIndex (2,5,9),false,(856299/1000000)⟩⟩, .support 45 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [20, 28] ⟨areaIndex (4,5,9),true,(150371/1000000)⟩,
   .regular ⟨.polynomial 22,[7],⟨areaIndex (0,2,5),true,(288689/1000000)⟩⟩, .regular ⟨.polynomial 23,[34],⟨areaIndex (3,4,5),false,(298207/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(298207/1000000)⟩, ⟨areaIndex (0,2,5),true,(288689/1000000)⟩, ⟨areaIndex (4,5,9),true,(150371/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(856299/1000000)⟩, ⟨areaIndex (2,4,9),false,(161637/250000)⟩, ⟨areaIndex (2,4,5),true,(88363/250000)⟩,
   ⟨areaIndex (2,3,4),true,(308473/1000000)⟩, ⟨areaIndex (1,4,5),true,(356633/1000000)⟩, ⟨areaIndex (1,3,4),true,(83241/250000)⟩,
   ⟨areaIndex (0,4,5),true,(288689/1000000)⟩, ⟨areaIndex (0,2,3),true,(146573/500000)⟩, ⟨areaIndex (2,4,8),true,(2096/15625)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 46,[6],⟨areaIndex (2,4,5),false,(691527/1000000)⟩⟩, .regular ⟨.polynomial 46,[6],⟨areaIndex (2,3,4),false,(161637/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[159, 21, 195, 17, 193, 13, 170],⟨areaIndex (4,7,8),true,(97463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[157, 166, 21, 194, 37, 11, 39],⟨areaIndex (1,3,8),true,(36987/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[158, 167, 22, 195, 14, 10, 39],⟨areaIndex (2,3,8),true,(43069/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[159, 168, 23, 196, 20, 180, 19],⟨areaIndex (2,7,8),true,(20513/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[160, 169, 24, 197, 199, 48, 30],⟨areaIndex (3,7,8),true,(122559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[160, 167, 195, 51, 208, 28, 191],⟨areaIndex (1,2,7),true,(94421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[54, 1, 58, 190, 192, 185, 33],⟨areaIndex (2,7,9),true,(60349/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[158, 168, 190, 59, 17, 177, 176],⟨areaIndex (3,4,7),true,(120941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 0, 185, 29, 211, 44, 32],⟨areaIndex (0,1,7),true,(5311/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 1, 186, 30, 32, 47, 18],⟨areaIndex (1,5,7),true,(233871/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(233871/1000000)⟩, ⟨areaIndex (0,1,7),true,(5311/40000)⟩, ⟨areaIndex (3,4,7),true,(120941/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(60349/500000)⟩, ⟨areaIndex (1,2,7),true,(94421/1000000)⟩, ⟨areaIndex (3,7,8),true,(122559/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(20513/200000)⟩, ⟨areaIndex (2,3,8),true,(43069/125000)⟩, ⟨areaIndex (1,3,8),true,(36987/100000)⟩,
   ⟨areaIndex (4,7,8),true,(97463/1000000)⟩, ⟨areaIndex (2,3,4),false,(161637/250000)⟩, ⟨areaIndex (2,4,5),false,(691527/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[10, 2, 187, 31, 49, 8, 24],⟨areaIndex (1,7,8),true,(17517/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 3, 188, 32, 133, 183],⟨areaIndex (3,5,7),false,(25199/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 4, 189, 33, 13, 14],⟨areaIndex (4,5,7),false,(533601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[135, 180, 31, 10, 201, 166],⟨areaIndex (1,3,8),false,(741217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[15, 179, 32, 27, 20, 19],⟨areaIndex (2,8,9),false,(702829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[21, 179, 8, 192, 18, 26, 49],⟨areaIndex (0,5,7),true,(63617/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[22, 180, 9, 193, 57, 209, 48],⟨areaIndex (0,7,8),true,(68951/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[2, 178, 10, 13, 25, 187, 186],⟨areaIndex (3,4,7),true,(121511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 181, 13, 185, 56, 8],⟨areaIndex (1,5,8),true,(143377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[7, 182, 14, 186, 56, 35],⟨areaIndex (2,5,8),true,(15899/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[7, 183, 19, 185, 218, 23, 37],⟨areaIndex (0,2,8),true,(36437/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[8, 184, 20, 186, 32, 5],⟨areaIndex (0,5,8),true,(105753/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(105753/1000000)⟩, ⟨areaIndex (0,2,8),true,(36437/200000)⟩, ⟨areaIndex (2,5,8),true,(15899/125000)⟩,
   ⟨areaIndex (1,5,8),true,(143377/1000000)⟩, ⟨areaIndex (3,4,7),true,(121511/1000000)⟩, ⟨areaIndex (0,7,8),true,(68951/500000)⟩,
   ⟨areaIndex (0,5,7),true,(63617/200000)⟩, ⟨areaIndex (2,8,9),false,(702829/1000000)⟩, ⟨areaIndex (1,3,8),false,(741217/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(533601/1000000)⟩, ⟨areaIndex (3,5,7),false,(25199/40000)⟩, ⟨areaIndex (1,7,8),true,(17517/125000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[9, 185, 21, 187, 44, 45, 16],⟨areaIndex (1,2,8),true,(19529/200000)⟩⟩, .regular ⟨.polynomial 24,[12, 186],⟨areaIndex (1,3,5),true,(369993/500000)⟩⟩,
   .regular ⟨.polynomial 25,[20, 187],⟨areaIndex (2,3,5),true,(140483/200000)⟩⟩, .regular ⟨.polynomial 26,[16, 220, 209],⟨areaIndex (0,1,3),true,(12751/40000)⟩⟩,
   .regular ⟨.polynomial 27,[219, 4, 191],⟨areaIndex (0,4,5),true,(291753/1000000)⟩⟩, .regular ⟨.polynomial 28,[11, 217, 189],⟨areaIndex (0,5,9),true,(100817/200000)⟩⟩,
   .regular ⟨.polynomial 28,[183, 12, 218],⟨areaIndex (5,7,9),false,(117263/250000)⟩⟩, .regular ⟨.polynomial 29,[12, 219, 190],⟨areaIndex (0,8,9),true,(161951/500000)⟩⟩,
   .regular ⟨.polynomial 47,[214, 45, 12],⟨areaIndex (1,3,4),true,(333761/1000000)⟩⟩, .regular ⟨.polynomial 48,[45, 12, 196],⟨areaIndex (1,4,5),true,(44701/125000)⟩⟩,
   .regular ⟨.polynomial 30,[45, 12, 197],⟨areaIndex (2,4,5),true,(11073/31250)⟩⟩, .regular ⟨.polynomial 31,[210, 26, 197],⟨areaIndex (2,4,9),true,(153349/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(153349/500000)⟩, ⟨areaIndex (2,4,5),true,(11073/31250)⟩, ⟨areaIndex (1,4,5),true,(44701/125000)⟩,
   ⟨areaIndex (1,3,4),true,(333761/1000000)⟩, ⟨areaIndex (0,8,9),true,(161951/500000)⟩, ⟨areaIndex (5,7,9),false,(117263/250000)⟩,
   ⟨areaIndex (0,5,9),true,(100817/200000)⟩, ⟨areaIndex (0,4,5),true,(291753/1000000)⟩, ⟨areaIndex (0,1,3),true,(12751/40000)⟩,
   ⟨areaIndex (2,3,5),true,(140483/200000)⟩, ⟨areaIndex (1,3,5),true,(369993/500000)⟩, ⟨areaIndex (1,2,8),true,(19529/200000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 32,[30, 27, 195],⟨areaIndex (2,8,9),true,(316263/1000000)⟩⟩, .regular ⟨.polynomial 33,[202, 30, 198],⟨areaIndex (3,5,7),true,(308559/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[201, 35, 199],⟨areaIndex (4,5,7),true,(283463/1000000)⟩⟩, .regular ⟨.polynomial 49,[11, 5, 237, 6, 190],⟨areaIndex (0,1,4),true,(36619/250000)⟩⟩,
   .regular ⟨.polynomial 35,[241, 13, 41, 226, 197],⟨areaIndex (1,2,5),true,(26877/250000)⟩⟩, .regular ⟨.polynomial 2,[242, 5, 237, 225, 197],⟨areaIndex (1,2,4),true,(10049/100000)⟩⟩,
   .regular ⟨.polynomial 36,[228, 4, 224, 15, 193],⟨areaIndex (2,3,7),true,(94953/1000000)⟩⟩, .regular ⟨.polynomial 37,[14, 204, 25, 206, 28],⟨areaIndex (0,5,8),true,(106287/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[18, 205, 32, 209, 30],⟨areaIndex (1,5,8),true,(28753/200000)⟩⟩, .regular ⟨.polynomial 6,[18, 206, 59, 210, 31],⟨areaIndex (2,5,8),true,(31821/250000)⟩⟩,
   .regular ⟨.polynomial 38,[47, 228, 60, 18, 28, 232, 197],⟨areaIndex (0,2,7),true,(27109/250000)⟩⟩, .regular ⟨.polynomial 7,[12, 229, 8, 233, 222, 21, 199],⟨areaIndex (2,5,7),true,(160379/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(160379/1000000)⟩, ⟨areaIndex (0,2,7),true,(27109/250000)⟩, ⟨areaIndex (2,5,8),true,(31821/250000)⟩,
   ⟨areaIndex (1,5,8),true,(28753/200000)⟩, ⟨areaIndex (0,5,8),true,(106287/1000000)⟩, ⟨areaIndex (2,3,7),true,(94953/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(10049/100000)⟩, ⟨areaIndex (1,2,5),true,(26877/250000)⟩, ⟨areaIndex (0,1,4),true,(36619/250000)⟩,
   ⟨areaIndex (4,5,7),true,(283463/1000000)⟩, ⟨areaIndex (3,5,7),true,(308559/1000000)⟩, ⟨areaIndex (2,8,9),true,(316263/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 13,[6, 10, 223, 22, 40, 218, 168],⟨areaIndex (1,4,7),true,(119743/1000000)⟩⟩, .regular ⟨.polynomial 14,[21, 212, 23, 240, 247, 217, 204],⟨areaIndex (1,4,8),true,(121701/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[60, 213, 23, 241, 51, 218, 205],⟨areaIndex (2,4,8),true,(1357/10000)⟩⟩, .regular ⟨.polynomial 40,[4, 244, 8],⟨areaIndex (0,2,3),true,(296389/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[243, 8, 215],⟨areaIndex (0,4,5),true,(292287/1000000)⟩⟩, .regular ⟨.polynomial 18,[235, 4, 33],⟨areaIndex (1,3,4),true,(167127/500000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 9, 217],⟨areaIndex (1,4,5),true,(179233/500000)⟩⟩, .regular ⟨.polynomial 43,[12, 230, 35],⟨areaIndex (2,3,4),true,(38683/125000)⟩⟩,
   .regular ⟨.polynomial 44,[5, 10, 219],⟨areaIndex (2,4,5),true,(22249/62500)⟩⟩, .regular ⟨.polynomial 21,[0],⟨areaIndex (2,4,9),false,(40251/62500)⟩⟩,
   .regular ⟨.polynomial 50,[60],⟨areaIndex (2,5,9),false,(849629/1000000)⟩⟩, .support 45 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [20, 28] ⟨areaIndex (4,5,9),true,(153493/1000000)⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(153493/1000000)⟩, ⟨areaIndex (2,5,9),false,(849629/1000000)⟩, ⟨areaIndex (2,4,9),false,(40251/62500)⟩,
   ⟨areaIndex (2,4,5),true,(22249/62500)⟩, ⟨areaIndex (2,3,4),true,(38683/125000)⟩, ⟨areaIndex (1,4,5),true,(179233/500000)⟩,
   ⟨areaIndex (1,3,4),true,(167127/500000)⟩, ⟨areaIndex (0,4,5),true,(292287/1000000)⟩, ⟨areaIndex (0,2,3),true,(296389/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(1357/10000)⟩, ⟨areaIndex (1,4,8),true,(121701/1000000)⟩, ⟨areaIndex (1,4,7),true,(119743/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 22,[7],⟨areaIndex (0,2,5),true,(292287/1000000)⟩⟩, .regular ⟨.polynomial 23,[34],⟨areaIndex (3,4,5),false,(59517/200000)⟩⟩,
   .regular ⟨.polynomial 46,[6],⟨areaIndex (2,4,5),false,(86317/125000)⟩⟩, .regular ⟨.polynomial 46,[6],⟨areaIndex (2,3,4),false,(40251/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[221, 21, 257, 17, 255, 13, 232],⟨areaIndex (4,7,8),true,(97631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[219, 228, 21, 256, 37, 11, 39],⟨areaIndex (1,3,8),true,(371791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[220, 229, 22, 257, 14, 10, 39],⟨areaIndex (2,3,8),true,(347239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[221, 230, 23, 258, 20, 242, 19],⟨areaIndex (2,7,8),true,(103003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[222, 231, 24, 259, 261, 48, 30],⟨areaIndex (3,7,8),true,(61487/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[222, 229, 257, 51, 270, 28, 253],⟨areaIndex (1,2,7),true,(23633/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[54, 1, 57, 252, 254, 247, 33],⟨areaIndex (2,7,9),true,(30253/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 51, 246, 28, 272, 43, 31],⟨areaIndex (0,1,7),true,(133487/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(133487/1000000)⟩, ⟨areaIndex (2,7,9),true,(30253/250000)⟩, ⟨areaIndex (1,2,7),true,(23633/250000)⟩,
   ⟨areaIndex (3,7,8),true,(61487/500000)⟩, ⟨areaIndex (2,7,8),true,(103003/1000000)⟩, ⟨areaIndex (2,3,8),true,(347239/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(371791/1000000)⟩, ⟨areaIndex (4,7,8),true,(97631/1000000)⟩, ⟨areaIndex (2,3,4),false,(40251/62500)⟩,
   ⟨areaIndex (2,4,5),false,(86317/125000)⟩, ⟨areaIndex (3,4,5),false,(59517/200000)⟩, ⟨areaIndex (0,2,5),true,(292287/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 52, 247, 29, 31, 46, 17],⟨areaIndex (1,5,7),true,(117921/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 53, 248, 30, 48, 7, 23],⟨areaIndex (1,7,8),true,(7039/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 54, 249, 31, 194, 244],⟨areaIndex (3,5,7),false,(125717/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 55, 250, 32, 12, 13],⟨areaIndex (4,5,7),false,(26599/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[196, 241, 30, 9, 262, 227],⟨areaIndex (1,3,8),false,(740151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[14, 240, 31, 26, 19, 18],⟨areaIndex (2,8,9),false,(697303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[20, 240, 7, 253, 17, 25, 48],⟨areaIndex (0,5,7),true,(322871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[21, 241, 8, 254, 56, 270, 47],⟨areaIndex (0,7,8),true,(69611/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[2, 239, 9, 12, 24, 248, 247],⟨areaIndex (3,4,7),true,(12187/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 242, 12, 246, 55, 8],⟨areaIndex (1,5,8),true,(231/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[7, 243, 13, 247, 55, 34],⟨areaIndex (2,5,8),true,(127651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[7, 244, 18, 246, 279, 22, 36],⟨areaIndex (0,2,8),true,(92547/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(92547/500000)⟩, ⟨areaIndex (2,5,8),true,(127651/1000000)⟩, ⟨areaIndex (1,5,8),true,(231/1600)⟩,
   ⟨areaIndex (3,4,7),true,(12187/100000)⟩, ⟨areaIndex (0,7,8),true,(69611/500000)⟩, ⟨areaIndex (0,5,7),true,(322871/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(697303/1000000)⟩, ⟨areaIndex (1,3,8),false,(740151/1000000)⟩, ⟨areaIndex (4,5,7),false,(26599/50000)⟩,
   ⟨areaIndex (3,5,7),false,(125717/200000)⟩, ⟨areaIndex (1,7,8),true,(7039/50000)⟩, ⟨areaIndex (1,5,7),true,(117921/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[8, 245, 19, 247, 31, 5],⟨areaIndex (0,5,8),true,(107541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[9, 246, 20, 248, 43, 44, 15],⟨areaIndex (1,2,8),true,(48977/500000)⟩⟩,
   .regular ⟨.polynomial 24,[12, 247],⟨areaIndex (1,3,5),true,(74063/100000)⟩⟩, .regular ⟨.polynomial 25,[19, 248],⟨areaIndex (2,3,5),true,(702853/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 281, 270],⟨areaIndex (0,1,3),true,(319487/1000000)⟩⟩, .regular ⟨.polynomial 27,[280, 4, 252],⟨areaIndex (0,4,5),true,(293541/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[11, 278, 250],⟨areaIndex (0,5,9),true,(508871/1000000)⟩⟩, .regular ⟨.polynomial 28,[244, 12, 279],⟨areaIndex (5,7,9),false,(232133/500000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 280, 251],⟨areaIndex (0,8,9),true,(162611/500000)⟩⟩, .regular ⟨.polynomial 47,[275, 44, 12],⟨areaIndex (1,3,4),true,(334613/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[44, 12, 257],⟨areaIndex (1,4,5),true,(89769/250000)⟩⟩, .regular ⟨.polynomial 30,[44, 12, 258],⟨areaIndex (2,4,5),true,(356351/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(356351/1000000)⟩, ⟨areaIndex (1,4,5),true,(89769/250000)⟩, ⟨areaIndex (1,3,4),true,(334613/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(162611/500000)⟩, ⟨areaIndex (5,7,9),false,(232133/500000)⟩, ⟨areaIndex (0,5,9),true,(508871/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(293541/1000000)⟩, ⟨areaIndex (0,1,3),true,(319487/1000000)⟩, ⟨areaIndex (2,3,5),true,(702853/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(74063/100000)⟩, ⟨areaIndex (1,2,8),true,(48977/500000)⟩, ⟨areaIndex (0,5,8),true,(107541/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 31,[271, 25, 258],⟨areaIndex (2,4,9),true,(76753/250000)⟩⟩, .regular ⟨.polynomial 32,[29, 26, 256],⟨areaIndex (2,8,9),true,(63403/200000)⟩⟩,
   .regular ⟨.polynomial 33,[263, 29, 259],⟨areaIndex (3,5,7),true,(154487/500000)⟩⟩, .regular ⟨.polynomial 34,[262, 34, 260],⟨areaIndex (4,5,7),true,(283631/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[11, 5, 298, 6, 251],⟨areaIndex (0,1,4),true,(73643/500000)⟩⟩, .regular ⟨.polynomial 35,[302, 13, 40, 287, 258],⟨areaIndex (1,2,5),true,(53973/500000)⟩⟩,
   .regular ⟨.polynomial 2,[303, 5, 298, 286, 258],⟨areaIndex (1,2,4),true,(100537/1000000)⟩⟩, .regular ⟨.polynomial 36,[289, 4, 285, 15, 254],⟨areaIndex (2,3,7),true,(47517/500000)⟩⟩,
   .regular ⟨.polynomial 37,[14, 265, 25, 267, 28],⟨areaIndex (0,5,8),true,(1347/12500)⟩⟩, .regular ⟨.polynomial 5,[18, 266, 32, 270, 30],⟨areaIndex (1,5,8),true,(14447/100000)⟩⟩,
   .regular ⟨.polynomial 6,[18, 267, 58, 271, 31],⟨areaIndex (2,5,8),true,(31929/250000)⟩⟩, .regular ⟨.polynomial 38,[46, 289, 59, 18, 28, 293, 258],⟨areaIndex (0,2,7),true,(4381/40000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(4381/40000)⟩, ⟨areaIndex (2,5,8),true,(31929/250000)⟩, ⟨areaIndex (1,5,8),true,(14447/100000)⟩,
   ⟨areaIndex (0,5,8),true,(1347/12500)⟩, ⟨areaIndex (2,3,7),true,(47517/500000)⟩, ⟨areaIndex (1,2,4),true,(100537/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(53973/500000)⟩, ⟨areaIndex (0,1,4),true,(73643/500000)⟩, ⟨areaIndex (4,5,7),true,(283631/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(154487/500000)⟩, ⟨areaIndex (2,8,9),true,(63403/200000)⟩, ⟨areaIndex (2,4,9),true,(76753/250000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 7,[12, 290, 8, 294, 283, 21, 260],⟨areaIndex (2,5,7),true,(40177/250000)⟩⟩, .regular ⟨.polynomial 13,[6, 10, 284, 22, 39, 279, 229],⟨areaIndex (1,4,7),true,(59941/500000)⟩⟩,
   .regular ⟨.polynomial 14,[21, 273, 23, 301, 308, 278, 265],⟨areaIndex (1,4,8),true,(30461/250000)⟩⟩, .regular ⟨.polynomial 39,[59, 274, 23, 302, 50, 279, 266],⟨areaIndex (2,4,8),true,(136469/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 305, 8],⟨areaIndex (0,2,3),true,(297559/1000000)⟩⟩, .regular ⟨.polynomial 41,[304, 8, 276],⟨areaIndex (0,4,5),true,(918/3125)⟩⟩,
   .regular ⟨.polynomial 18,[296, 4, 33],⟨areaIndex (1,3,4),true,(10461/31250)⟩⟩, .regular ⟨.polynomial 19,[4, 9, 278],⟨areaIndex (1,4,5),true,(179657/500000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 291, 35],⟨areaIndex (2,3,4),true,(19369/62500)⟩⟩, .regular ⟨.polynomial 44,[5, 10, 280],⟨areaIndex (2,4,5),true,(71437/200000)⟩⟩,
   .regular ⟨.polynomial 21,[0],⟨areaIndex (2,4,9),false,(128563/200000)⟩⟩, .regular ⟨.polynomial 50,[59],⟨areaIndex (2,5,9),false,(846507/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(846507/1000000)⟩, ⟨areaIndex (2,4,9),false,(128563/200000)⟩, ⟨areaIndex (2,4,5),true,(71437/200000)⟩,
   ⟨areaIndex (2,3,4),true,(19369/62500)⟩, ⟨areaIndex (1,4,5),true,(179657/500000)⟩, ⟨areaIndex (1,3,4),true,(10461/31250)⟩,
   ⟨areaIndex (0,4,5),true,(918/3125)⟩, ⟨areaIndex (0,2,3),true,(297559/1000000)⟩, ⟨areaIndex (2,4,8),true,(136469/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(30461/250000)⟩, ⟨areaIndex (1,4,7),true,(59941/500000)⟩, ⟨areaIndex (2,5,7),true,(40177/250000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.support 45 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [20, 28] ⟨areaIndex (4,5,9),true,(154911/1000000)⟩, .regular ⟨.polynomial 22,[7],⟨areaIndex (0,2,5),true,(918/3125)⟩⟩,
   .regular ⟨.polynomial 23,[34],⟨areaIndex (3,4,5),false,(297147/1000000)⟩⟩, .regular ⟨.polynomial 46,[6],⟨areaIndex (2,4,5),false,(43131/62500)⟩⟩,
   .regular ⟨.polynomial 46,[6],⟨areaIndex (2,3,4),false,(128563/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[282, 21, 318, 17, 316, 13, 293],⟨areaIndex (4,7,8),true,(19543/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[280, 289, 21, 317, 37, 11, 39],⟨areaIndex (1,3,8),true,(186247/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[281, 290, 22, 318, 14, 10, 39],⟨areaIndex (2,3,8),true,(348243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[282, 291, 23, 319, 20, 303, 19],⟨areaIndex (2,7,8),true,(51587/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[283, 292, 24, 320, 322, 48, 30],⟨areaIndex (3,7,8),true,(123129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[283, 290, 318, 51, 331, 28, 314],⟨areaIndex (1,2,7),true,(94579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[54, 1, 57, 313, 315, 308, 33],⟨areaIndex (2,7,9),true,(121147/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(121147/1000000)⟩, ⟨areaIndex (1,2,7),true,(94579/1000000)⟩, ⟨areaIndex (3,7,8),true,(123129/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(51587/500000)⟩, ⟨areaIndex (2,3,8),true,(348243/1000000)⟩, ⟨areaIndex (1,3,8),true,(186247/500000)⟩,
   ⟨areaIndex (4,7,8),true,(19543/200000)⟩, ⟨areaIndex (2,3,4),false,(128563/200000)⟩, ⟨areaIndex (2,4,5),false,(43131/62500)⟩,
   ⟨areaIndex (3,4,5),false,(297147/1000000)⟩, ⟨areaIndex (0,2,5),true,(918/3125)⟩, ⟨areaIndex (4,5,9),true,(154911/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 51, 307, 28, 333, 43, 31],⟨areaIndex (0,1,7),true,(4181/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 52, 308, 29, 31, 46, 17],⟨areaIndex (1,5,7),true,(118321/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 53, 309, 30, 48, 7, 23],⟨areaIndex (1,7,8),true,(28241/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 54, 310, 31, 255, 305],⟨areaIndex (3,5,7),false,(627939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 55, 311, 32, 12, 13],⟨areaIndex (4,5,7),false,(265611/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[257, 302, 30, 9, 323, 288],⟨areaIndex (1,3,8),false,(4623/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[14, 301, 31, 26, 19, 18],⟨areaIndex (2,8,9),false,(173683/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[20, 301, 7, 314, 17, 25, 48],⟨areaIndex (0,5,7),true,(324881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[21, 302, 8, 315, 56, 331, 47],⟨areaIndex (0,7,8),true,(1749/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[2, 300, 9, 12, 24, 309, 308],⟨areaIndex (3,4,7),true,(24407/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 303, 12, 307, 55, 8],⟨areaIndex (1,5,8),true,(144737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[7, 304, 13, 308, 55, 34],⟨areaIndex (2,5,8),true,(15987/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(15987/125000)⟩, ⟨areaIndex (1,5,8),true,(144737/1000000)⟩, ⟨areaIndex (3,4,7),true,(24407/200000)⟩,
   ⟨areaIndex (0,7,8),true,(1749/12500)⟩, ⟨areaIndex (0,5,7),true,(324881/1000000)⟩, ⟨areaIndex (2,8,9),false,(173683/250000)⟩,
   ⟨areaIndex (1,3,8),false,(4623/6250)⟩, ⟨areaIndex (4,5,7),false,(265611/500000)⟩, ⟨areaIndex (3,5,7),false,(627939/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(28241/200000)⟩, ⟨areaIndex (1,5,7),true,(118321/500000)⟩, ⟨areaIndex (0,1,7),true,(4181/31250)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[7, 305, 18, 307, 340, 22, 36],⟨areaIndex (0,2,8),true,(186201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[8, 306, 19, 308, 31, 5],⟨areaIndex (0,5,8),true,(6769/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[9, 307, 20, 309, 43, 44, 15],⟨areaIndex (1,2,8),true,(613/6250)⟩⟩, .regular ⟨.polynomial 24,[12, 308],⟨areaIndex (1,3,5),true,(148211/200000)⟩⟩,
   .regular ⟨.polynomial 25,[19, 309],⟨areaIndex (2,3,5),true,(43939/62500)⟩⟩, .regular ⟨.polynomial 26,[16, 342, 331],⟨areaIndex (0,1,3),true,(19987/62500)⟩⟩,
   .regular ⟨.polynomial 27,[341, 4, 313],⟨areaIndex (0,4,5),true,(9197/31250)⟩⟩, .regular ⟨.polynomial 28,[11, 339, 311],⟨areaIndex (0,5,9),true,(510881/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[305, 12, 340],⟨areaIndex (5,7,9),false,(28891/62500)⟩⟩, .regular ⟨.polynomial 29,[12, 341, 312],⟨areaIndex (0,8,9),true,(2037/6250)⟩⟩,
   .regular ⟨.polynomial 47,[336, 44, 12],⟨areaIndex (1,3,4),true,(334917/1000000)⟩⟩, .regular ⟨.polynomial 48,[44, 12, 318],⟨areaIndex (1,4,5),true,(359581/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(359581/1000000)⟩, ⟨areaIndex (1,3,4),true,(334917/1000000)⟩, ⟨areaIndex (0,8,9),true,(2037/6250)⟩,
   ⟨areaIndex (5,7,9),false,(28891/62500)⟩, ⟨areaIndex (0,5,9),true,(510881/1000000)⟩, ⟨areaIndex (0,4,5),true,(9197/31250)⟩,
   ⟨areaIndex (0,1,3),true,(19987/62500)⟩, ⟨areaIndex (2,3,5),true,(43939/62500)⟩, ⟨areaIndex (1,3,5),true,(148211/200000)⟩,
   ⟨areaIndex (1,2,8),true,(613/6250)⟩, ⟨areaIndex (0,5,8),true,(6769/62500)⟩, ⟨areaIndex (0,2,8),true,(186201/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 30,[44, 12, 319],⟨areaIndex (2,4,5),true,(71473/200000)⟩⟩, .regular ⟨.polynomial 31,[332, 25, 319],⟨areaIndex (2,4,9),true,(307147/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[29, 26, 317],⟨areaIndex (2,8,9),true,(317321/1000000)⟩⟩, .regular ⟨.polynomial 33,[324, 29, 320],⟨areaIndex (3,5,7),true,(309129/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[323, 34, 321],⟨areaIndex (4,5,7),true,(56743/200000)⟩⟩, .regular ⟨.polynomial 49,[11, 5, 359, 6, 312],⟨areaIndex (0,1,4),true,(147589/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[363, 13, 40, 348, 319],⟨areaIndex (1,2,5),true,(173/1600)⟩⟩, .regular ⟨.polynomial 2,[364, 5, 359, 347, 319],⟨areaIndex (1,2,4),true,(50279/500000)⟩⟩,
   .regular ⟨.polynomial 36,[350, 4, 346, 15, 315],⟨areaIndex (2,3,7),true,(11883/125000)⟩⟩, .regular ⟨.polynomial 37,[14, 326, 25, 328, 28],⟨areaIndex (0,5,8),true,(108399/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[18, 327, 32, 331, 30],⟨areaIndex (1,5,8),true,(181/1250)⟩⟩, .regular ⟨.polynomial 6,[18, 328, 58, 332, 31],⟨areaIndex (2,5,8),true,(127921/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(127921/1000000)⟩, ⟨areaIndex (1,5,8),true,(181/1250)⟩, ⟨areaIndex (0,5,8),true,(108399/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(11883/125000)⟩, ⟨areaIndex (1,2,4),true,(50279/500000)⟩, ⟨areaIndex (1,2,5),true,(173/1600)⟩,
   ⟨areaIndex (0,1,4),true,(147589/1000000)⟩, ⟨areaIndex (4,5,7),true,(56743/200000)⟩, ⟨areaIndex (3,5,7),true,(309129/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(317321/1000000)⟩, ⟨areaIndex (2,4,9),true,(307147/1000000)⟩, ⟨areaIndex (2,4,5),true,(71473/200000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 38,[46, 350, 59, 18, 28, 354, 319],⟨areaIndex (0,2,7),true,(13751/125000)⟩⟩, .regular ⟨.polynomial 7,[12, 351, 8, 355, 344, 21, 321],⟨areaIndex (2,5,7),true,(80443/500000)⟩⟩,
   .regular ⟨.polynomial 13,[6, 10, 345, 22, 39, 340, 290],⟨areaIndex (1,4,7),true,(23991/200000)⟩⟩, .regular ⟨.polynomial 14,[21, 334, 23, 362, 369, 339, 326],⟨areaIndex (1,4,8),true,(121921/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[59, 335, 23, 363, 50, 340, 327],⟨areaIndex (2,4,8),true,(136767/1000000)⟩⟩, .regular ⟨.polynomial 40,[4, 366, 8],⟨areaIndex (0,2,3),true,(37259/125000)⟩⟩,
   .regular ⟨.polynomial 41,[365, 8, 337],⟨areaIndex (0,4,5),true,(294399/1000000)⟩⟩, .regular ⟨.polynomial 18,[357, 4, 33],⟨areaIndex (1,3,4),true,(33499/100000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 9, 339],⟨areaIndex (1,4,5),true,(359721/1000000)⟩⟩, .regular ⟨.polynomial 43,[12, 352, 35],⟨areaIndex (2,3,4),true,(310099/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[5, 10, 341],⟨areaIndex (2,4,5),true,(44711/125000)⟩⟩, .regular ⟨.polynomial 21,[0],⟨areaIndex (2,4,9),false,(80289/125000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(80289/125000)⟩, ⟨areaIndex (2,4,5),true,(44711/125000)⟩, ⟨areaIndex (2,3,4),true,(310099/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(359721/1000000)⟩, ⟨areaIndex (1,3,4),true,(33499/100000)⟩, ⟨areaIndex (0,4,5),true,(294399/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(37259/125000)⟩, ⟨areaIndex (2,4,8),true,(136767/1000000)⟩, ⟨areaIndex (1,4,8),true,(121921/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(23991/200000)⟩, ⟨areaIndex (2,5,7),true,(80443/500000)⟩, ⟨areaIndex (0,2,7),true,(13751/125000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 50,[59],⟨areaIndex (2,5,9),false,(845089/1000000)⟩⟩, .support 45 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [20, 28] ⟨areaIndex (4,5,9),true,(77757/500000)⟩,
   .regular ⟨.polynomial 22,[7],⟨areaIndex (0,2,5),true,(294399/1000000)⟩⟩, .regular ⟨.polynomial 23,[34],⟨areaIndex (3,4,5),false,(18561/62500)⟩⟩,
   .regular ⟨.polynomial 46,[6],⟨areaIndex (2,4,5),false,(689901/1000000)⟩⟩, .regular ⟨.polynomial 46,[6],⟨areaIndex (2,3,4),false,(80289/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[343, 21, 379, 17, 377, 13, 354],⟨areaIndex (4,7,8),true,(97747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[341, 350, 21, 378, 37, 11, 39],⟨areaIndex (1,3,8),true,(372817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[342, 351, 22, 379, 14, 10, 39],⟨areaIndex (2,3,8),true,(8717/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[343, 352, 23, 380, 20, 364, 19],⟨areaIndex (2,7,8),true,(51627/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[344, 353, 24, 381, 383, 48, 30],⟨areaIndex (3,7,8),true,(61597/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[344, 351, 379, 51, 392, 28, 375],⟨areaIndex (1,2,7),true,(47299/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(47299/500000)⟩, ⟨areaIndex (3,7,8),true,(61597/500000)⟩, ⟨areaIndex (2,7,8),true,(51627/500000)⟩,
   ⟨areaIndex (2,3,8),true,(8717/25000)⟩, ⟨areaIndex (1,3,8),true,(372817/1000000)⟩, ⟨areaIndex (4,7,8),true,(97747/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(80289/125000)⟩, ⟨areaIndex (2,4,5),false,(689901/1000000)⟩, ⟨areaIndex (3,4,5),false,(18561/62500)⟩,
   ⟨areaIndex (0,2,5),true,(294399/1000000)⟩, ⟨areaIndex (4,5,9),true,(77757/500000)⟩, ⟨areaIndex (2,5,9),false,(845089/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[54, 1, 57, 374, 376, 369, 33],⟨areaIndex (2,7,9),true,(121203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 51, 368, 28, 394, 43, 31],⟨areaIndex (0,1,7),true,(33479/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 52, 369, 29, 31, 46, 17],⟨areaIndex (1,5,7),true,(237003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 53, 370, 30, 48, 7, 23],⟨areaIndex (1,7,8),true,(141387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 54, 371, 31, 316, 366],⟨areaIndex (3,5,7),false,(313837/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 55, 372, 32, 12, 13],⟨areaIndex (4,5,7),false,(530903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[318, 363, 30, 9, 384, 349],⟨areaIndex (1,3,8),false,(11554/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[14, 362, 31, 26, 19, 18],⟨areaIndex (2,8,9),false,(693571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[20, 362, 7, 375, 17, 25, 48],⟨areaIndex (0,5,7),true,(325743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[21, 363, 8, 376, 56, 392, 47],⟨areaIndex (0,7,8),true,(70109/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[2, 361, 9, 12, 24, 370, 369],⟨areaIndex (3,4,7),true,(12211/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 364, 12, 368, 55, 8],⟨areaIndex (1,5,8),true,(28983/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(28983/200000)⟩, ⟨areaIndex (3,4,7),true,(12211/100000)⟩, ⟨areaIndex (0,7,8),true,(70109/500000)⟩,
   ⟨areaIndex (0,5,7),true,(325743/1000000)⟩, ⟨areaIndex (2,8,9),false,(693571/1000000)⟩, ⟨areaIndex (1,3,8),false,(11554/15625)⟩,
   ⟨areaIndex (4,5,7),false,(530903/1000000)⟩, ⟨areaIndex (3,5,7),false,(313837/500000)⟩, ⟨areaIndex (1,7,8),true,(141387/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(237003/1000000)⟩, ⟨areaIndex (0,1,7),true,(33479/250000)⟩, ⟨areaIndex (2,7,9),true,(121203/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[7, 365, 13, 369, 55, 34],⟨areaIndex (2,5,8),true,(64001/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[7, 366, 18, 368, 401, 22, 36],⟨areaIndex (0,2,8),true,(37337/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[8, 367, 19, 369, 31, 5],⟨areaIndex (0,5,8),true,(13579/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[9, 368, 20, 370, 43, 44, 15],⟨areaIndex (1,2,8),true,(24533/250000)⟩⟩,
   .regular ⟨.polynomial 24,[12, 369],⟨areaIndex (1,3,5),true,(741237/1000000)⟩⟩, .regular ⟨.polynomial 25,[19, 370],⟨areaIndex (2,3,5),true,(10986/15625)⟩⟩,
   .regular ⟨.polynomial 26,[16, 403, 392],⟨areaIndex (0,1,3),true,(79979/250000)⟩⟩, .regular ⟨.polynomial 27,[402, 4, 374],⟨areaIndex (0,4,5),true,(36829/125000)⟩⟩,
   .regular ⟨.polynomial 28,[11, 400, 372],⟨areaIndex (0,5,9),true,(511743/1000000)⟩⟩, .regular ⟨.polynomial 28,[366, 12, 401],⟨areaIndex (5,7,9),false,(230697/500000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 402, 373],⟨areaIndex (0,8,9),true,(163109/500000)⟩⟩, .regular ⟨.polynomial 47,[397, 44, 12],⟨areaIndex (1,3,4),true,(67013/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(67013/200000)⟩, ⟨areaIndex (0,8,9),true,(163109/500000)⟩, ⟨areaIndex (5,7,9),false,(230697/500000)⟩,
   ⟨areaIndex (0,5,9),true,(511743/1000000)⟩, ⟨areaIndex (0,4,5),true,(36829/125000)⟩, ⟨areaIndex (0,1,3),true,(79979/250000)⟩,
   ⟨areaIndex (2,3,5),true,(10986/15625)⟩, ⟨areaIndex (1,3,5),true,(741237/1000000)⟩, ⟨areaIndex (1,2,8),true,(24533/250000)⟩,
   ⟨areaIndex (0,5,8),true,(13579/125000)⟩, ⟨areaIndex (0,2,8),true,(37337/200000)⟩, ⟨areaIndex (2,5,8),true,(64001/500000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 48,[44, 12, 379],⟨areaIndex (1,4,5),true,(89959/250000)⟩⟩, .regular ⟨.polynomial 30,[44, 12, 380],⟨areaIndex (2,4,5),true,(357769/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[393, 25, 380],⟨areaIndex (2,4,9),true,(307203/1000000)⟩⟩, .regular ⟨.polynomial 32,[29, 26, 378],⟨areaIndex (2,8,9),true,(317457/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[385, 29, 381],⟨areaIndex (3,5,7),true,(154597/500000)⟩⟩, .regular ⟨.polynomial 34,[384, 34, 382],⟨areaIndex (4,5,7),true,(283747/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[11, 5, 420, 6, 373],⟨areaIndex (0,1,4),true,(14773/100000)⟩⟩, .regular ⟨.polynomial 35,[424, 13, 40, 409, 380],⟨areaIndex (1,2,5),true,(108203/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[425, 5, 420, 408, 380],⟨areaIndex (1,2,4),true,(50283/500000)⟩⟩, .regular ⟨.polynomial 36,[411, 4, 407, 15, 376],⟨areaIndex (2,3,7),true,(47539/500000)⟩⟩,
   .regular ⟨.polynomial 37,[14, 387, 25, 389, 28],⟨areaIndex (0,5,8),true,(108673/1000000)⟩⟩, .regular ⟨.polynomial 5,[18, 388, 32, 392, 30],⟨areaIndex (1,5,8),true,(144941/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(144941/1000000)⟩, ⟨areaIndex (0,5,8),true,(108673/1000000)⟩, ⟨areaIndex (2,3,7),true,(47539/500000)⟩,
   ⟨areaIndex (1,2,4),true,(50283/500000)⟩, ⟨areaIndex (1,2,5),true,(108203/1000000)⟩, ⟨areaIndex (0,1,4),true,(14773/100000)⟩,
   ⟨areaIndex (4,5,7),true,(283747/1000000)⟩, ⟨areaIndex (3,5,7),true,(154597/500000)⟩, ⟨areaIndex (2,8,9),true,(317457/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(307203/1000000)⟩, ⟨areaIndex (2,4,5),true,(357769/1000000)⟩, ⟨areaIndex (1,4,5),true,(89959/250000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 6,[18, 389, 58, 393, 31],⟨areaIndex (2,5,8),true,(64007/500000)⟩⟩, .regular ⟨.polynomial 38,[46, 411, 59, 18, 28, 415, 380],⟨areaIndex (0,2,7),true,(55113/500000)⟩⟩,
   .regular ⟨.polynomial 7,[12, 412, 8, 416, 405, 21, 382],⟨areaIndex (2,5,7),true,(80479/500000)⟩⟩, .regular ⟨.polynomial 13,[6, 10, 406, 22, 39, 401, 351],⟨areaIndex (1,4,7),true,(23997/200000)⟩⟩,
   .regular ⟨.polynomial 14,[21, 395, 23, 423, 430, 400, 387],⟨areaIndex (1,4,8),true,(60977/500000)⟩⟩, .regular ⟨.polynomial 39,[59, 396, 23, 424, 50, 401, 388],⟨areaIndex (2,4,8),true,(136897/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 427, 8],⟨areaIndex (0,2,3),true,(4661/15625)⟩⟩, .regular ⟨.polynomial 41,[426, 8, 398],⟨areaIndex (0,4,5),true,(294673/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[418, 4, 33],⟨areaIndex (1,3,4),true,(67019/200000)⟩⟩, .regular ⟨.polynomial 19,[4, 9, 400],⟨areaIndex (1,4,5),true,(71979/200000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 413, 35],⟨areaIndex (2,3,4),true,(77547/250000)⟩⟩, .regular ⟨.polynomial 44,[5, 10, 402],⟨areaIndex (2,4,5),true,(357911/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(357911/1000000)⟩, ⟨areaIndex (2,3,4),true,(77547/250000)⟩, ⟨areaIndex (1,4,5),true,(71979/200000)⟩,
   ⟨areaIndex (1,3,4),true,(67019/200000)⟩, ⟨areaIndex (0,4,5),true,(294673/1000000)⟩, ⟨areaIndex (0,2,3),true,(4661/15625)⟩,
   ⟨areaIndex (2,4,8),true,(136897/1000000)⟩, ⟨areaIndex (1,4,8),true,(60977/500000)⟩, ⟨areaIndex (1,4,7),true,(23997/200000)⟩,
   ⟨areaIndex (2,5,7),true,(80479/500000)⟩, ⟨areaIndex (0,2,7),true,(55113/500000)⟩, ⟨areaIndex (2,5,8),true,(64007/500000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 21,[0],⟨areaIndex (2,4,9),false,(642089/1000000)⟩⟩, .regular ⟨.polynomial 50,[59],⟨areaIndex (2,5,9),false,(422243/500000)⟩⟩,
   .support 45 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [20, 28] ⟨areaIndex (4,5,9),true,(155771/1000000)⟩, .regular ⟨.polynomial 22,[7],⟨areaIndex (0,2,5),true,(294673/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[34],⟨areaIndex (3,4,5),false,(4639/15625)⟩⟩, .regular ⟨.polynomial 46,[6],⟨areaIndex (2,4,5),false,(172453/250000)⟩⟩,
   .regular ⟨.polynomial 46,[6],⟨areaIndex (2,3,4),false,(642089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[404, 21, 440, 17, 438, 13, 415],⟨areaIndex (4,7,8),true,(97761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[402, 411, 21, 439, 37, 11, 39],⟨areaIndex (1,3,8),true,(372951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[403, 412, 22, 440, 14, 10, 39],⟨areaIndex (2,3,8),true,(174439/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[404, 413, 23, 441, 20, 425, 19],⟨areaIndex (2,7,8),true,(103289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[405, 414, 24, 442, 444, 48, 30],⟨areaIndex (3,7,8),true,(123223/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(123223/1000000)⟩, ⟨areaIndex (2,7,8),true,(103289/1000000)⟩, ⟨areaIndex (2,3,8),true,(174439/500000)⟩,
   ⟨areaIndex (1,3,8),true,(372951/1000000)⟩, ⟨areaIndex (4,7,8),true,(97761/1000000)⟩, ⟨areaIndex (2,3,4),false,(642089/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(172453/250000)⟩, ⟨areaIndex (3,4,5),false,(4639/15625)⟩, ⟨areaIndex (0,2,5),true,(294673/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(155771/1000000)⟩, ⟨areaIndex (2,5,9),false,(422243/500000)⟩, ⟨areaIndex (2,4,9),false,(642089/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[405, 412, 440, 51, 453, 28, 436],⟨areaIndex (1,2,7),true,(47303/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[54, 1, 57, 435, 437, 430, 33],⟨areaIndex (2,7,9),true,(121229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 51, 429, 28, 455, 43, 31],⟨areaIndex (0,1,7),true,(13397/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 52, 430, 29, 31, 46, 17],⟨areaIndex (1,5,7),true,(237161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 53, 431, 30, 48, 7, 23],⟨areaIndex (1,7,8),true,(17683/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 54, 432, 31, 377, 427],⟨areaIndex (3,5,7),false,(125511/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 55, 433, 32, 12, 13],⟨areaIndex (4,5,7),false,(265379/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[379, 424, 30, 9, 445, 410],⟨areaIndex (1,3,8),false,(369677/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[14, 423, 31, 26, 19, 18],⟨areaIndex (2,8,9),false,(693073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[20, 423, 7, 436, 17, 25, 48],⟨areaIndex (0,5,7),true,(326113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[21, 424, 8, 437, 56, 453, 47],⟨areaIndex (0,7,8),true,(35087/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[2, 422, 9, 12, 24, 431, 430],⟨areaIndex (3,4,7),true,(122143/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(122143/1000000)⟩, ⟨areaIndex (0,7,8),true,(35087/250000)⟩, ⟨areaIndex (0,5,7),true,(326113/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(693073/1000000)⟩, ⟨areaIndex (1,3,8),false,(369677/500000)⟩, ⟨areaIndex (4,5,7),false,(265379/500000)⟩,
   ⟨areaIndex (3,5,7),false,(125511/200000)⟩, ⟨areaIndex (1,7,8),true,(17683/125000)⟩, ⟨areaIndex (1,5,7),true,(237161/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(13397/100000)⟩, ⟨areaIndex (2,7,9),true,(121229/1000000)⟩, ⟨areaIndex (1,2,7),true,(47303/500000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 425, 12, 429, 55, 8],⟨areaIndex (1,5,8),true,(4531/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[7, 426, 13, 430, 55, 34],⟨areaIndex (2,5,8),true,(8003/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[7, 427, 18, 429, 462, 22, 36],⟨areaIndex (0,2,8),true,(186901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[8, 428, 19, 430, 31, 5],⟨areaIndex (0,5,8),true,(54387/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[9, 429, 20, 431, 43, 44, 15],⟨areaIndex (1,2,8),true,(49077/500000)⟩⟩, .regular ⟨.polynomial 24,[12, 430],⟨areaIndex (1,3,5),true,(370657/500000)⟩⟩,
   .regular ⟨.polynomial 25,[19, 431],⟨areaIndex (2,3,5),true,(703139/1000000)⟩⟩, .regular ⟨.polynomial 26,[16, 464, 453],⟨areaIndex (0,1,3),true,(31997/100000)⟩⟩,
   .regular ⟨.polynomial 27,[463, 4, 435],⟨areaIndex (0,4,5),true,(147387/500000)⟩⟩, .regular ⟨.polynomial 28,[11, 461, 433],⟨areaIndex (0,5,9),true,(512113/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[427, 12, 462],⟨areaIndex (5,7,9),false,(14407/31250)⟩⟩, .regular ⟨.polynomial 29,[12, 463, 434],⟨areaIndex (0,8,9),true,(81587/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(81587/250000)⟩, ⟨areaIndex (5,7,9),false,(14407/31250)⟩, ⟨areaIndex (0,5,9),true,(512113/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(147387/500000)⟩, ⟨areaIndex (0,1,3),true,(31997/100000)⟩, ⟨areaIndex (2,3,5),true,(703139/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(370657/500000)⟩, ⟨areaIndex (1,2,8),true,(49077/500000)⟩, ⟨areaIndex (0,5,8),true,(54387/500000)⟩,
   ⟨areaIndex (0,2,8),true,(186901/1000000)⟩, ⟨areaIndex (2,5,8),true,(8003/62500)⟩, ⟨areaIndex (1,5,8),true,(4531/31250)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 47,[458, 44, 12],⟨areaIndex (1,3,4),true,(41891/125000)⟩⟩, .regular ⟨.polynomial 48,[44, 12, 440],⟨areaIndex (1,4,5),true,(179973/500000)⟩⟩,
   .regular ⟨.polynomial 30,[44, 12, 441],⟨areaIndex (2,4,5),true,(71589/200000)⟩⟩, .regular ⟨.polynomial 31,[454, 25, 441],⟨areaIndex (2,4,9),true,(307229/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[29, 26, 439],⟨areaIndex (2,8,9),true,(158759/500000)⟩⟩, .regular ⟨.polynomial 33,[446, 29, 442],⟨areaIndex (3,5,7),true,(309223/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[445, 34, 443],⟨areaIndex (4,5,7),true,(283761/1000000)⟩⟩, .regular ⟨.polynomial 49,[11, 5, 481, 6, 434],⟨areaIndex (0,1,4),true,(147791/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[485, 13, 40, 470, 441],⟨areaIndex (1,2,5),true,(27059/250000)⟩⟩, .regular ⟨.polynomial 2,[486, 5, 481, 469, 441],⟨areaIndex (1,2,4),true,(10057/100000)⟩⟩,
   .regular ⟨.polynomial 36,[472, 4, 468, 15, 437],⟨areaIndex (2,3,7),true,(23771/250000)⟩⟩, .regular ⟨.polynomial 37,[14, 448, 25, 450, 28],⟨areaIndex (0,5,8),true,(13599/125000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(13599/125000)⟩, ⟨areaIndex (2,3,7),true,(23771/250000)⟩, ⟨areaIndex (1,2,4),true,(10057/100000)⟩,
   ⟨areaIndex (1,2,5),true,(27059/250000)⟩, ⟨areaIndex (0,1,4),true,(147791/1000000)⟩, ⟨areaIndex (4,5,7),true,(283761/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(309223/1000000)⟩, ⟨areaIndex (2,8,9),true,(158759/500000)⟩, ⟨areaIndex (2,4,9),true,(307229/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(71589/200000)⟩, ⟨areaIndex (1,4,5),true,(179973/500000)⟩, ⟨areaIndex (1,3,4),true,(41891/125000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 5,[18, 449, 32, 453, 30],⟨areaIndex (1,5,8),true,(36251/250000)⟩⟩, .regular ⟨.polynomial 6,[18, 450, 58, 454, 31],⟨areaIndex (2,5,8),true,(64027/500000)⟩⟩,
   .regular ⟨.polynomial 38,[46, 472, 59, 18, 28, 476, 441],⟨areaIndex (0,2,7),true,(110319/1000000)⟩⟩, .regular ⟨.polynomial 7,[12, 473, 8, 477, 466, 21, 443],⟨areaIndex (2,5,7),true,(160989/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[6, 10, 467, 22, 39, 462, 412],⟨areaIndex (1,4,7),true,(119999/1000000)⟩⟩, .regular ⟨.polynomial 14,[21, 456, 23, 484, 491, 461, 448],⟨areaIndex (1,4,8),true,(121967/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[59, 457, 23, 485, 50, 462, 449],⟨areaIndex (2,4,8),true,(68477/500000)⟩⟩, .regular ⟨.polynomial 40,[4, 488, 8],⟨areaIndex (0,2,3),true,(298403/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[487, 8, 459],⟨areaIndex (0,4,5),true,(36849/125000)⟩⟩, .regular ⟨.polynomial 18,[479, 4, 33],⟨areaIndex (1,3,4),true,(167571/500000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 9, 461],⟨areaIndex (1,4,5),true,(359971/1000000)⟩⟩, .regular ⟨.polynomial 43,[12, 474, 35],⟨areaIndex (2,3,4),true,(310227/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(310227/1000000)⟩, ⟨areaIndex (1,4,5),true,(359971/1000000)⟩, ⟨areaIndex (1,3,4),true,(167571/500000)⟩,
   ⟨areaIndex (0,4,5),true,(36849/125000)⟩, ⟨areaIndex (0,2,3),true,(298403/1000000)⟩, ⟨areaIndex (2,4,8),true,(68477/500000)⟩,
   ⟨areaIndex (1,4,8),true,(121967/1000000)⟩, ⟨areaIndex (1,4,7),true,(119999/1000000)⟩, ⟨areaIndex (2,5,7),true,(160989/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(110319/1000000)⟩, ⟨areaIndex (2,5,8),true,(64027/500000)⟩, ⟨areaIndex (1,5,8),true,(36251/250000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 44,[5, 10, 463],⟨areaIndex (2,4,5),true,(44751/125000)⟩⟩, .regular ⟨.polynomial 21,[0],⟨areaIndex (2,4,9),false,(80249/125000)⟩⟩,
   .regular ⟨.polynomial 50,[59],⟨areaIndex (2,5,9),false,(844229/1000000)⟩⟩, .support 45 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [20, 28] ⟨areaIndex (4,5,9),true,(155881/1000000)⟩,
   .regular ⟨.polynomial 22,[7],⟨areaIndex (0,2,5),true,(36849/125000)⟩⟩, .regular ⟨.polynomial 23,[34],⟨areaIndex (3,4,5),false,(296861/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[6],⟨areaIndex (2,4,5),false,(689773/1000000)⟩⟩, .regular ⟨.polynomial 46,[6],⟨areaIndex (2,3,4),false,(80249/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[465, 21, 501, 17, 499, 13, 476],⟨areaIndex (4,7,8),true,(97767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[463, 472, 21, 500, 37, 11, 39],⟨areaIndex (1,3,8),true,(373009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[464, 473, 22, 501, 14, 10, 39],⟨areaIndex (2,3,8),true,(348963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[465, 474, 23, 502, 20, 486, 19],⟨areaIndex (2,7,8),true,(12913/125000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(12913/125000)⟩, ⟨areaIndex (2,3,8),true,(348963/1000000)⟩, ⟨areaIndex (1,3,8),true,(373009/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(97767/1000000)⟩, ⟨areaIndex (2,3,4),false,(80249/125000)⟩, ⟨areaIndex (2,4,5),false,(689773/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(296861/1000000)⟩, ⟨areaIndex (0,2,5),true,(36849/125000)⟩, ⟨areaIndex (4,5,9),true,(155881/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(844229/1000000)⟩, ⟨areaIndex (2,4,9),false,(80249/125000)⟩, ⟨areaIndex (2,4,5),true,(44751/125000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[466, 475, 24, 503, 505, 48, 30],⟨areaIndex (3,7,8),true,(30809/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[466, 473, 501, 51, 514, 28, 497],⟨areaIndex (1,2,7),true,(94609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[54, 1, 57, 496, 498, 491, 33],⟨areaIndex (2,7,9),true,(121241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 51, 490, 28, 516, 43, 31],⟨areaIndex (0,1,7),true,(66997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 52, 491, 29, 31, 46, 17],⟨areaIndex (1,5,7),true,(59307/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 53, 492, 30, 48, 7, 23],⟨areaIndex (1,7,8),true,(17687/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 54, 493, 31, 438, 488],⟨areaIndex (3,5,7),false,(627503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 55, 494, 32, 12, 13],⟨areaIndex (4,5,7),false,(106139/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[440, 485, 30, 9, 506, 471],⟨areaIndex (1,3,8),false,(739311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[14, 484, 31, 26, 19, 18],⟨areaIndex (2,8,9),false,(34643/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[20, 484, 7, 497, 17, 25, 48],⟨areaIndex (0,5,7),true,(326273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[21, 485, 8, 498, 56, 514, 47],⟨areaIndex (0,7,8),true,(28081/200000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(28081/200000)⟩, ⟨areaIndex (0,5,7),true,(326273/1000000)⟩, ⟨areaIndex (2,8,9),false,(34643/50000)⟩,
   ⟨areaIndex (1,3,8),false,(739311/1000000)⟩, ⟨areaIndex (4,5,7),false,(106139/200000)⟩, ⟨areaIndex (3,5,7),false,(627503/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(17687/125000)⟩, ⟨areaIndex (1,5,7),true,(59307/250000)⟩, ⟨areaIndex (0,1,7),true,(66997/500000)⟩,
   ⟨areaIndex (2,7,9),true,(121241/1000000)⟩, ⟨areaIndex (1,2,7),true,(94609/1000000)⟩, ⟨areaIndex (3,7,8),true,(30809/250000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[2, 483, 9, 12, 24, 492, 491],⟨areaIndex (3,4,7),true,(122157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 486, 12, 490, 55, 8],⟨areaIndex (1,5,8),true,(72513/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[7, 487, 13, 491, 55, 34],⟨areaIndex (2,5,8),true,(128069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[7, 488, 18, 490, 523, 22, 36],⟨areaIndex (0,2,8),true,(93497/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[8, 489, 19, 491, 31, 5],⟨areaIndex (0,5,8),true,(27209/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[9, 490, 20, 492, 43, 44, 15],⟨areaIndex (1,2,8),true,(24541/250000)⟩⟩,
   .regular ⟨.polynomial 24,[12, 491],⟨areaIndex (1,3,5),true,(370673/500000)⟩⟩, .regular ⟨.polynomial 25,[19, 492],⟨areaIndex (2,3,5),true,(351577/500000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 525, 514],⟨areaIndex (0,1,3),true,(159997/500000)⟩⟩, .regular ⟨.polynomial 27,[524, 4, 496],⟨areaIndex (0,4,5),true,(73709/250000)⟩⟩,
   .regular ⟨.polynomial 28,[11, 522, 494],⟨areaIndex (0,5,9),true,(512273/1000000)⟩⟩, .regular ⟨.polynomial 29,[11, 523, 494],⟨areaIndex (0,8,9),true,(65281/200000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(65281/200000)⟩, ⟨areaIndex (0,5,9),true,(512273/1000000)⟩, ⟨areaIndex (0,4,5),true,(73709/250000)⟩,
   ⟨areaIndex (0,1,3),true,(159997/500000)⟩, ⟨areaIndex (2,3,5),true,(351577/500000)⟩, ⟨areaIndex (1,3,5),true,(370673/500000)⟩,
   ⟨areaIndex (1,2,8),true,(24541/250000)⟩, ⟨areaIndex (0,5,8),true,(27209/250000)⟩, ⟨areaIndex (0,2,8),true,(93497/500000)⟩,
   ⟨areaIndex (2,5,8),true,(128069/1000000)⟩, ⟨areaIndex (1,5,8),true,(72513/500000)⟩, ⟨areaIndex (3,4,7),true,(122157/1000000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 47,[518, 43, 11],⟨areaIndex (1,3,4),true,(83789/250000)⟩⟩, .regular ⟨.polynomial 48,[43, 11, 500],⟨areaIndex (1,4,5),true,(359993/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[43, 11, 501],⟨areaIndex (2,4,5),true,(358023/1000000)⟩⟩, .regular ⟨.polynomial 31,[514, 24, 501],⟨areaIndex (2,4,9),true,(307241/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[28, 25, 499],⟨areaIndex (2,8,9),true,(63509/200000)⟩⟩, .regular ⟨.polynomial 33,[506, 28, 502],⟨areaIndex (3,5,7),true,(77309/250000)⟩⟩,
   .regular ⟨.polynomial 34,[505, 33, 503],⟨areaIndex (4,5,7),true,(283767/1000000)⟩⟩, .regular ⟨.polynomial 49,[10, 5, 541, 6, 494],⟨areaIndex (0,1,4),true,(73909/500000)⟩⟩,
   .regular ⟨.polynomial 2,[545, 4, 540, 528, 500],⟨areaIndex (1,2,4),true,(25143/250000)⟩⟩, .regular ⟨.polynomial 36,[531, 3, 527, 13, 496],⟨areaIndex (2,3,7),true,(47543/500000)⟩⟩,
   .regular ⟨.polynomial 37,[12, 507, 23, 509, 26],⟨areaIndex (0,5,8),true,(27211/250000)⟩⟩, .regular ⟨.polynomial 6,[15, 508, 55, 512, 28],⟨areaIndex (2,5,8),true,(128071/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(128071/1000000)⟩, ⟨areaIndex (0,5,8),true,(27211/250000)⟩, ⟨areaIndex (2,3,7),true,(47543/500000)⟩,
   ⟨areaIndex (1,2,4),true,(25143/250000)⟩, ⟨areaIndex (0,1,4),true,(73909/500000)⟩, ⟨areaIndex (4,5,7),true,(283767/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(77309/250000)⟩, ⟨areaIndex (2,8,9),true,(63509/200000)⟩, ⟨areaIndex (2,4,9),true,(307241/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(358023/1000000)⟩, ⟨areaIndex (1,4,5),true,(359993/1000000)⟩, ⟨areaIndex (1,3,4),true,(83789/250000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 38,[43, 530, 56, 15, 25, 534, 499],⟨areaIndex (0,2,7),true,(110359/1000000)⟩⟩, .regular ⟨.polynomial 7,[10, 531, 6, 535, 524, 18, 501],⟨areaIndex (2,5,7),true,(80501/500000)⟩⟩,
   .regular ⟨.polynomial 13,[5, 8, 525, 19, 36, 520, 470],⟨areaIndex (1,4,7),true,(30001/250000)⟩⟩, .regular ⟨.polynomial 14,[18, 514, 20, 542, 549, 519, 506],⟨areaIndex (1,4,8),true,(121973/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[56, 515, 20, 543, 47, 520, 507],⟨areaIndex (2,4,8),true,(136979/1000000)⟩⟩, .regular ⟨.polynomial 40,[4, 546, 7],⟨areaIndex (0,2,3),true,(59689/200000)⟩⟩,
   .regular ⟨.polynomial 41,[545, 7, 517],⟨areaIndex (0,4,5),true,(73711/250000)⟩⟩, .regular ⟨.polynomial 18,[537, 4, 30],⟨areaIndex (1,3,4),true,(335161/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 531, 31],⟨areaIndex (2,3,4),true,(310243/1000000)⟩⟩, .regular ⟨.polynomial 44,[4, 9, 520],⟨areaIndex (2,4,5),true,(7161/20000)⟩⟩,
   .regular ⟨.polynomial 21,[0],⟨areaIndex (2,4,9),false,(12839/20000)⟩⟩, .regular ⟨.polynomial 50,[55],⟨areaIndex (2,5,9),false,(844119/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(844119/1000000)⟩, ⟨areaIndex (2,4,9),false,(12839/20000)⟩, ⟨areaIndex (2,4,5),true,(7161/20000)⟩,
   ⟨areaIndex (2,3,4),true,(310243/1000000)⟩, ⟨areaIndex (1,3,4),true,(335161/1000000)⟩, ⟨areaIndex (0,4,5),true,(73711/250000)⟩,
   ⟨areaIndex (0,2,3),true,(59689/200000)⟩, ⟨areaIndex (2,4,8),true,(136979/1000000)⟩, ⟨areaIndex (1,4,8),true,(121973/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(30001/250000)⟩, ⟨areaIndex (2,5,7),true,(80501/500000)⟩, ⟨areaIndex (0,2,7),true,(110359/1000000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 22,[5],⟨areaIndex (0,2,5),true,(73711/250000)⟩⟩, .regular ⟨.polynomial 23,[29],⟨areaIndex (3,4,5),false,(148423/500000)⟩⟩,
   .regular ⟨.polynomial 46,[5],⟨areaIndex (2,4,5),false,(689757/1000000)⟩⟩, .regular ⟨.polynomial 46,[5],⟨areaIndex (2,3,4),false,(12839/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[521, 18, 557, 15, 555, 11, 532],⟨areaIndex (4,7,8),true,(9777/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[519, 528, 18, 556, 32, 9, 34],⟨areaIndex (1,3,8),true,(186517/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[520, 529, 19, 557, 12, 9, 34],⟨areaIndex (2,3,8),true,(348999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[521, 530, 20, 558, 18, 542, 17],⟨areaIndex (2,7,8),true,(103311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[522, 531, 21, 559, 561, 43, 26],⟨areaIndex (3,7,8),true,(123241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[48, 0, 51, 551, 553, 546, 28],⟨areaIndex (2,7,9),true,(60623/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 45, 545, 24, 571, 37, 26],⟨areaIndex (0,1,7),true,(33501/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[7, 46, 546, 25, 41, 5, 19],⟨areaIndex (1,7,8),true,(141511/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(141511/1000000)⟩, ⟨areaIndex (0,1,7),true,(33501/250000)⟩, ⟨areaIndex (2,7,9),true,(60623/500000)⟩,
   ⟨areaIndex (3,7,8),true,(123241/1000000)⟩, ⟨areaIndex (2,7,8),true,(103311/1000000)⟩, ⟨areaIndex (2,3,8),true,(348999/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(186517/500000)⟩, ⟨areaIndex (4,7,8),true,(9777/100000)⟩, ⟨areaIndex (2,3,4),false,(12839/20000)⟩,
   ⟨areaIndex (2,4,5),false,(689757/1000000)⟩, ⟨areaIndex (3,4,5),false,(148423/500000)⟩, ⟨areaIndex (0,2,5),true,(73711/250000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 47, 547, 26, 492, 542],⟨areaIndex (3,5,7),false,(313741/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 48, 548, 27, 10, 11],⟨areaIndex (4,5,7),false,(530669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[494, 539, 26, 7, 560, 525],⟨areaIndex (1,3,8),false,(184823/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[12, 538, 27, 22, 16, 15],⟨areaIndex (2,8,9),false,(692769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[17, 538, 6, 551, 15, 21, 41],⟨areaIndex (0,5,7),true,(326343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[18, 539, 7, 552, 49, 568, 41],⟨areaIndex (0,7,8),true,(14043/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[2, 537, 8, 10, 21, 546, 545],⟨areaIndex (3,4,7),true,(122163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[5, 540, 14, 542, 24, 2],⟨areaIndex (0,5,8),true,(108863/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[12, 541],⟨areaIndex (2,3,5),true,(703161/1000000)⟩⟩, .regular ⟨.polynomial 26,[10, 574, 563],⟨areaIndex (0,1,3),true,(80001/250000)⟩⟩,
   .regular ⟨.polynomial 27,[573, 2, 545],⟨areaIndex (0,4,5),true,(294863/1000000)⟩⟩, .regular ⟨.polynomial 28,[6, 571, 543],⟨areaIndex (0,5,9),true,(512343/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(512343/1000000)⟩, ⟨areaIndex (0,4,5),true,(294863/1000000)⟩, ⟨areaIndex (0,1,3),true,(80001/250000)⟩,
   ⟨areaIndex (2,3,5),true,(703161/1000000)⟩, ⟨areaIndex (0,5,8),true,(108863/1000000)⟩, ⟨areaIndex (3,4,7),true,(122163/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(14043/100000)⟩, ⟨areaIndex (0,5,7),true,(326343/1000000)⟩, ⟨areaIndex (2,8,9),false,(692769/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(184823/250000)⟩, ⟨areaIndex (4,5,7),false,(530669/1000000)⟩, ⟨areaIndex (3,5,7),false,(313741/500000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 29,[6, 572, 543],⟨areaIndex (0,8,9),true,(32643/100000)⟩⟩, .regular ⟨.polynomial 32,[17, 15, 544],⟨areaIndex (2,8,9),true,(317557/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[551, 17, 547],⟨areaIndex (3,5,7),true,(309241/1000000)⟩⟩, .regular ⟨.polynomial 36,[573, 0, 569, 6, 538],⟨areaIndex (2,3,7),true,(5943/62500)⟩⟩,
   .regular ⟨.polynomial 37,[5, 549, 11, 551, 14],⟨areaIndex (0,5,8),true,(54433/500000)⟩⟩, .regular ⟨.polynomial 6,[8, 550, 39, 554, 16],⟨areaIndex (2,5,8),true,(64039/500000)⟩⟩,
   .regular ⟨.polynomial 38,[29, 572, 40, 8, 13, 576, 541],⟨areaIndex (0,2,7),true,(13797/125000)⟩⟩, .regular ⟨.polynomial 39,[37, 554, 10, 582, 30, 559, 546],⟨areaIndex (2,4,8),true,(136989/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[583, 3, 555],⟨areaIndex (0,4,5),true,(147433/500000)⟩⟩, .regular ⟨.polynomial 43,[5, 568, 14],⟨areaIndex (2,3,4),true,(310251/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[2, 4, 557],⟨areaIndex (2,4,5),true,(358067/1000000)⟩⟩, .regular ⟨.polynomial 21,[0],⟨areaIndex (2,4,9),false,(641933/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(641933/1000000)⟩, ⟨areaIndex (2,4,5),true,(358067/1000000)⟩, ⟨areaIndex (2,3,4),true,(310251/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(147433/500000)⟩, ⟨areaIndex (2,4,8),true,(136989/1000000)⟩, ⟨areaIndex (0,2,7),true,(13797/125000)⟩,
   ⟨areaIndex (2,5,8),true,(64039/500000)⟩, ⟨areaIndex (0,5,8),true,(54433/500000)⟩, ⟨areaIndex (2,3,7),true,(5943/62500)⟩,
   ⟨areaIndex (3,5,7),true,(309241/1000000)⟩, ⟨areaIndex (2,8,9),true,(317557/1000000)⟩, ⟨areaIndex (0,8,9),true,(32643/100000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 22,[3],⟨areaIndex (0,2,5),true,(147433/500000)⟩⟩, .regular ⟨.polynomial 23,[16],⟨areaIndex (3,4,5),false,(296839/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[4],⟨areaIndex (2,4,5),false,(689749/1000000)⟩⟩, .regular ⟨.polynomial 46,[4],⟨areaIndex (2,3,4),false,(641933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[557, 12, 593, 9, 591, 8, 568],⟨areaIndex (4,7,8),true,(97771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[555, 564, 12, 592, 594, 22, 14],⟨areaIndex (3,7,8),true,(30811/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[27, 0, 30, 584, 586, 579, 16],⟨areaIndex (2,7,9),true,(3789/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[3, 24, 578, 15, 4, 5],⟨areaIndex (4,5,7),false,(16583/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[8, 566, 1, 579, 7, 11, 20],⟨areaIndex (0,5,7),true,(81593/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[1, 566, 4, 568, 12, 0],⟨areaIndex (0,5,8),true,(54437/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(54437/500000)⟩, ⟨areaIndex (0,5,7),true,(81593/250000)⟩, ⟨areaIndex (4,5,7),false,(16583/31250)⟩,
   ⟨areaIndex (2,7,9),true,(3789/31250)⟩, ⟨areaIndex (3,7,8),true,(30811/250000)⟩, ⟨areaIndex (4,7,8),true,(97771/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(641933/1000000)⟩, ⟨areaIndex (2,4,5),false,(689749/1000000)⟩, ⟨areaIndex (3,4,5),false,(296839/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(147433/500000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(147433/500000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(54437/500000)⟩,
   ⟨areaIndex (0,5,9),true,(512343/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(32643/100000)⟩,
   ⟨areaIndex (2,4,5),false,(689749/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(309241/1000000)⟩]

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
  have hb46 := replayFast_sound hs hx hr hb45 steps45_checked
  have hsub : exported.all (state45.contains) = true := by decide +kernel
  intro e he
  exact hb46 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppmpmpStage1
