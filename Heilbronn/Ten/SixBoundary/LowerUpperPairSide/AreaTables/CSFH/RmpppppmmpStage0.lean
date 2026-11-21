module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpppppmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(341761/500000)), ((21139/200000),(290301/500000)), ((463943/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((463943/1000000),(881577/1000000)), ((449143/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((66553/250000),(788577/1000000)), ((188467/1000000),(667593/1000000)), ((21133/200000),(580613/1000000)), ((426129/1000000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(121213/200000))]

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
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(956853301/1000000000)⟩, ⟨areaIndex (1,8,9),false,(40118268801/50000000000)⟩,
   ⟨areaIndex (1,4,9),false,(106420539997/125000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(18632159267/25000000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(440267532403/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(463943/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (956853301/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (40118268801/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (106420539997/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (18632159267/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (440267532403/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (463943/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 8 1 3 4 5

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 8 1 3 5 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 4 7 0 1 3 5

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,3,5,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (1,3,5,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def terms13 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation18 : Relation := .fan (0,1,3) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (0,3,9) 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .fan (0,5,9) 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .fan (1,2,4) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (1,3,4) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (2,4,8) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,5,9) 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (2,8,9) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (3,5,7) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (4,5,7) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 1 3 2 5 7 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 1 7 2 3 4 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 5 8 1 3 4 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 7 8 0 2 4 5

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 7 9 2 3 4 5

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (0,7,8,9)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (1,3,5,7)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (2,3,5,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (2,3,7,8)

def clause42 : Clause := [(relation42.index facts false).getD []]

def terms43 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation44 : Relation := .fan (0,8,9) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (1,3,5) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (2,5,7,9)

def clause47 : Clause := [(relation47.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   clause13_holds S hbox hs,
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   clause43_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 32, 26],⟨areaIndex (3,5,7),false,(385427/500000)⟩⟩, .regular ⟨.polynomial 1,[2, 26, 18],⟨areaIndex (2,3,8),false,(385427/500000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 30, 28],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 28, 18],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[43, 40, 42, 41, 10],⟨areaIndex (1,5,7),true,(24283/200000)⟩⟩, .regular ⟨.polynomial 5,[34, 29, 33, 30, 1],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[45, 19, 1, 23, 5],⟨areaIndex (1,5,8),true,(12297/125000)⟩⟩, .regular ⟨.polynomial 7,[36, 20, 1, 22, 4],⟨areaIndex (2,5,8),true,(106857/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[48, 54, 30, 62, 47, 55, 12],⟨areaIndex (0,3,8),true,(22491/200000)⟩⟩, .regular ⟨.polynomial 9,[48, 33, 27, 51, 47, 1, 7],⟨areaIndex (1,5,7),true,(130279/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[67, 26, 61, 46, 66, 31, 15],⟨areaIndex (0,4,7),true,(113553/1000000)⟩⟩, .regular ⟨.polynomial 11,[2, 57, 28],⟨areaIndex (0,3,5),true,(59691/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(59691/200000)⟩, ⟨areaIndex (0,4,7),true,(113553/1000000)⟩, ⟨areaIndex (1,5,7),true,(130279/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(22491/200000)⟩, ⟨areaIndex (2,5,8),true,(106857/1000000)⟩, ⟨areaIndex (1,5,8),true,(12297/125000)⟩,
   ⟨areaIndex (2,5,7),true,(105223/1000000)⟩, ⟨areaIndex (1,5,7),true,(24283/200000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(695577/1000000)⟩, ⟨areaIndex (2,3,8),false,(385427/500000)⟩, ⟨areaIndex (3,5,7),false,(385427/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[17, 5, 29],⟨areaIndex (1,3,8),false,(159759/200000)⟩⟩, .regular ⟨.polynomial 13,[42],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 14,[62],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 15,[37],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 15,[49],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 16,[46],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[28, 50, 68, 70, 65, 45, 38],⟨areaIndex (4,7,8),true,(28161/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[28, 47, 8, 71, 68, 49, 38],⟨areaIndex (3,7,9),true,(112621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[28, 35, 66, 67, 75, 56, 10],⟨areaIndex (1,7,8),true,(24367/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[29, 36, 67, 68, 71, 42, 39],⟨areaIndex (3,7,8),true,(115293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[29, 36, 67, 11, 80, 65, 63],⟨areaIndex (1,2,7),true,(112653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[10, 1, 2, 61, 64, 53, 46],⟨areaIndex (2,7,9),true,(22931/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(22931/200000)⟩, ⟨areaIndex (1,2,7),true,(112653/1000000)⟩, ⟨areaIndex (3,7,8),true,(115293/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(24367/250000)⟩, ⟨areaIndex (3,7,9),true,(112621/1000000)⟩, ⟨areaIndex (4,7,8),true,(28161/250000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (1,3,8),false,(159759/200000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[26, 35, 59, 3, 64, 44, 43],⟨areaIndex (3,4,7),true,(57279/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[9, 42, 17, 56, 83, 82, 81],⟨areaIndex (0,1,8),true,(114913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[10, 43, 18, 57, 70, 31],⟨areaIndex (1,3,8),false,(762451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[11, 44, 19, 58, 11],⟨areaIndex (2,3,8),false,(707143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[12, 45, 20, 59, 62, 28],⟨areaIndex (2,4,8),false,(673371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[1, 7, 53, 61, 87, 86, 3],⟨areaIndex (0,1,7),true,(120343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[2, 8, 54, 62, 15, 18, 76],⟨areaIndex (0,5,7),true,(30069/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[3, 9, 55, 63, 64, 23],⟨areaIndex (2,5,7),true,(26331/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[32, 48, 0, 60, 16, 54],⟨areaIndex (3,5,7),false,(345923/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[33, 49, 1, 61, 33],⟨areaIndex (4,5,7),false,(683253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[34, 49, 26, 61, 16, 17],⟨areaIndex (3,4,8),false,(26891/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[6, 16, 59, 63, 64, 27],⟨areaIndex (2,5,7),true,(110607/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(110607/1000000)⟩, ⟨areaIndex (3,4,8),false,(26891/100000)⟩, ⟨areaIndex (4,5,7),false,(683253/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(345923/500000)⟩, ⟨areaIndex (2,5,7),true,(26331/250000)⟩, ⟨areaIndex (0,5,7),true,(30069/200000)⟩,
   ⟨areaIndex (0,1,7),true,(120343/1000000)⟩, ⟨areaIndex (2,4,8),false,(673371/1000000)⟩, ⟨areaIndex (2,3,8),false,(707143/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(762451/1000000)⟩, ⟨areaIndex (0,1,8),true,(114913/1000000)⟩, ⟨areaIndex (3,4,7),true,(57279/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[7, 17, 60, 64, 18, 1],⟨areaIndex (3,4,7),false,(32327/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 50, 15, 54, 94, 93, 7],⟨areaIndex (0,1,8),true,(60839/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[4, 51, 19, 53, 67, 2],⟨areaIndex (2,5,8),true,(109517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[5, 52, 20, 54, 22, 2],⟨areaIndex (3,4,8),false,(2579/10000)⟩⟩,
   .regular ⟨.polynomial 17,[19, 53],⟨areaIndex (1,3,5),true,(348659/500000)⟩⟩, .regular ⟨.polynomial 18,[11, 91, 79],⟨areaIndex (0,1,3),true,(306343/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[92, 87, 22],⟨areaIndex (0,3,9),true,(298621/1000000)⟩⟩, .regular ⟨.polynomial 20,[12, 88, 55],⟨areaIndex (0,5,9),true,(67269/200000)⟩⟩,
   .regular ⟨.polynomial 21,[21, 80, 72],⟨areaIndex (1,2,4),true,(298653/1000000)⟩⟩, .regular ⟨.polynomial 22,[83, 81, 20],⟨areaIndex (1,3,4),true,(150279/500000)⟩⟩,
   .regular ⟨.polynomial 2,[46, 74, 10],⟨areaIndex (4,5,7),false,(67797/100000)⟩⟩, .regular ⟨.polynomial 23,[75, 71, 28],⟨areaIndex (2,4,8),true,(74661/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(74661/250000)⟩, ⟨areaIndex (4,5,7),false,(67797/100000)⟩, ⟨areaIndex (1,3,4),true,(150279/500000)⟩,
   ⟨areaIndex (1,2,4),true,(298653/1000000)⟩, ⟨areaIndex (0,5,9),true,(67269/200000)⟩, ⟨areaIndex (0,3,9),true,(298621/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(306343/1000000)⟩, ⟨areaIndex (1,3,5),true,(348659/500000)⟩, ⟨areaIndex (3,4,8),false,(2579/10000)⟩,
   ⟨areaIndex (2,5,8),true,(109517/1000000)⟩, ⟨areaIndex (0,1,8),true,(60839/500000)⟩, ⟨areaIndex (3,4,7),false,(32327/125000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 24,[12, 24, 60],⟨areaIndex (2,5,9),true,(159131/500000)⟩⟩, .regular ⟨.polynomial 25,[73, 25, 60],⟨areaIndex (2,8,9),true,(60131/200000)⟩⟩,
   .regular ⟨.polynomial 26,[67, 28, 63],⟨areaIndex (3,5,7),true,(301293/1000000)⟩⟩, .regular ⟨.polynomial 27,[66, 32, 64],⟨areaIndex (4,5,7),true,(74661/250000)⟩⟩,
   .regular ⟨.polynomial 28,[110, 81, 37, 7, 61],⟨areaIndex (1,2,5),true,(167729/1000000)⟩⟩, .regular ⟨.polynomial 29,[8, 83, 94, 87, 39],⟨areaIndex (1,2,3),true,(63379/500000)⟩⟩,
   .regular ⟨.polynomial 30,[88, 5, 84, 83, 38],⟨areaIndex (2,4,9),true,(112713/1000000)⟩⟩, .regular ⟨.polynomial 5,[84, 79, 83, 16, 26],⟨areaIndex (2,5,7),true,(55487/500000)⟩⟩,
   .regular ⟨.polynomial 31,[2, 5, 94, 89, 61],⟨areaIndex (2,3,7),true,(103753/1000000)⟩⟩, .regular ⟨.polynomial 32,[86, 76, 2, 79, 39],⟨areaIndex (4,5,9),true,(245177/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[87, 71, 2, 73, 11],⟨areaIndex (2,5,8),true,(110421/1000000)⟩⟩, .regular ⟨.polynomial 33,[97, 7, 95, 8, 22],⟨areaIndex (1,5,7),true,(215741/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(215741/1000000)⟩, ⟨areaIndex (2,5,8),true,(110421/1000000)⟩, ⟨areaIndex (4,5,9),true,(245177/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(103753/1000000)⟩, ⟨areaIndex (2,5,7),true,(55487/500000)⟩, ⟨areaIndex (2,4,9),true,(112713/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(63379/500000)⟩, ⟨areaIndex (1,2,5),true,(167729/1000000)⟩, ⟨areaIndex (4,5,7),true,(74661/250000)⟩,
   ⟨areaIndex (3,5,7),true,(301293/1000000)⟩, ⟨areaIndex (2,8,9),true,(60131/200000)⟩, ⟨areaIndex (2,5,9),true,(159131/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 8,[14, 106, 82, 22, 19, 107, 64],⟨areaIndex (0,3,8),true,(14763/125000)⟩⟩, .regular ⟨.polynomial 34,[74, 7, 85, 20, 2, 99, 34],⟨areaIndex (2,5,7),true,(22797/200000)⟩⟩,
   .regular ⟨.polynomial 35,[81, 39, 7, 100, 92, 98, 44],⟨areaIndex (1,7,9),true,(48379/500000)⟩⟩, .regular ⟨.polynomial 10,[21, 11, 51, 99, 119, 38, 68],⟨areaIndex (0,4,7),true,(131187/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[18, 77, 100, 81, 102, 79, 27],⟨areaIndex (1,5,8),true,(174969/1000000)⟩⟩, .regular ⟨.polynomial 37,[118, 78, 113, 89, 50, 46, 65],⟨areaIndex (0,7,8),true,(14253/125000)⟩⟩,
   .regular ⟨.polynomial 38,[100, 78, 88, 42, 95, 46, 50],⟨areaIndex (4,7,9),true,(110071/1000000)⟩⟩, .regular ⟨.polynomial 11,[6, 113, 84],⟨areaIndex (0,3,5),true,(38013/125000)⟩⟩,
   .regular ⟨.polynomial 39,[2, 113, 79],⟨areaIndex (0,8,9),true,(37503/125000)⟩⟩, .regular ⟨.polynomial 40,[74, 107, 9],⟨areaIndex (3,5,7),false,(68143/100000)⟩⟩,
   .regular ⟨.polynomial 12,[75, 5, 87],⟨areaIndex (1,3,8),false,(361101/500000)⟩⟩, .regular ⟨.polynomial 41,[55, 12, 88],⟨areaIndex (2,3,8),false,(703579/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(703579/1000000)⟩, ⟨areaIndex (1,3,8),false,(361101/500000)⟩, ⟨areaIndex (3,5,7),false,(68143/100000)⟩,
   ⟨areaIndex (0,8,9),true,(37503/125000)⟩, ⟨areaIndex (0,3,5),true,(38013/125000)⟩, ⟨areaIndex (4,7,9),true,(110071/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(14253/125000)⟩, ⟨areaIndex (1,5,8),true,(174969/1000000)⟩, ⟨areaIndex (0,4,7),true,(131187/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(48379/500000)⟩, ⟨areaIndex (2,5,7),true,(22797/200000)⟩, ⟨areaIndex (0,3,8),true,(14763/125000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 42,[15, 96, 50],⟨areaIndex (2,3,8),true,(156023/500000)⟩⟩, .regular ⟨.polynomial 43,[15],⟨areaIndex (2,5,9),false,(754823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[84, 17, 124, 126, 121, 26, 94],⟨areaIndex (4,7,8),true,(114719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[84, 103, 11, 127, 32, 105, 94],⟨areaIndex (3,7,9),true,(114691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[84, 91, 122, 123, 46, 112, 16],⟨areaIndex (1,7,8),true,(27747/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[85, 92, 123, 124, 127, 52, 26],⟨areaIndex (3,7,8),true,(120549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[85, 11, 123, 14, 136, 33, 119],⟨areaIndex (1,2,7),true,(11473/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,4,5, true⟩,[84, 28, 19, 117, 83, 62],⟨areaIndex (4,5,7),false,(673369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[9, 2, 3, 118, 121, 110, 30],⟨areaIndex (2,7,9),true,(5987/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[84, 14, 18, 117, 43, 128, 12],⟨areaIndex (0,7,8),true,(59661/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[84, 93, 19, 5, 36, 102, 101],⟨areaIndex (3,4,7),true,(117057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[67, 100, 24, 10, 117, 83],⟨areaIndex (2,4,8),false,(669441/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(669441/1000000)⟩, ⟨areaIndex (3,4,7),true,(117057/1000000)⟩, ⟨areaIndex (0,7,8),true,(59661/500000)⟩,
   ⟨areaIndex (2,7,9),true,(5987/50000)⟩, ⟨areaIndex (4,5,7),false,(673369/1000000)⟩, ⟨areaIndex (1,2,7),true,(11473/100000)⟩,
   ⟨areaIndex (3,7,8),true,(120549/1000000)⟩, ⟨areaIndex (1,7,8),true,(27747/250000)⟩, ⟨areaIndex (3,7,9),true,(114691/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(114719/1000000)⟩, ⟨areaIndex (2,5,9),false,(754823/1000000)⟩, ⟨areaIndex (2,3,8),true,(156023/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[12, 6, 108, 27, 142, 42, 46],⟨areaIndex (0,1,7),true,(31357/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[13, 7, 109, 28, 32, 44, 20],⟨areaIndex (1,5,7),true,(119399/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[86, 101, 27, 38, 72, 12],⟨areaIndex (2,8,9),false,(309489/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[3, 12, 111, 115, 69, 47],⟨areaIndex (3,4,7),false,(32101/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[1, 99, 7, 112, 73, 134, 44],⟨areaIndex (0,5,7),true,(39377/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[19, 102, 11, 106, 47, 145, 4],⟨areaIndex (0,1,8),true,(63271/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[10, 103, 15, 105, 73, 2],⟨areaIndex (3,4,8),false,(16059/62500)⟩⟩, .regular ⟨.polynomial 17,[14, 104],⟨areaIndex (1,3,5),true,(355419/500000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 142, 130],⟨areaIndex (0,1,3),true,(77857/250000)⟩⟩, .regular ⟨.polynomial 19,[143, 138, 17],⟨areaIndex (0,3,9),true,(300691/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 139, 106],⟨areaIndex (0,5,9),true,(85877/250000)⟩⟩, .regular ⟨.polynomial 44,[13, 140, 106],⟨areaIndex (0,8,9),true,(152661/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(152661/500000)⟩, ⟨areaIndex (0,5,9),true,(85877/250000)⟩, ⟨areaIndex (0,3,9),true,(300691/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(77857/250000)⟩, ⟨areaIndex (1,3,5),true,(355419/500000)⟩, ⟨areaIndex (3,4,8),false,(16059/62500)⟩,
   ⟨areaIndex (0,1,8),true,(63271/500000)⟩, ⟨areaIndex (0,5,7),true,(39377/250000)⟩, ⟨areaIndex (3,4,7),false,(32101/125000)⟩,
   ⟨areaIndex (2,8,9),false,(309489/500000)⟩, ⟨areaIndex (1,5,7),true,(119399/500000)⟩, ⟨areaIndex (0,1,7),true,(31357/250000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 21,[17, 132, 124],⟨areaIndex (1,2,4),true,(30073/100000)⟩⟩, .regular ⟨.polynomial 22,[135, 133, 14],⟨areaIndex (1,3,4),true,(303057/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[103, 136, 12],⟨areaIndex (3,5,7),false,(658373/1000000)⟩⟩, .regular ⟨.polynomial 23,[127, 123, 24],⟨areaIndex (2,4,8),true,(300719/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[38, 19, 112],⟨areaIndex (2,5,9),true,(13069/40000)⟩⟩, .regular ⟨.polynomial 25,[125, 20, 112],⟨areaIndex (2,8,9),true,(15287/50000)⟩⟩,
   .regular ⟨.polynomial 26,[119, 24, 115],⟨areaIndex (3,5,7),true,(306549/1000000)⟩⟩, .regular ⟨.polynomial 27,[118, 28, 116],⟨areaIndex (4,5,7),true,(300719/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[162, 133, 89, 7, 113],⟨areaIndex (1,2,5),true,(84193/500000)⟩⟩, .regular ⟨.polynomial 29,[8, 135, 146, 139, 91],⟨areaIndex (1,2,3),true,(127389/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[140, 5, 136, 135, 90],⟨areaIndex (2,4,9),true,(56909/500000)⟩⟩, .regular ⟨.polynomial 31,[1, 4, 145, 140, 112],⟨areaIndex (2,3,7),true,(104621/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(104621/1000000)⟩, ⟨areaIndex (2,4,9),true,(56909/500000)⟩, ⟨areaIndex (1,2,3),true,(127389/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(84193/500000)⟩, ⟨areaIndex (4,5,7),true,(300719/1000000)⟩, ⟨areaIndex (3,5,7),true,(306549/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(15287/50000)⟩, ⟨areaIndex (2,5,9),true,(13069/40000)⟩, ⟨areaIndex (2,4,8),true,(300719/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(658373/1000000)⟩, ⟨areaIndex (1,3,4),true,(303057/1000000)⟩, ⟨areaIndex (1,2,4),true,(30073/100000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 32,[137, 127, 1, 130, 90],⟨areaIndex (4,5,9),true,(245513/1000000)⟩⟩, .regular ⟨.polynomial 46,[142, 122, 47, 126, 10],⟨areaIndex (2,5,8),true,(114133/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[12, 156, 132, 20, 18, 157, 114],⟨areaIndex (0,3,8),true,(120307/1000000)⟩⟩, .regular ⟨.polynomial 34,[124, 5, 135, 19, 1, 149, 40],⟨areaIndex (2,5,7),true,(61319/500000)⟩⟩,
   .regular ⟨.polynomial 35,[131, 33, 5, 150, 142, 148, 94],⟨areaIndex (1,7,9),true,(3909/40000)⟩⟩, .regular ⟨.polynomial 10,[20, 9, 45, 149, 169, 30, 118],⟨areaIndex (0,4,7),true,(67069/500000)⟩⟩,
   .regular ⟨.polynomial 36,[16, 127, 150, 131, 152, 129, 26],⟨areaIndex (1,5,8),true,(88553/500000)⟩⟩, .regular ⟨.polynomial 38,[149, 127, 137, 34, 144, 39, 99],⟨areaIndex (4,7,9),true,(112177/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[5, 162, 133],⟨areaIndex (0,3,5),true,(306307/1000000)⟩⟩, .regular ⟨.polynomial 12,[122, 2, 134],⟨areaIndex (1,3,8),false,(144013/200000)⟩⟩,
   .regular ⟨.polynomial 41,[102, 8, 135],⟨areaIndex (2,3,8),false,(699867/1000000)⟩⟩, .regular ⟨.polynomial 42,[11, 143, 41],⟨areaIndex (2,3,8),true,(31817/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(31817/100000)⟩, ⟨areaIndex (2,3,8),false,(699867/1000000)⟩, ⟨areaIndex (1,3,8),false,(144013/200000)⟩,
   ⟨areaIndex (0,3,5),true,(306307/1000000)⟩, ⟨areaIndex (4,7,9),true,(112177/1000000)⟩, ⟨areaIndex (1,5,8),true,(88553/500000)⟩,
   ⟨areaIndex (0,4,7),true,(67069/500000)⟩, ⟨areaIndex (1,7,9),true,(3909/40000)⟩, ⟨areaIndex (2,5,7),true,(61319/500000)⟩,
   ⟨areaIndex (0,3,8),true,(120307/1000000)⟩, ⟨areaIndex (2,5,8),true,(114133/1000000)⟩, ⟨areaIndex (4,5,9),true,(245513/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 43,[11],⟨areaIndex (2,5,9),false,(754487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[131, 13, 171, 173, 168, 21, 141],⟨areaIndex (4,7,8),true,(57469/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[131, 150, 8, 174, 28, 152, 141],⟨areaIndex (3,7,9),true,(114909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[131, 138, 169, 170, 38, 159, 37],⟨areaIndex (1,7,8),true,(57181/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[132, 139, 170, 171, 174, 41, 21],⟨areaIndex (3,7,8),true,(121479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[132, 9, 170, 11, 183, 28, 166],⟨areaIndex (1,2,7),true,(114949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[8, 1, 2, 164, 167, 156, 24],⟨areaIndex (2,7,9),true,(30119/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[130, 11, 14, 163, 37, 174, 31],⟨areaIndex (0,7,8),true,(30153/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[130, 139, 15, 4, 30, 148, 147],⟨areaIndex (3,4,7),true,(117347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[113, 146, 19, 9, 163, 129],⟨areaIndex (2,4,8),false,(665349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[11, 5, 154, 22, 188, 37, 40],⟨areaIndex (0,1,7),true,(127039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[12, 6, 155, 23, 26, 39, 16],⟨areaIndex (1,5,7),true,(241771/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(241771/1000000)⟩, ⟨areaIndex (0,1,7),true,(127039/1000000)⟩, ⟨areaIndex (2,4,8),false,(665349/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(117347/1000000)⟩, ⟨areaIndex (0,7,8),true,(30153/250000)⟩, ⟨areaIndex (2,7,9),true,(30119/250000)⟩,
   ⟨areaIndex (1,2,7),true,(114949/1000000)⟩, ⟨areaIndex (3,7,8),true,(121479/1000000)⟩, ⟨areaIndex (1,7,8),true,(57181/500000)⟩,
   ⟨areaIndex (3,7,9),true,(114909/1000000)⟩, ⟨areaIndex (4,7,8),true,(57469/500000)⟩, ⟨areaIndex (2,5,9),false,(754487/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[132, 28, 20, 160, 185, 117],⟨areaIndex (0,2,7),true,(23493/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[133, 148, 23, 33, 119, 12],⟨areaIndex (2,8,9),false,(616831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[4, 12, 158, 162, 116, 43],⟨areaIndex (3,4,7),false,(64093/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[1, 146, 8, 159, 120, 181, 40],⟨areaIndex (0,5,7),true,(39703/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[37, 149, 11, 153, 43, 192, 5],⟨areaIndex (0,1,8),true,(64331/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[38, 150, 12, 154, 120, 2],⟨areaIndex (3,4,8),false,(51153/200000)⟩⟩,
   .regular ⟨.polynomial 17,[14, 151],⟨areaIndex (1,3,5),true,(178553/250000)⟩⟩, .regular ⟨.polynomial 18,[8, 189, 177],⟨areaIndex (0,1,3),true,(313039/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[190, 185, 17],⟨areaIndex (0,3,9),true,(300909/1000000)⟩⟩, .regular ⟨.polynomial 20,[5, 186, 153],⟨areaIndex (0,5,9),true,(86203/250000)⟩⟩,
   .regular ⟨.polynomial 44,[14, 187, 153],⟨areaIndex (0,8,9),true,(76653/250000)⟩⟩, .regular ⟨.polynomial 21,[17, 179, 171],⟨areaIndex (1,2,4),true,(300949/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(300949/1000000)⟩, ⟨areaIndex (0,8,9),true,(76653/250000)⟩, ⟨areaIndex (0,5,9),true,(86203/250000)⟩,
   ⟨areaIndex (0,3,9),true,(300909/1000000)⟩, ⟨areaIndex (0,1,3),true,(313039/1000000)⟩, ⟨areaIndex (1,3,5),true,(178553/250000)⟩,
   ⟨areaIndex (3,4,8),false,(51153/200000)⟩, ⟨areaIndex (0,1,8),true,(64331/500000)⟩, ⟨areaIndex (0,5,7),true,(39703/250000)⟩,
   ⟨areaIndex (3,4,7),false,(64093/250000)⟩, ⟨areaIndex (2,8,9),false,(616831/1000000)⟩, ⟨areaIndex (0,2,7),true,(23493/250000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 22,[182, 180, 15],⟨areaIndex (1,3,4),true,(303347/1000000)⟩⟩, .regular ⟨.polynomial 45,[150, 183, 13],⟨areaIndex (3,5,7),false,(3277/5000)⟩⟩,
   .regular ⟨.polynomial 23,[174, 170, 24],⟨areaIndex (2,4,8),true,(150469/500000)⟩⟩, .regular ⟨.polynomial 24,[35, 20, 159],⟨areaIndex (2,5,9),true,(168057/500000)⟩⟩,
   .regular ⟨.polynomial 25,[172, 21, 159],⟨areaIndex (2,8,9),true,(76619/250000)⟩⟩, .regular ⟨.polynomial 26,[166, 24, 162],⟨areaIndex (3,5,7),true,(307479/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[165, 28, 163],⟨areaIndex (4,5,7),true,(150469/500000)⟩⟩, .regular ⟨.polynomial 28,[209, 180, 136, 7, 160],⟨areaIndex (1,2,5),true,(33691/200000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 182, 193, 186, 138],⟨areaIndex (1,2,3),true,(3983/31250)⟩⟩, .regular ⟨.polynomial 30,[187, 5, 183, 182, 137],⟨areaIndex (2,4,9),true,(28761/250000)⟩⟩,
   .regular ⟨.polynomial 31,[1, 4, 192, 187, 159],⟨areaIndex (2,3,7),true,(104761/1000000)⟩⟩, .regular ⟨.polynomial 32,[184, 174, 1, 177, 137],⟨areaIndex (4,5,9),true,(49177/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(49177/200000)⟩, ⟨areaIndex (2,3,7),true,(104761/1000000)⟩, ⟨areaIndex (2,4,9),true,(28761/250000)⟩,
   ⟨areaIndex (1,2,3),true,(3983/31250)⟩, ⟨areaIndex (1,2,5),true,(33691/200000)⟩, ⟨areaIndex (4,5,7),true,(150469/500000)⟩,
   ⟨areaIndex (3,5,7),true,(307479/1000000)⟩, ⟨areaIndex (2,8,9),true,(76619/250000)⟩, ⟨areaIndex (2,5,9),true,(168057/500000)⟩,
   ⟨areaIndex (2,4,8),true,(150469/500000)⟩, ⟨areaIndex (3,5,7),false,(3277/5000)⟩, ⟨areaIndex (1,3,4),true,(303347/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 46,[189, 169, 44, 173, 10],⟨areaIndex (2,5,8),true,(115879/1000000)⟩⟩, .regular ⟨.polynomial 8,[12, 203, 179, 20, 18, 204, 161],⟨areaIndex (0,3,8),true,(60459/500000)⟩⟩,
   .regular ⟨.polynomial 34,[171, 5, 182, 19, 1, 196, 40],⟨areaIndex (2,5,7),true,(123671/1000000)⟩⟩, .regular ⟨.polynomial 35,[178, 33, 5, 197, 189, 195, 141],⟨areaIndex (1,7,9),true,(24541/250000)⟩⟩,
   .regular ⟨.polynomial 10,[20, 9, 43, 196, 216, 31, 165],⟨areaIndex (0,4,7),true,(134931/1000000)⟩⟩, .regular ⟨.polynomial 36,[16, 174, 197, 178, 199, 176, 26],⟨areaIndex (1,5,8),true,(22189/125000)⟩⟩,
   .regular ⟨.polynomial 38,[196, 174, 184, 35, 191, 39, 146],⟨areaIndex (4,7,9),true,(112419/1000000)⟩⟩, .regular ⟨.polynomial 11,[5, 209, 180],⟨areaIndex (0,3,5),true,(153459/500000)⟩⟩,
   .regular ⟨.polynomial 12,[169, 2, 181],⟨areaIndex (1,3,8),false,(719659/1000000)⟩⟩, .regular ⟨.polynomial 41,[149, 8, 182],⟨areaIndex (2,3,8),false,(698121/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 190, 41],⟨areaIndex (2,3,8),true,(7981/25000)⟩⟩, .regular ⟨.polynomial 43,[11],⟨areaIndex (2,5,9),false,(150823/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(150823/200000)⟩, ⟨areaIndex (2,3,8),true,(7981/25000)⟩, ⟨areaIndex (2,3,8),false,(698121/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(719659/1000000)⟩, ⟨areaIndex (0,3,5),true,(153459/500000)⟩, ⟨areaIndex (4,7,9),true,(112419/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(22189/125000)⟩, ⟨areaIndex (0,4,7),true,(134931/1000000)⟩, ⟨areaIndex (1,7,9),true,(24541/250000)⟩,
   ⟨areaIndex (2,5,7),true,(123671/1000000)⟩, ⟨areaIndex (0,3,8),true,(60459/500000)⟩, ⟨areaIndex (2,5,8),true,(115879/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[178, 13, 218, 35, 215, 21, 188],⟨areaIndex (4,7,8),true,(114961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[178, 197, 8, 36, 28, 199, 188],⟨areaIndex (3,7,9),true,(28733/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[178, 185, 216, 217, 39, 206, 38],⟨areaIndex (1,7,8),true,(114911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[179, 186, 217, 218, 221, 42, 21],⟨areaIndex (3,7,8),true,(973/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[179, 9, 217, 11, 230, 28, 213],⟨areaIndex (1,2,7),true,(114973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[8, 1, 2, 211, 214, 203, 24],⟨areaIndex (2,7,9),true,(120587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[177, 11, 14, 210, 37, 221, 31],⟨areaIndex (0,7,8),true,(121043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[177, 186, 15, 4, 30, 195, 194],⟨areaIndex (3,4,7),true,(5869/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[160, 193, 19, 9, 210, 176],⟨areaIndex (2,4,8),false,(10366/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[11, 5, 201, 22, 235, 37, 40],⟨areaIndex (0,1,7),true,(127663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[12, 6, 202, 23, 26, 39, 16],⟨areaIndex (1,5,7),true,(60629/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[179, 28, 20, 207, 232, 164],⟨areaIndex (0,2,7),true,(23629/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(23629/250000)⟩, ⟨areaIndex (1,5,7),true,(60629/250000)⟩, ⟨areaIndex (0,1,7),true,(127663/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(10366/15625)⟩, ⟨areaIndex (3,4,7),true,(5869/50000)⟩, ⟨areaIndex (0,7,8),true,(121043/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(120587/1000000)⟩, ⟨areaIndex (1,2,7),true,(114973/1000000)⟩, ⟨areaIndex (3,7,8),true,(973/8000)⟩,
   ⟨areaIndex (1,7,8),true,(114911/1000000)⟩, ⟨areaIndex (3,7,9),true,(28733/250000)⟩, ⟨areaIndex (4,7,8),true,(114961/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[180, 195, 23, 33, 166, 12],⟨areaIndex (2,8,9),false,(615659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[4, 12, 205, 209, 163, 43],⟨areaIndex (3,4,7),false,(256063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[1, 193, 8, 206, 167, 228, 40],⟨areaIndex (0,5,7),true,(79567/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[37, 196, 11, 200, 43, 239, 5],⟨areaIndex (0,1,8),true,(129141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[38, 197, 12, 201, 167, 2],⟨areaIndex (3,4,8),false,(127747/500000)⟩⟩, .regular ⟨.polynomial 17,[14, 198],⟨areaIndex (1,3,5),true,(714761/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[8, 236, 224],⟨areaIndex (0,1,3),true,(313663/1000000)⟩⟩, .regular ⟨.polynomial 19,[237, 232, 17],⟨areaIndex (0,3,9),true,(75233/250000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 233, 200],⟨areaIndex (0,5,9),true,(172567/500000)⟩⟩, .regular ⟨.polynomial 44,[14, 234, 200],⟨areaIndex (0,8,9),true,(307043/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[17, 226, 218],⟨areaIndex (1,2,4),true,(300973/1000000)⟩⟩, .regular ⟨.polynomial 22,[229, 227, 15],⟨areaIndex (1,3,4),true,(15169/50000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(15169/50000)⟩, ⟨areaIndex (1,2,4),true,(300973/1000000)⟩, ⟨areaIndex (0,8,9),true,(307043/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(172567/500000)⟩, ⟨areaIndex (0,3,9),true,(75233/250000)⟩, ⟨areaIndex (0,1,3),true,(313663/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(714761/1000000)⟩, ⟨areaIndex (3,4,8),false,(127747/500000)⟩, ⟨areaIndex (0,1,8),true,(129141/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(79567/500000)⟩, ⟨areaIndex (3,4,7),false,(256063/1000000)⟩, ⟨areaIndex (2,8,9),false,(615659/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 45,[197, 230, 13],⟨areaIndex (3,5,7),false,(130931/200000)⟩⟩, .regular ⟨.polynomial 23,[221, 217, 24],⟨areaIndex (2,4,8),true,(300961/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[35, 20, 206],⟨areaIndex (2,5,9),true,(168629/500000)⟩⟩, .regular ⟨.polynomial 25,[219, 21, 206],⟨areaIndex (2,8,9),true,(306587/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[213, 24, 209],⟨areaIndex (3,5,7),true,(2461/8000)⟩⟩, .regular ⟨.polynomial 27,[212, 28, 210],⟨areaIndex (4,5,7),true,(300961/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[256, 227, 183, 7, 207],⟨areaIndex (1,2,5),true,(168463/1000000)⟩⟩, .regular ⟨.polynomial 29,[8, 229, 240, 233, 185],⟨areaIndex (1,2,3),true,(127463/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[234, 5, 230, 229, 184],⟨areaIndex (2,4,9),true,(57597/500000)⟩⟩, .regular ⟨.polynomial 31,[1, 4, 239, 234, 206],⟨areaIndex (2,3,7),true,(52391/500000)⟩⟩,
   .regular ⟨.polynomial 32,[231, 221, 1, 224, 184],⟨areaIndex (4,5,9),true,(245931/1000000)⟩⟩, .regular ⟨.polynomial 46,[236, 216, 44, 220, 10],⟨areaIndex (2,5,8),true,(116157/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(116157/1000000)⟩, ⟨areaIndex (4,5,9),true,(245931/1000000)⟩, ⟨areaIndex (2,3,7),true,(52391/500000)⟩,
   ⟨areaIndex (2,4,9),true,(57597/500000)⟩, ⟨areaIndex (1,2,3),true,(127463/1000000)⟩, ⟨areaIndex (1,2,5),true,(168463/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(300961/1000000)⟩, ⟨areaIndex (3,5,7),true,(2461/8000)⟩, ⟨areaIndex (2,8,9),true,(306587/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(168629/500000)⟩, ⟨areaIndex (2,4,8),true,(300961/1000000)⟩, ⟨areaIndex (3,5,7),false,(130931/200000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 34,[217, 4, 228, 18, 0, 242, 39],⟨areaIndex (2,5,7),true,(123849/1000000)⟩⟩, .regular ⟨.polynomial 35,[224, 32, 4, 243, 235, 241, 187],⟨areaIndex (1,7,9),true,(98217/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[19, 8, 42, 242, 262, 30, 211],⟨areaIndex (0,4,7),true,(33797/250000)⟩⟩, .regular ⟨.polynomial 36,[15, 220, 243, 224, 245, 222, 25],⟨areaIndex (1,5,8),true,(88869/500000)⟩⟩,
   .regular ⟨.polynomial 38,[242, 220, 230, 34, 237, 38, 192],⟨areaIndex (4,7,9),true,(1757/15625)⟩⟩, .regular ⟨.polynomial 12,[214, 1, 226],⟨areaIndex (1,3,8),false,(719433/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[194, 6, 227],⟨areaIndex (2,3,8),false,(697843/1000000)⟩⟩, .regular ⟨.polynomial 42,[9, 235, 39],⟨areaIndex (2,3,8),true,(319407/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[9],⟨areaIndex (2,5,9),false,(754069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[223, 11, 263, 33, 260, 19, 233],⟨areaIndex (4,7,8),true,(28741/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[223, 242, 7, 34, 26, 244, 233],⟨areaIndex (3,7,9),true,(22987/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[223, 230, 261, 262, 37, 251, 36],⟨areaIndex (1,7,8),true,(4603/40000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(4603/40000)⟩, ⟨areaIndex (3,7,9),true,(22987/200000)⟩, ⟨areaIndex (4,7,8),true,(28741/250000)⟩,
   ⟨areaIndex (2,5,9),false,(754069/1000000)⟩, ⟨areaIndex (2,3,8),true,(319407/1000000)⟩, ⟨areaIndex (2,3,8),false,(697843/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(719433/1000000)⟩, ⟨areaIndex (4,7,9),true,(1757/15625)⟩, ⟨areaIndex (1,5,8),true,(88869/500000)⟩,
   ⟨areaIndex (0,4,7),true,(33797/250000)⟩, ⟨areaIndex (1,7,9),true,(98217/1000000)⟩, ⟨areaIndex (2,5,7),true,(123849/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[224, 231, 262, 263, 266, 40, 19],⟨areaIndex (3,7,8),true,(121647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[224, 8, 262, 10, 275, 26, 258],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[8, 1, 2, 256, 259, 248, 22],⟨areaIndex (2,7,9),true,(12061/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[222, 10, 13, 255, 35, 266, 29],⟨areaIndex (0,7,8),true,(60577/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[222, 231, 14, 4, 28, 240, 239],⟨areaIndex (3,4,7),true,(14673/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[205, 238, 17, 9, 255, 221],⟨areaIndex (2,4,8),false,(663117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[11, 5, 246, 20, 280, 35, 38],⟨areaIndex (0,1,7),true,(127833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[12, 6, 247, 21, 24, 37, 15],⟨areaIndex (1,5,7),true,(242659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[224, 239, 20, 30, 210, 11],⟨areaIndex (2,8,9),false,(615483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[3, 11, 249, 253, 207, 40],⟨areaIndex (3,4,7),false,(128001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[1, 237, 7, 250, 211, 272, 37],⟨areaIndex (0,5,7),true,(79601/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[34, 240, 10, 244, 40, 283, 4],⟨areaIndex (0,1,8),true,(25859/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(25859/200000)⟩, ⟨areaIndex (0,5,7),true,(79601/500000)⟩, ⟨areaIndex (3,4,7),false,(128001/500000)⟩,
   ⟨areaIndex (2,8,9),false,(615483/1000000)⟩, ⟨areaIndex (1,5,7),true,(242659/1000000)⟩, ⟨areaIndex (0,1,7),true,(127833/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(663117/1000000)⟩, ⟨areaIndex (3,4,7),true,(14673/125000)⟩, ⟨areaIndex (0,7,8),true,(60577/500000)⟩,
   ⟨areaIndex (2,7,9),true,(12061/100000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (3,7,8),true,(121647/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[35, 241, 11, 245, 211, 2],⟨areaIndex (3,4,8),false,(63857/250000)⟩⟩, .regular ⟨.polynomial 17,[13, 242],⟨areaIndex (1,3,5),true,(28597/40000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 280, 268],⟨areaIndex (0,1,3),true,(313833/1000000)⟩⟩, .regular ⟨.polynomial 20,[4, 276, 243],⟨areaIndex (0,5,9),true,(172601/500000)⟩⟩,
   .regular ⟨.polynomial 44,[12, 277, 243],⟨areaIndex (0,8,9),true,(153577/500000)⟩⟩, .regular ⟨.polynomial 21,[15, 269, 261],⟨areaIndex (1,2,4),true,(12039/40000)⟩⟩,
   .regular ⟨.polynomial 22,[272, 270, 13],⟨areaIndex (1,3,4),true,(37923/125000)⟩⟩, .regular ⟨.polynomial 45,[240, 273, 11],⟨areaIndex (3,5,7),false,(40907/62500)⟩⟩,
   .regular ⟨.polynomial 23,[264, 260, 22],⟨areaIndex (2,4,8),true,(75241/250000)⟩⟩, .regular ⟨.polynomial 24,[32, 18, 249],⟨areaIndex (2,5,9),true,(337459/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[262, 19, 249],⟨areaIndex (2,8,9),true,(30661/100000)⟩⟩, .regular ⟨.polynomial 26,[256, 22, 252],⟨areaIndex (3,5,7),true,(307647/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(307647/1000000)⟩, ⟨areaIndex (2,8,9),true,(30661/100000)⟩, ⟨areaIndex (2,5,9),true,(337459/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(75241/250000)⟩, ⟨areaIndex (3,5,7),false,(40907/62500)⟩, ⟨areaIndex (1,3,4),true,(37923/125000)⟩,
   ⟨areaIndex (1,2,4),true,(12039/40000)⟩, ⟨areaIndex (0,8,9),true,(153577/500000)⟩, ⟨areaIndex (0,5,9),true,(172601/500000)⟩,
   ⟨areaIndex (0,1,3),true,(313833/1000000)⟩, ⟨areaIndex (1,3,5),true,(28597/40000)⟩, ⟨areaIndex (3,4,8),false,(63857/250000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 28,[298, 269, 225, 6, 249],⟨areaIndex (1,2,5),true,(10529/62500)⟩⟩, .regular ⟨.polynomial 29,[7, 271, 282, 275, 227],⟨areaIndex (1,2,3),true,(15933/125000)⟩⟩,
   .regular ⟨.polynomial 30,[276, 4, 272, 271, 226],⟨areaIndex (2,4,9),true,(5761/50000)⟩⟩, .regular ⟨.polynomial 31,[1, 3, 281, 276, 248],⟨areaIndex (2,3,7),true,(20957/200000)⟩⟩,
   .regular ⟨.polynomial 32,[273, 263, 1, 266, 226],⟨areaIndex (4,5,9),true,(245939/1000000)⟩⟩, .regular ⟨.polynomial 46,[278, 258, 40, 262, 9],⟨areaIndex (2,5,8),true,(7263/62500)⟩⟩,
   .regular ⟨.polynomial 34,[259, 4, 270, 16, 0, 284, 36],⟨areaIndex (2,5,7),true,(30979/250000)⟩⟩, .regular ⟨.polynomial 35,[266, 29, 4, 285, 277, 283, 229],⟨areaIndex (1,7,9),true,(3929/40000)⟩⟩,
   .regular ⟨.polynomial 36,[13, 261, 284, 265, 286, 263, 22],⟨areaIndex (1,5,8),true,(88891/500000)⟩⟩, .regular ⟨.polynomial 38,[283, 261, 271, 30, 278, 34, 233],⟨areaIndex (4,7,9),true,(112453/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[255, 1, 267],⟨areaIndex (1,3,8),false,(719389/1000000)⟩⟩, .regular ⟨.polynomial 41,[235, 5, 268],⟨areaIndex (2,3,8),false,(10903/15625)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(10903/15625)⟩, ⟨areaIndex (1,3,8),false,(719389/1000000)⟩, ⟨areaIndex (4,7,9),true,(112453/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(88891/500000)⟩, ⟨areaIndex (1,7,9),true,(3929/40000)⟩, ⟨areaIndex (2,5,7),true,(30979/250000)⟩,
   ⟨areaIndex (2,5,8),true,(7263/62500)⟩, ⟨areaIndex (4,5,9),true,(245939/1000000)⟩, ⟨areaIndex (2,3,7),true,(20957/200000)⟩,
   ⟨areaIndex (2,4,9),true,(5761/50000)⟩, ⟨areaIndex (1,2,3),true,(15933/125000)⟩, ⟨areaIndex (1,2,5),true,(10529/62500)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 42,[8, 276, 35],⟨areaIndex (2,3,8),true,(39929/125000)⟩⟩, .regular ⟨.polynomial 43,[8],⟨areaIndex (2,5,9),false,(754061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[262, 269, 300, 301, 31, 290, 30],⟨areaIndex (1,7,8),true,(115113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[263, 270, 301, 302, 305, 34, 15],⟨areaIndex (3,7,8),true,(2433/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[5, 0, 1, 294, 297, 286, 17],⟨areaIndex (2,7,9),true,(60307/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[260, 7, 9, 293, 29, 304, 24],⟨areaIndex (0,7,8),true,(121187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[260, 269, 10, 3, 23, 278, 277],⟨areaIndex (3,4,7),true,(23477/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[243, 276, 13, 6, 293, 259],⟨areaIndex (2,4,8),false,(663061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[8, 4, 284, 16, 318, 29, 32],⟨areaIndex (0,1,7),true,(63941/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[9, 5, 285, 17, 20, 31, 12],⟨areaIndex (1,5,7),true,(121347/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[262, 277, 16, 25, 248, 8],⟨areaIndex (2,8,9),false,(615451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[3, 49, 287, 291, 245, 34],⟨areaIndex (3,4,7),false,(63997/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(63997/250000)⟩, ⟨areaIndex (2,8,9),false,(615451/1000000)⟩, ⟨areaIndex (1,5,7),true,(121347/500000)⟩,
   ⟨areaIndex (0,1,7),true,(63941/500000)⟩, ⟨areaIndex (2,4,8),false,(663061/1000000)⟩, ⟨areaIndex (3,4,7),true,(23477/200000)⟩,
   ⟨areaIndex (0,7,8),true,(121187/1000000)⟩, ⟨areaIndex (2,7,9),true,(60307/500000)⟩, ⟨areaIndex (3,7,8),true,(2433/20000)⟩,
   ⟨areaIndex (1,7,8),true,(115113/1000000)⟩, ⟨areaIndex (2,5,9),false,(754061/1000000)⟩, ⟨areaIndex (2,3,8),true,(39929/125000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[1, 275, 7, 288, 249, 310, 32],⟨areaIndex (0,5,7),true,(9951/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[29, 278, 9, 282, 34, 321, 4],⟨areaIndex (0,1,8),true,(64667/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[30, 279, 10, 283, 249, 2],⟨areaIndex (3,4,8),false,(51083/200000)⟩⟩, .regular ⟨.polynomial 17,[12, 280],⟨areaIndex (1,3,5),true,(714963/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 318, 306],⟨areaIndex (0,1,3),true,(156941/500000)⟩⟩, .regular ⟨.polynomial 20,[4, 314, 281],⟨areaIndex (0,5,9),true,(5394/15625)⟩⟩,
   .regular ⟨.polynomial 44,[12, 315, 281],⟨areaIndex (0,8,9),true,(307187/1000000)⟩⟩, .regular ⟨.polynomial 22,[309, 307, 12],⟨areaIndex (1,3,4),true,(60677/200000)⟩⟩,
   .regular ⟨.polynomial 45,[277, 310, 10],⟨areaIndex (3,5,7),false,(654477/1000000)⟩⟩, .regular ⟨.polynomial 24,[26, 16, 285],⟨areaIndex (2,5,9),true,(33753/100000)⟩⟩,
   .regular ⟨.polynomial 25,[298, 17, 285],⟨areaIndex (2,8,9),true,(153307/500000)⟩⟩, .regular ⟨.polynomial 26,[292, 19, 288],⟨areaIndex (3,5,7),true,(6153/20000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(6153/20000)⟩, ⟨areaIndex (2,8,9),true,(153307/500000)⟩, ⟨areaIndex (2,5,9),true,(33753/100000)⟩,
   ⟨areaIndex (3,5,7),false,(654477/1000000)⟩, ⟨areaIndex (1,3,4),true,(60677/200000)⟩, ⟨areaIndex (0,8,9),true,(307187/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(5394/15625)⟩, ⟨areaIndex (0,1,3),true,(156941/500000)⟩, ⟨areaIndex (1,3,5),true,(714963/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(51083/200000)⟩, ⟨areaIndex (0,1,8),true,(64667/500000)⟩, ⟨areaIndex (0,5,7),true,(9951/62500)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 30,[310, 2, 306, 305, 260],⟨areaIndex (2,4,9),true,(115229/1000000)⟩⟩, .regular ⟨.polynomial 31,[35, 1, 315, 310, 282],⟨areaIndex (2,3,7),true,(52393/500000)⟩⟩,
   .regular ⟨.polynomial 32,[307, 297, 1, 300, 260],⟨areaIndex (4,5,9),true,(122971/500000)⟩⟩, .regular ⟨.polynomial 46,[312, 292, 32, 296, 6],⟨areaIndex (2,5,8),true,(1816/15625)⟩⟩,
   .regular ⟨.polynomial 34,[293, 38, 304, 12, 0, 318, 29],⟨areaIndex (2,5,7),true,(12393/100000)⟩⟩, .regular ⟨.polynomial 35,[300, 63, 4, 319, 311, 317, 263],⟨areaIndex (1,7,9),true,(24557/250000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 295, 318, 299, 320, 297, 18],⟨areaIndex (1,5,8),true,(2778/15625)⟩⟩, .regular ⟨.polynomial 12,[288, 0, 300],⟨areaIndex (1,3,8),false,(719379/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[268, 4, 301],⟨areaIndex (2,3,8),false,(43611/62500)⟩⟩, .regular ⟨.polynomial 42,[7, 309, 29],⟨areaIndex (2,3,8),true,(79859/250000)⟩⟩,
   .regular ⟨.polynomial 43,[7],⟨areaIndex (2,5,9),false,(377029/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[295, 302, 333, 334, 26, 323, 25],⟨areaIndex (1,7,8),true,(115123/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(115123/1000000)⟩, ⟨areaIndex (2,5,9),false,(377029/500000)⟩, ⟨areaIndex (2,3,8),true,(79859/250000)⟩,
   ⟨areaIndex (2,3,8),false,(43611/62500)⟩, ⟨areaIndex (1,3,8),false,(719379/1000000)⟩, ⟨areaIndex (1,5,8),true,(2778/15625)⟩,
   ⟨areaIndex (1,7,9),true,(24557/250000)⟩, ⟨areaIndex (2,5,7),true,(12393/100000)⟩, ⟨areaIndex (2,5,8),true,(1816/15625)⟩,
   ⟨areaIndex (4,5,9),true,(122971/500000)⟩, ⟨areaIndex (2,3,7),true,(52393/500000)⟩, ⟨areaIndex (2,4,9),true,(115229/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 32, 0, 326, 329, 318, 13],⟨areaIndex (2,7,9),true,(24123/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[292, 39, 7, 325, 23, 336, 18],⟨areaIndex (0,7,8),true,(30299/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[274, 307, 10, 4, 324, 290],⟨areaIndex (2,4,8),false,(663043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[6, 35, 315, 13, 349, 22, 25],⟨areaIndex (0,1,7),true,(25579/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[7, 36, 316, 14, 51, 24, 9],⟨areaIndex (1,5,7),true,(121351/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[293, 308, 13, 56, 279, 6],⟨areaIndex (2,8,9),false,(7693/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[3, 80, 318, 322, 276, 27],⟨areaIndex (3,4,7),false,(51197/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[1, 306, 6, 319, 280, 341, 25],⟨areaIndex (0,5,7),true,(159219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[23, 309, 40, 313, 27, 352, 4],⟨areaIndex (0,1,8),true,(25869/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[24, 310, 41, 314, 280, 2],⟨areaIndex (3,4,8),false,(255411/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[10, 311],⟨areaIndex (1,3,5),true,(714973/1000000)⟩⟩, .regular ⟨.polynomial 18,[7, 349, 337],⟨areaIndex (0,1,3),true,(62779/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(62779/200000)⟩, ⟨areaIndex (1,3,5),true,(714973/1000000)⟩, ⟨areaIndex (3,4,8),false,(255411/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(25869/200000)⟩, ⟨areaIndex (0,5,7),true,(159219/1000000)⟩, ⟨areaIndex (3,4,7),false,(51197/200000)⟩,
   ⟨areaIndex (2,8,9),false,(7693/12500)⟩, ⟨areaIndex (1,5,7),true,(121351/500000)⟩, ⟨areaIndex (0,1,7),true,(25579/200000)⟩,
   ⟨areaIndex (2,4,8),false,(663043/1000000)⟩, ⟨areaIndex (0,7,8),true,(30299/250000)⟩, ⟨areaIndex (2,7,9),true,(24123/200000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 20,[4, 345, 312],⟨areaIndex (0,5,9),true,(345219/1000000)⟩⟩, .regular ⟨.polynomial 44,[11, 346, 312],⟨areaIndex (0,8,9),true,(76799/250000)⟩⟩,
   .regular ⟨.polynomial 45,[307, 340, 9],⟨areaIndex (3,5,7),false,(654469/1000000)⟩⟩, .regular ⟨.polynomial 24,[22, 14, 315],⟨areaIndex (2,5,9),true,(67509/200000)⟩⟩,
   .regular ⟨.polynomial 30,[338, 0, 334, 333, 288],⟨areaIndex (2,4,9),true,(115231/1000000)⟩⟩, .regular ⟨.polynomial 46,[338, 318, 24, 322, 2],⟨areaIndex (2,5,8),true,(116227/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[319, 64, 330, 7, 0, 344, 22],⟨areaIndex (2,5,7),true,(61967/500000)⟩⟩, .regular ⟨.polynomial 35,[326, 89, 2, 345, 337, 343, 289],⟨areaIndex (1,7,9),true,(98229/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[36, 321, 344, 325, 346, 323, 13],⟨areaIndex (1,5,8),true,(88897/500000)⟩⟩, .regular ⟨.polynomial 41,[293, 3, 326],⟨areaIndex (2,3,8),false,(697773/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[3, 21, 322],⟨areaIndex (2,5,9),true,(337549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[314, 61, 3, 347, 14, 358, 9],⟨areaIndex (0,7,8),true,(60599/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(60599/500000)⟩, ⟨areaIndex (2,5,9),true,(337549/1000000)⟩, ⟨areaIndex (2,3,8),false,(697773/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(88897/500000)⟩, ⟨areaIndex (1,7,9),true,(98229/1000000)⟩, ⟨areaIndex (2,5,7),true,(61967/500000)⟩,
   ⟨areaIndex (2,5,8),true,(116227/1000000)⟩, ⟨areaIndex (2,4,9),true,(115231/1000000)⟩, ⟨areaIndex (2,5,9),true,(67509/200000)⟩,
   ⟨areaIndex (3,5,7),false,(654469/1000000)⟩, ⟨areaIndex (0,8,9),true,(76799/250000)⟩, ⟨areaIndex (0,5,9),true,(345219/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[296, 329, 6, 26, 346, 312],⟨areaIndex (2,4,8),false,(2072/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[3, 57, 337, 35, 371, 13, 16],⟨areaIndex (0,1,7),true,(127899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[4, 58, 338, 36, 73, 15, 5],⟨areaIndex (1,5,7),true,(15169/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[2, 101, 339, 343, 297, 17],⟨areaIndex (3,4,7),false,(15999/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[13, 329, 60, 333, 16, 372, 2],⟨areaIndex (0,1,8),true,(32337/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[14, 330, 61, 334, 350, 10],⟨areaIndex (2,5,8),true,(29057/250000)⟩⟩,
   .regular ⟨.polynomial 44,[6, 363, 329],⟨areaIndex (0,8,9),true,(153599/500000)⟩⟩, .regular ⟨.polynomial 1,[303, 1, 336],⟨areaIndex (2,3,8),false,(174443/250000)⟩⟩,
   .regular ⟨.polynomial 30,[354, 9, 350, 349, 304],⟨areaIndex (2,4,9),true,(3601/31250)⟩⟩, .regular ⟨.polynomial 32,[350, 340, 0, 343, 303],⟨areaIndex (4,5,9),true,(245943/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[50, 335, 358, 339, 360, 337, 6],⟨areaIndex (1,5,8),true,(35559/200000)⟩⟩, .regular ⟨.polynomial 43,[1],⟨areaIndex (2,5,9),false,(754057/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(754057/1000000)⟩, ⟨areaIndex (1,5,8),true,(35559/200000)⟩, ⟨areaIndex (4,5,9),true,(245943/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(3601/31250)⟩, ⟨areaIndex (2,3,8),false,(174443/250000)⟩, ⟨areaIndex (0,8,9),true,(153599/500000)⟩,
   ⟨areaIndex (2,5,8),true,(29057/250000)⟩, ⟨areaIndex (0,1,8),true,(32337/250000)⟩, ⟨areaIndex (3,4,7),false,(15999/62500)⟩,
   ⟨areaIndex (1,5,7),true,(15169/62500)⟩, ⟨areaIndex (0,1,7),true,(127899/1000000)⟩, ⟨areaIndex (2,4,8),false,(2072/3125)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[332, 339, 370, 371, 10, 360, 9],⟨areaIndex (1,7,8),true,(57563/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[328, 75, 17, 361, 8, 372, 6],⟨areaIndex (0,7,8),true,(121199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[326, 341, 8, 89, 312, 2],⟨areaIndex (2,8,9),false,(307719/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[0, 338, 38, 351, 312, 373, 26],⟨areaIndex (0,5,7),true,(7961/50000)⟩⟩,
   .regular ⟨.polynomial 17,[3, 341],⟨areaIndex (1,3,5),true,(22343/31250)⟩⟩, .regular ⟨.polynomial 20,[1, 374, 341],⟨areaIndex (0,5,9),true,(17261/50000)⟩⟩,
   .regular ⟨.polynomial 44,[4, 375, 341],⟨areaIndex (0,8,9),true,(307199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[11, 75, 355, 53, 90, 2, 8],⟨areaIndex (1,5,7),true,(48541/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(48541/200000)⟩, ⟨areaIndex (0,8,9),true,(307199/1000000)⟩, ⟨areaIndex (0,5,9),true,(17261/50000)⟩,
   ⟨areaIndex (1,3,5),true,(22343/31250)⟩, ⟨areaIndex (0,5,7),true,(7961/50000)⟩, ⟨areaIndex (2,8,9),false,(307719/500000)⟩,
   ⟨areaIndex (0,7,8),true,(121199/1000000)⟩, ⟨areaIndex (1,7,8),true,(57563/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(17261/50000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(307199/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(48541/200000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (3,5,7),true,(6153/20000)⟩]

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
  have hsub : exported.all (state27.contains) = true := by decide +kernel
  intro e he
  exact hb28 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpStage0
