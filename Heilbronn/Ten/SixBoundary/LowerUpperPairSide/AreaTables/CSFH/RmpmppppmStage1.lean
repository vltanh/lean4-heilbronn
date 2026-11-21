module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmppppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmppppmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(721/1000)), ((21139/200000),(589857/1000000)), ((216119/500000),(881577/1000000)), ((83193/200000),(907/1000)), ((216119/500000),(881577/1000000)), ((417451/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((18111/62500),(788577/1000000)), ((119863/1000000),(30447/50000)), ((21133/200000),(7259/12500)), ((321991/1000000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(32761/50000))]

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
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (1,4,7) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (2,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(21274324559/25000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,4),false,(283881/500000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(151694908201/200000000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,3,4),false,(188037615931/250000000000)⟩, ⟨areaIndex (0,2,9),false,(17314184609/25000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(442486661/500000000)⟩, ⟨areaIndex (0,1,9),false,(7140473829/10000000000)⟩,
   ⟨areaIndex (0,1,3),false,(415356701/500000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (21274324559/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (283881/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (151694908201/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (188037615931/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (17314184609/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (442486661/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (7140473829/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (415356701/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,2,3,4,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 4 2 5 7 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 7 2 3 5 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 5 7 0 2 4 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 7 9 0 1 3 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 7 9 0 2 3 4

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,1,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,2,7,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,3,4,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (4,5,7,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def terms20 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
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

def relation25 : Relation := .fan (0,2,9) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,3,4) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (1,3,4) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,3,8) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,5,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (2,8,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (3,5,7) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨9,2,3,4,8⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 0 7 2 3 4 9

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 0 8 2 3 4 9

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 0 9 2 4 7 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 1 3 0 4 7 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 1 3 2 5 7 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 2 7 0 3 4 8

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 7 8 0 2 4 5

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 7 8 1 2 3 5

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (0,2,4,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,4,7,8)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (2,3,7,8)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (2,4,5,7)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (2,4,7,8)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (2,5,7,9)

def clause58 : Clause := [(relation58.index facts true).getD []]

def terms59 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms60 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause60 : Clause := [(terms60.index facts).getD []]

theorem clause60_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause60).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms60 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms60,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms61 : SignedPoly := [((-1),[(2,4,8),(2,8,9)]), ((-1023/1000),[(2,4,8)]), ((1023/1000),[(4,8,9)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 3) (d := 9) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms62 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms63 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms64 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation65 : Relation := .fan (0,4,9) 8

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 1 7 2 3 4 9

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .affine (0,2,4,9)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def terms70 : SignedPoly := [((-1),[(0,3,4),(0,4,7)]), ((-1023/1000),[(0,3,4)]), ((1023/1000),[(3,4,7)])]

def clause70 : Clause := [(terms70.index facts).getD []]

theorem clause70_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause70).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms70 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 3) (c := 9) (d := 7) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms70,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation71 : Relation := .plucker ⟨8,0,2,4,9⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .affine (0,4,7,9)

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (0,4,8,9)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (0,2,3,4)

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 2 7 0 3 4 9

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .fan (4,5,7) 8

def clause76 : Clause := [(relation76.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   clause20_holds S hbox hs,
   clause21_holds S hbox hs,
   clause22_holds S hbox hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   clause59_holds S hbox hs,
   clause60_holds S hs,
   clause61_holds S hs,
   clause62_holds S hs,
   clause63_holds S hs,
   clause64_holds S hs,
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   clause70_holds S hs,
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 51, 26],⟨areaIndex (0,4,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[10, 45, 26],⟨areaIndex (0,2,8),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[11, 52, 46],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 2,[4, 29, 27],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[58, 48, 57, 51, 11],⟨areaIndex (0,2,8),true,(120307/1000000)⟩⟩, .regular ⟨.polynomial 4,[62, 32, 57, 46, 14],⟨areaIndex (1,2,5),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 5,[59, 28, 1, 32, 3],⟨areaIndex (0,2,7),true,(54437/500000)⟩⟩, .regular ⟨.polynomial 6,[34, 29, 33, 30, 4],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[39, 26, 36, 27, 10],⟨areaIndex (3,5,9),true,(128911/1000000)⟩⟩, .regular ⟨.polynomial 8,[55, 34, 53, 36, 18],⟨areaIndex (4,5,8),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 9,[66, 41, 58, 4, 14],⟨areaIndex (0,2,5),true,(11763/125000)⟩⟩, .regular ⟨.polynomial 10,[58, 36, 55, 40, 9],⟨areaIndex (3,4,8),true,(101837/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(101837/1000000)⟩, ⟨areaIndex (0,2,5),true,(11763/125000)⟩, ⟨areaIndex (4,5,8),true,(25661/250000)⟩,
   ⟨areaIndex (3,5,9),true,(128911/1000000)⟩, ⟨areaIndex (2,5,7),true,(105223/1000000)⟩, ⟨areaIndex (0,2,7),true,(54437/500000)⟩,
   ⟨areaIndex (1,2,5),true,(25661/250000)⟩, ⟨areaIndex (0,2,8),true,(120307/1000000)⟩, ⟨areaIndex (4,5,7),false,(695577/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (0,2,8),false,(509577/1000000)⟩, ⟨areaIndex (0,4,7),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[4, 56, 25, 65, 34, 58, 11],⟨areaIndex (2,5,8),true,(119291/1000000)⟩⟩, .regular ⟨.polynomial 12,[44, 55, 4, 6, 41, 56, 13],⟨areaIndex (0,3,7),true,(102501/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[67, 27, 39, 57, 58, 6, 10],⟨areaIndex (0,2,8),true,(901/6250)⟩⟩, .regular ⟨.polynomial 14,[52, 57, 63, 48, 71, 31, 27],⟨areaIndex (5,7,9),true,(5967/50000)⟩⟩,
   .regular ⟨.polynomial 15,[48, 58, 65, 37, 69, 32, 26],⟨areaIndex (4,7,9),true,(22939/200000)⟩⟩, .regular ⟨.polynomial 16,[72, 3, 53],⟨areaIndex (0,1,3),true,(288501/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 60, 39],⟨areaIndex (0,2,9),true,(147437/500000)⟩⟩, .regular ⟨.polynomial 18,[66, 63, 7],⟨areaIndex (0,3,4),true,(287837/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[10, 34, 33],⟨areaIndex (4,5,7),true,(72161/250000)⟩⟩, .regular ⟨.polynomial 20,[1],⟨areaIndex (0,1,3),false,(712163/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (0,3,4),false,(711499/1000000)⟩⟩, .regular ⟨.polynomial 21,[61],⟨areaIndex (0,1,4),false,(721/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(721/1000)⟩, ⟨areaIndex (0,3,4),false,(711499/1000000)⟩, ⟨areaIndex (0,1,3),false,(712163/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(72161/250000)⟩, ⟨areaIndex (0,3,4),true,(287837/1000000)⟩, ⟨areaIndex (0,2,9),true,(147437/500000)⟩,
   ⟨areaIndex (0,1,3),true,(288501/1000000)⟩, ⟨areaIndex (4,7,9),true,(22939/200000)⟩, ⟨areaIndex (5,7,9),true,(5967/50000)⟩,
   ⟨areaIndex (0,2,8),true,(901/6250)⟩, ⟨areaIndex (0,3,7),true,(102501/1000000)⟩, ⟨areaIndex (2,5,8),true,(119291/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[51],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 23,[44],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 23,[57],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 24,[54],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[6, 64, 14, 83, 4, 5],⟨areaIndex (0,4,7),false,(312803/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[7, 65, 15, 84, 10, 68, 57],⟨areaIndex (2,7,9),true,(59681/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[41, 63, 72, 85, 10, 68, 48],⟨areaIndex (3,4,7),true,(142601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[40, 56, 75, 16, 39, 6],⟨areaIndex (2,8,9),false,(278147/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[41, 57, 76, 17, 12, 64],⟨areaIndex (3,4,8),true,(51793/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[41, 3, 75, 26, 80, 62, 48],⟨areaIndex (3,7,8),true,(14747/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[11, 1, 78, 81, 12, 39],⟨areaIndex (1,3,8),false,(40787/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, true⟩,[12, 2, 79, 82, 45, 7],⟨areaIndex (2,3,8),false,(693621/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(693621/1000000)⟩, ⟨areaIndex (1,3,8),false,(40787/62500)⟩, ⟨areaIndex (3,7,8),true,(14747/125000)⟩,
   ⟨areaIndex (3,4,8),true,(51793/500000)⟩, ⟨areaIndex (2,8,9),false,(278147/500000)⟩, ⟨areaIndex (3,4,7),true,(142601/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(59681/500000)⟩, ⟨areaIndex (0,4,7),false,(312803/500000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,4, true⟩,[13, 3, 80, 83, 45, 68],⟨areaIndex (2,4,8),false,(635637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[14, 4, 81, 84, 79, 53, 20],⟨areaIndex (7,8,9),true,(19167/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[3, 4, 72, 74, 77, 66, 58],⟨areaIndex (2,7,9),true,(59753/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[3, 5, 61, 69, 70, 26],⟨areaIndex (2,5,7),true,(21809/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[41, 19, 0, 66, 68, 58, 31],⟨areaIndex (3,7,9),true,(24197/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[42, 20, 1, 67, 42],⟨areaIndex (4,5,7),false,(169883/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[43, 32, 29, 67, 14, 15],⟨areaIndex (3,4,8),false,(132297/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[6, 57, 65, 69, 96, 28],⟨areaIndex (0,2,7),true,(122631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[7, 58, 66, 70, 71, 31],⟨areaIndex (2,5,7),true,(7437/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[8, 59, 67, 71, 17, 2],⟨areaIndex (3,4,7),false,(63793/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 59, 60, 36, 99, 35, 2],⟨areaIndex (0,2,8),true,(90257/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[5, 60, 61, 37, 20, 1],⟨areaIndex (3,4,8),false,(64111/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(64111/250000)⟩, ⟨areaIndex (0,2,8),true,(90257/500000)⟩, ⟨areaIndex (3,4,7),false,(63793/250000)⟩,
   ⟨areaIndex (2,5,7),true,(7437/62500)⟩, ⟨areaIndex (0,2,7),true,(122631/1000000)⟩, ⟨areaIndex (3,4,8),false,(132297/500000)⟩,
   ⟨areaIndex (4,5,7),false,(169883/250000)⟩, ⟨areaIndex (3,7,9),true,(24197/250000)⟩, ⟨areaIndex (2,5,7),true,(21809/200000)⟩,
   ⟨areaIndex (2,7,9),true,(59753/500000)⟩, ⟨areaIndex (7,8,9),true,(19167/200000)⟩, ⟨areaIndex (2,4,8),false,(635637/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 1,[57, 1, 92],⟨areaIndex (2,4,8),false,(608063/1000000)⟩⟩, .regular ⟨.polynomial 25,[5, 91, 10],⟨areaIndex (0,2,9),true,(335137/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[97, 94, 17],⟨areaIndex (0,3,4),true,(144793/500000)⟩⟩, .regular ⟨.polynomial 27,[87, 86, 20],⟨areaIndex (1,3,4),true,(328601/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[82, 74, 18],⟨areaIndex (2,3,8),true,(37997/125000)⟩⟩, .regular ⟨.polynomial 29,[8, 14, 37],⟨areaIndex (2,5,9),true,(178919/500000)⟩⟩,
   .regular ⟨.polynomial 30,[76, 15, 16],⟨areaIndex (2,8,9),true,(308341/1000000)⟩⟩, .regular ⟨.polynomial 31,[72, 21, 68],⟨areaIndex (3,5,7),true,(37997/125000)⟩⟩,
   .regular ⟨.polynomial 32,[113, 102, 112, 109, 32],⟨areaIndex (0,2,5),true,(101513/1000000)⟩⟩, .regular ⟨.polynomial 4,[114, 84, 0, 98, 66],⟨areaIndex (1,2,5),true,(52669/500000)⟩⟩,
   .regular ⟨.polynomial 5,[111, 80, 11, 84, 9],⟨areaIndex (0,2,7),true,(16719/125000)⟩⟩, .regular ⟨.polynomial 33,[100, 87, 98, 91, 34],⟨areaIndex (1,2,3),true,(24157/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(24157/200000)⟩, ⟨areaIndex (0,2,7),true,(16719/125000)⟩, ⟨areaIndex (1,2,5),true,(52669/500000)⟩,
   ⟨areaIndex (0,2,5),true,(101513/1000000)⟩, ⟨areaIndex (3,5,7),true,(37997/125000)⟩, ⟨areaIndex (2,8,9),true,(308341/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(178919/500000)⟩, ⟨areaIndex (2,3,8),true,(37997/125000)⟩, ⟨areaIndex (1,3,4),true,(328601/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(144793/500000)⟩, ⟨areaIndex (0,2,9),true,(335137/1000000)⟩, ⟨areaIndex (2,4,8),false,(608063/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 34,[92, 6, 88, 87, 34],⟨areaIndex (2,4,9),true,(117881/1000000)⟩⟩, .regular ⟨.polynomial 6,[88, 83, 87, 48, 12],⟨areaIndex (2,5,7),true,(31097/250000)⟩⟩,
   .regular ⟨.polynomial 35,[2, 80, 10, 90, 34],⟨areaIndex (1,3,9),true,(68289/500000)⟩⟩, .regular ⟨.polynomial 36,[3, 7, 99, 94, 67],⟨areaIndex (2,3,7),true,(51131/500000)⟩⟩,
   .regular ⟨.polynomial 7,[95, 82, 92, 83, 36],⟨areaIndex (3,5,9),true,(119593/500000)⟩⟩, .regular ⟨.polynomial 37,[14, 90, 109, 97, 74],⟨areaIndex (3,4,8),true,(5207/50000)⟩⟩,
   .regular ⟨.polynomial 38,[119, 84, 15, 5, 38],⟨areaIndex (0,4,9),true,(322479/1000000)⟩⟩, .regular ⟨.polynomial 39,[73, 40, 70, 39, 94],⟨areaIndex (1,3,4),false,(730811/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[93, 86, 7, 2, 40],⟨areaIndex (4,8,9),true,(7807/62500)⟩⟩, .regular ⟨.polynomial 41,[55, 104, 114, 105, 23],⟨areaIndex (0,1,7),true,(139041/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[106, 49, 105, 14, 24],⟨areaIndex (1,5,7),true,(107993/500000)⟩⟩, .regular ⟨.polynomial 10,[118, 96, 115, 18, 23],⟨areaIndex (0,2,8),true,(211417/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(211417/1000000)⟩, ⟨areaIndex (1,5,7),true,(107993/500000)⟩, ⟨areaIndex (0,1,7),true,(139041/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(7807/62500)⟩, ⟨areaIndex (1,3,4),false,(730811/1000000)⟩, ⟨areaIndex (0,4,9),true,(322479/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(5207/50000)⟩, ⟨areaIndex (3,5,9),true,(119593/500000)⟩, ⟨areaIndex (2,3,7),true,(51131/500000)⟩,
   ⟨areaIndex (1,3,9),true,(68289/500000)⟩, ⟨areaIndex (2,5,7),true,(31097/250000)⟩, ⟨areaIndex (2,4,9),true,(117881/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 10,[119, 97, 116, 19, 70],⟨areaIndex (3,4,8),true,(21279/200000)⟩⟩, .regular ⟨.polynomial 43,[23, 91, 6, 101, 48],⟨areaIndex (0,3,9),true,(199863/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[102, 5, 19, 92, 49],⟨areaIndex (3,8,9),true,(65837/500000)⟩⟩, .regular ⟨.polynomial 11,[13, 119, 88, 128, 97, 121, 46],⟨areaIndex (2,5,8),true,(135483/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[108, 118, 94, 17, 104, 121, 51],⟨areaIndex (0,3,7),true,(32287/200000)⟩⟩, .regular ⟨.polynomial 46,[95, 5, 16, 124, 105, 121, 49],⟨areaIndex (0,8,9),true,(25669/200000)⟩⟩,
   .regular ⟨.polynomial 47,[104, 0, 100, 11, 103, 120, 86],⟨areaIndex (4,7,8),true,(49001/500000)⟩⟩, .regular ⟨.polynomial 48,[124, 16, 121, 27, 12, 115, 57],⟨areaIndex (4,7,9),true,(138529/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[93, 20, 102, 117, 4, 116, 45],⟨areaIndex (2,5,7),true,(135421/1000000)⟩⟩, .regular ⟨.polynomial 50,[30, 103, 125, 17, 128, 107, 33],⟨areaIndex (0,2,7),true,(175831/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[135, 95, 128, 104, 25, 3, 83],⟨areaIndex (0,7,8),true,(94307/1000000)⟩⟩, .regular ⟨.polynomial 52,[23, 96, 120, 105, 25, 49, 57],⟨areaIndex (1,7,8),true,(48623/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(48623/500000)⟩, ⟨areaIndex (0,7,8),true,(94307/1000000)⟩, ⟨areaIndex (0,2,7),true,(175831/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(135421/1000000)⟩, ⟨areaIndex (4,7,9),true,(138529/1000000)⟩, ⟨areaIndex (4,7,8),true,(49001/500000)⟩,
   ⟨areaIndex (0,8,9),true,(25669/200000)⟩, ⟨areaIndex (0,3,7),true,(32287/200000)⟩, ⟨areaIndex (2,5,8),true,(135483/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(65837/500000)⟩, ⟨areaIndex (0,3,9),true,(199863/1000000)⟩, ⟨areaIndex (3,4,8),true,(21279/200000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 14,[121, 126, 132, 117, 140, 43, 62],⟨areaIndex (5,7,9),true,(139701/1000000)⟩⟩, .regular ⟨.polynomial 16,[15, 8, 121],⟨areaIndex (0,1,3),true,(98369/250000)⟩⟩,
   .regular ⟨.polynomial 53,[95, 14, 130],⟨areaIndex (2,4,8),false,(14429/25000)⟩⟩, .regular ⟨.polynomial 17,[5, 129, 48],⟨areaIndex (0,2,9),true,(388337/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[135, 132, 15],⟨areaIndex (0,3,4),true,(58479/200000)⟩⟩, .regular ⟨.polynomial 54,[133, 6, 10],⟨areaIndex (0,4,7),true,(285309/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[26, 112, 56],⟨areaIndex (2,3,8),true,(156619/500000)⟩⟩, .regular ⟨.polynomial 56,[92, 117, 10],⟨areaIndex (4,5,7),false,(163289/250000)⟩⟩,
   .regular ⟨.polynomial 57,[118, 114, 13],⟨areaIndex (2,4,8),true,(142001/500000)⟩⟩, .regular ⟨.polynomial 58,[12, 54, 8],⟨areaIndex (2,5,9),true,(98657/250000)⟩⟩,
   .regular ⟨.polynomial 19,[84, 15, 107],⟨areaIndex (4,5,7),true,(146823/500000)⟩⟩, .regular ⟨.polynomial 20,[6],⟨areaIndex (0,1,3),false,(141521/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(141521/200000)⟩, ⟨areaIndex (4,5,7),true,(146823/500000)⟩, ⟨areaIndex (2,5,9),true,(98657/250000)⟩,
   ⟨areaIndex (2,4,8),true,(142001/500000)⟩, ⟨areaIndex (4,5,7),false,(163289/250000)⟩, ⟨areaIndex (2,3,8),true,(156619/500000)⟩,
   ⟨areaIndex (0,4,7),true,(285309/1000000)⟩, ⟨areaIndex (0,3,4),true,(58479/200000)⟩, ⟨areaIndex (0,2,9),true,(388337/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(14429/25000)⟩, ⟨areaIndex (0,1,3),true,(98369/250000)⟩, ⟨areaIndex (5,7,9),true,(139701/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 20,[10],⟨areaIndex (0,3,4),false,(151631/250000)⟩⟩, .regular ⟨.polynomial 21,[45],⟨areaIndex (0,1,4),false,(671399/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[4],⟨areaIndex (4,5,9),false,(151343/250000)⟩⟩, .support 60 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [44, 12] ⟨areaIndex (2,4,9),true,(6719/50000)⟩,
   .support 61 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [7, 68] ⟨areaIndex (4,8,9),true,(25913/200000)⟩, .regular ⟨.polynomial 62,[41],⟨areaIndex (1,2,5),true,(24157/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[6, 138, 25, 32, 4, 5],⟨areaIndex (0,4,7),false,(57041/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[7, 139, 26, 33, 15, 142, 131],⟨areaIndex (2,7,9),true,(26363/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[115, 137, 146, 34, 15, 52, 122],⟨areaIndex (3,4,7),true,(29931/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[114, 131, 15, 23, 31, 133, 123],⟨areaIndex (3,7,9),true,(104273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[115, 13, 150, 34, 115],⟨areaIndex (0,2,8),false,(20183/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[116, 14, 151, 35, 115, 82],⟨areaIndex (2,8,9),false,(263401/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(263401/500000)⟩, ⟨areaIndex (0,2,8),false,(20183/40000)⟩, ⟨areaIndex (3,7,9),true,(104273/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(29931/200000)⟩, ⟨areaIndex (2,7,9),true,(26363/200000)⟩, ⟨areaIndex (0,4,7),false,(57041/100000)⟩,
   ⟨areaIndex (1,2,5),true,(24157/200000)⟩, ⟨areaIndex (4,8,9),true,(25913/200000)⟩, ⟨areaIndex (2,4,9),true,(6719/50000)⟩,
   ⟨areaIndex (4,5,9),false,(151343/250000)⟩, ⟨areaIndex (0,1,4),false,(671399/1000000)⟩, ⟨areaIndex (0,3,4),false,(151631/250000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[117, 15, 152, 36, 19, 140],⟨areaIndex (3,4,8),true,(1667/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[118, 16, 153, 37, 155, 136],⟨areaIndex (4,5,8),true,(25793/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[118, 6, 152, 28, 158, 141, 45],⟨areaIndex (3,5,7),true,(307837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[119, 7, 153, 29, 158, 20, 36],⟨areaIndex (3,7,8),true,(16549/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[15, 3, 156, 159, 16, 44],⟨areaIndex (1,3,8),false,(38417/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[16, 4, 157, 160, 155, 7, 33],⟨areaIndex (7,8,9),true,(101709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[118, 3, 43, 150, 54, 145],⟨areaIndex (2,3,7),true,(102733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[116, 20, 34, 141, 143, 133, 50],⟨areaIndex (3,7,9),true,(108421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[117, 6, 40, 23, 144, 134, 51],⟨areaIndex (3,8,9),true,(70047/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[30, 38, 139, 143, 89, 69],⟨areaIndex (3,4,7),false,(62177/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[26, 131, 39, 8, 91, 0],⟨areaIndex (3,4,8),false,(253381/1000000)⟩⟩, .regular ⟨.polynomial 63,[36, 141],⟨areaIndex (0,2,4),true,(694157/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(694157/1000000)⟩, ⟨areaIndex (3,4,8),false,(253381/1000000)⟩, ⟨areaIndex (3,4,7),false,(62177/250000)⟩,
   ⟨areaIndex (3,8,9),true,(70047/500000)⟩, ⟨areaIndex (3,7,9),true,(108421/1000000)⟩, ⟨areaIndex (2,3,7),true,(102733/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(101709/1000000)⟩, ⟨areaIndex (1,3,8),false,(38417/62500)⟩, ⟨areaIndex (3,7,8),true,(16549/125000)⟩,
   ⟨areaIndex (3,5,7),true,(307837/1000000)⟩, ⟨areaIndex (4,5,8),true,(25793/250000)⟩, ⟨areaIndex (3,4,8),true,(1667/15625)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 64,[36, 133],⟨areaIndex (1,3,5),true,(87137/125000)⟩⟩, .regular ⟨.polynomial 25,[39, 163, 17],⟨areaIndex (0,2,9),true,(200323/500000)⟩⟩,
   .regular ⟨.polynomial 26,[169, 166, 13],⟨areaIndex (0,3,4),true,(18293/62500)⟩⟩, .regular ⟨.polynomial 65,[167, 45, 22],⟨areaIndex (0,4,9),true,(35091/100000)⟩⟩,
   .regular ⟨.polynomial 27,[160, 159, 19],⟨areaIndex (1,3,4),true,(67131/200000)⟩⟩, .regular ⟨.polynomial 28,[10, 147, 13],⟨areaIndex (2,3,8),true,(21/64)⟩⟩,
   .regular ⟨.polynomial 30,[148, 22, 12],⟨areaIndex (2,8,9),true,(81631/250000)⟩⟩, .regular ⟨.polynomial 31,[144, 15, 140],⟨areaIndex (3,5,7),true,(39799/125000)⟩⟩,
   .regular ⟨.polynomial 32,[185, 174, 184, 8, 30],⟨areaIndex (0,2,5),true,(54517/500000)⟩⟩, .regular ⟨.polynomial 35,[69, 147, 4, 157, 101],⟨areaIndex (1,3,9),true,(138721/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[70, 2, 166, 161, 134],⟨areaIndex (2,3,7),true,(104021/1000000)⟩⟩, .regular ⟨.polynomial 66,[158, 149, 31, 150, 32],⟨areaIndex (2,3,4),true,(127259/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(127259/1000000)⟩, ⟨areaIndex (2,3,7),true,(104021/1000000)⟩, ⟨areaIndex (1,3,9),true,(138721/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(54517/500000)⟩, ⟨areaIndex (3,5,7),true,(39799/125000)⟩, ⟨areaIndex (2,8,9),true,(81631/250000)⟩,
   ⟨areaIndex (2,3,8),true,(21/64)⟩, ⟨areaIndex (1,3,4),true,(67131/200000)⟩, ⟨areaIndex (0,4,9),true,(35091/100000)⟩,
   ⟨areaIndex (0,3,4),true,(18293/62500)⟩, ⟨areaIndex (0,2,9),true,(200323/500000)⟩, ⟨areaIndex (1,3,5),true,(87137/125000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 41,[55, 167, 42, 168, 14],⟨areaIndex (0,1,7),true,(41763/250000)⟩⟩, .regular ⟨.polynomial 10,[180, 40, 177, 7, 14],⟨areaIndex (0,2,8),true,(7021/31250)⟩⟩,
   .regular ⟨.polynomial 10,[181, 41, 178, 8, 27],⟨areaIndex (3,4,8),true,(112823/1000000)⟩⟩, .regular ⟨.polynomial 11,[54, 179, 148, 15, 157, 181, 32],⟨areaIndex (2,5,8),true,(150417/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[4, 178, 154, 54, 164, 46, 111],⟨areaIndex (0,3,7),true,(178827/1000000)⟩⟩, .regular ⟨.polynomial 46,[155, 3, 37, 184, 165, 181, 109],⟨areaIndex (0,8,9),true,(34347/250000)⟩⟩,
   .regular ⟨.polynomial 47,[164, 0, 160, 14, 45, 180, 146],⟨areaIndex (4,7,8),true,(51853/500000)⟩⟩, .regular ⟨.polynomial 48,[49, 9, 181, 14, 15, 175, 43],⟨areaIndex (4,7,9),true,(146167/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[153, 80, 162, 19, 4, 176, 27],⟨areaIndex (2,5,7),true,(146503/1000000)⟩⟩, .regular ⟨.polynomial 67,[159, 181, 41, 177, 169, 176, 113],⟨areaIndex (1,7,9),true,(9737/100000)⟩⟩,
   .regular ⟨.polynomial 50,[19, 164, 186, 11, 189, 168, 23],⟨areaIndex (0,2,7),true,(8987/50000)⟩⟩, .regular ⟨.polynomial 51,[23, 156, 189, 165, 14, 4, 144],⟨areaIndex (0,7,8),true,(19173/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(19173/200000)⟩, ⟨areaIndex (0,2,7),true,(8987/50000)⟩, ⟨areaIndex (1,7,9),true,(9737/100000)⟩,
   ⟨areaIndex (2,5,7),true,(146503/1000000)⟩, ⟨areaIndex (4,7,9),true,(146167/1000000)⟩, ⟨areaIndex (4,7,8),true,(51853/500000)⟩,
   ⟨areaIndex (0,8,9),true,(34347/250000)⟩, ⟨areaIndex (0,3,7),true,(178827/1000000)⟩, ⟨areaIndex (2,5,8),true,(150417/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(112823/1000000)⟩, ⟨areaIndex (0,2,8),true,(7021/31250)⟩, ⟨areaIndex (0,1,7),true,(41763/250000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 52,[84, 157, 23, 166, 42, 32, 118],⟨areaIndex (1,7,8),true,(25373/250000)⟩⟩, .regular ⟨.polynomial 16,[12, 8, 181],⟨areaIndex (0,1,3),true,(438879/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[155, 12, 190],⟨areaIndex (2,4,8),false,(112781/200000)⟩⟩, .regular ⟨.polynomial 68,[156, 25, 122],⟨areaIndex (0,4,9),false,(786931/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 190, 44],⟨areaIndex (0,2,9),true,(80911/200000)⟩⟩, .regular ⟨.polynomial 18,[196, 193, 14],⟨areaIndex (0,3,4),true,(298823/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[194, 6, 11],⟨areaIndex (0,4,7),true,(292571/1000000)⟩⟩, .regular ⟨.polynomial 55,[20, 173, 39],⟨areaIndex (2,3,8),true,(329413/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[178, 174, 13],⟨areaIndex (2,4,8),true,(144853/500000)⟩⟩, .regular ⟨.polynomial 19,[43, 14, 166],⟨areaIndex (4,5,7),true,(149939/500000)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (0,1,3),false,(701177/1000000)⟩⟩, .regular ⟨.polynomial 20,[9],⟨areaIndex (0,3,4),false,(561121/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(561121/1000000)⟩, ⟨areaIndex (0,1,3),false,(701177/1000000)⟩, ⟨areaIndex (4,5,7),true,(149939/500000)⟩,
   ⟨areaIndex (2,4,8),true,(144853/500000)⟩, ⟨areaIndex (2,3,8),true,(329413/1000000)⟩, ⟨areaIndex (0,4,7),true,(292571/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(298823/1000000)⟩, ⟨areaIndex (0,2,9),true,(80911/200000)⟩, ⟨areaIndex (0,4,9),false,(786931/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(112781/200000)⟩, ⟨areaIndex (0,1,3),true,(438879/1000000)⟩, ⟨areaIndex (1,7,8),true,(25373/250000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 21,[31],⟨areaIndex (0,1,4),false,(132869/200000)⟩⟩, .regular ⟨.polynomial 22,[57],⟨areaIndex (2,4,5),false,(43281/50000)⟩⟩,
   .support 60 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [31, 11] ⟨areaIndex (2,4,9),true,(29307/200000)⟩, .support 61 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [6, 51] ⟨areaIndex (4,8,9),true,(140519/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[5, 196, 23, 27, 3, 4],⟨areaIndex (0,4,7),false,(275819/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[6, 197, 24, 28, 12, 200, 189],⟨areaIndex (2,7,9),true,(67161/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[173, 20, 204, 29, 12, 37, 180],⟨areaIndex (3,4,7),true,(15267/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[172, 10, 207, 29, 172],⟨areaIndex (0,2,8),false,(498871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[173, 11, 208, 30, 172, 139],⟨areaIndex (2,8,9),false,(520989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[174, 12, 209, 31, 211, 192],⟨areaIndex (4,5,8),true,(103773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[174, 4, 208, 23, 213, 14, 49],⟨areaIndex (3,7,8),true,(17121/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[11, 32, 211, 214, 12, 99],⟨areaIndex (1,3,8),false,(603729/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(603729/1000000)⟩, ⟨areaIndex (3,7,8),true,(17121/125000)⟩, ⟨areaIndex (4,5,8),true,(103773/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(520989/1000000)⟩, ⟨areaIndex (0,2,8),false,(498871/1000000)⟩, ⟨areaIndex (3,4,7),true,(15267/100000)⟩,
   ⟨areaIndex (2,7,9),true,(67161/500000)⟩, ⟨areaIndex (0,4,7),false,(275819/500000)⟩, ⟨areaIndex (4,8,9),true,(140519/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(29307/200000)⟩, ⟨areaIndex (2,4,5),false,(43281/50000)⟩, ⟨areaIndex (0,1,4),false,(132869/200000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[12, 33, 212, 215, 210, 52, 28],⟨areaIndex (7,8,9),true,(104367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 15, 28, 195, 197, 187, 104],⟨areaIndex (3,7,9),true,(21741/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[12, 16, 29, 196, 12],⟨areaIndex (4,5,7),false,(626117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[13, 5, 35, 18, 143, 144],⟨areaIndex (3,4,8),false,(63207/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[25, 33, 194, 198, 144, 0],⟨areaIndex (3,4,7),false,(49353/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[2, 186, 34, 7, 146, 0],⟨areaIndex (3,4,8),false,(250731/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[30, 196],⟨areaIndex (0,2,4),true,(139143/200000)⟩⟩, .regular ⟨.polynomial 64,[30, 188],⟨areaIndex (1,3,5),true,(350671/500000)⟩⟩,
   .regular ⟨.polynomial 25,[33, 218, 14],⟨areaIndex (0,2,9),true,(203531/500000)⟩⟩, .regular ⟨.polynomial 65,[221, 39, 17],⟨areaIndex (0,4,9),true,(370907/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[214, 213, 15],⟨areaIndex (1,3,4),true,(33867/100000)⟩⟩, .regular ⟨.polynomial 28,[48, 201, 12],⟨areaIndex (2,3,8),true,(333989/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(333989/1000000)⟩, ⟨areaIndex (1,3,4),true,(33867/100000)⟩, ⟨areaIndex (0,4,9),true,(370907/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(203531/500000)⟩, ⟨areaIndex (1,3,5),true,(350671/500000)⟩, ⟨areaIndex (0,2,4),true,(139143/200000)⟩,
   ⟨areaIndex (3,4,8),false,(250731/1000000)⟩, ⟨areaIndex (3,4,7),false,(49353/200000)⟩, ⟨areaIndex (3,4,8),false,(63207/250000)⟩,
   ⟨areaIndex (4,5,7),false,(626117/1000000)⟩, ⟨areaIndex (3,7,9),true,(21741/200000)⟩, ⟨areaIndex (7,8,9),true,(104367/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 30,[202, 18, 11],⟨areaIndex (2,8,9),true,(331689/1000000)⟩⟩, .regular ⟨.polynomial 31,[198, 14, 194],⟨areaIndex (3,5,7),true,(40371/125000)⟩⟩,
   .regular ⟨.polynomial 32,[239, 228, 238, 7, 25],⟨areaIndex (0,2,5),true,(11041/100000)⟩⟩, .regular ⟨.polynomial 33,[224, 211, 222, 51, 158],⟨areaIndex (1,2,3),true,(12347/100000)⟩⟩,
   .regular ⟨.polynomial 35,[0, 202, 5, 212, 156],⟨areaIndex (1,3,9),true,(70227/500000)⟩⟩, .regular ⟨.polynomial 36,[1, 3, 221, 216, 189],⟨areaIndex (2,3,7),true,(21091/200000)⟩⟩,
   .regular ⟨.polynomial 69,[190, 13, 222, 205, 4],⟨areaIndex (1,3,4),false,(182441/250000)⟩⟩, .regular ⟨.polynomial 38,[12, 205, 37, 28, 39],⟨areaIndex (2,3,4),true,(17233/125000)⟩⟩,
   .regular ⟨.polynomial 40,[35, 206, 29, 53, 160],⟨areaIndex (4,8,9),true,(5683/40000)⟩⟩, .regular ⟨.polynomial 41,[52, 224, 38, 225, 16],⟨areaIndex (0,1,7),true,(88829/500000)⟩⟩,
   .regular ⟨.polynomial 10,[237, 37, 234, 10, 16],⟨areaIndex (0,2,8),true,(115669/500000)⟩⟩, .regular ⟨.polynomial 10,[238, 38, 235, 11, 27],⟨areaIndex (3,4,8),true,(116269/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(116269/1000000)⟩, ⟨areaIndex (0,2,8),true,(115669/500000)⟩, ⟨areaIndex (0,1,7),true,(88829/500000)⟩,
   ⟨areaIndex (4,8,9),true,(5683/40000)⟩, ⟨areaIndex (2,3,4),true,(17233/125000)⟩, ⟨areaIndex (1,3,4),false,(182441/250000)⟩,
   ⟨areaIndex (2,3,7),true,(21091/200000)⟩, ⟨areaIndex (1,3,9),true,(70227/500000)⟩, ⟨areaIndex (1,2,3),true,(12347/100000)⟩,
   ⟨areaIndex (0,2,5),true,(11041/100000)⟩, ⟨areaIndex (3,5,7),true,(40371/125000)⟩, ⟨areaIndex (2,8,9),true,(331689/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 44,[220, 3, 11, 210, 167],⟨areaIndex (3,8,9),true,(143987/1000000)⟩⟩, .regular ⟨.polynomial 11,[52, 237, 206, 18, 215, 239, 32],⟨areaIndex (2,5,8),true,(157667/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[6, 236, 212, 51, 222, 43, 169],⟨areaIndex (0,3,7),true,(37089/200000)⟩⟩, .regular ⟨.polynomial 46,[213, 4, 36, 242, 223, 239, 167],⟨areaIndex (0,8,9),true,(35777/250000)⟩⟩,
   .regular ⟨.polynomial 47,[222, 0, 218, 18, 43, 238, 204],⟨areaIndex (4,7,8),true,(53963/500000)⟩⟩, .regular ⟨.polynomial 48,[46, 12, 239, 18, 19, 233, 42],⟨areaIndex (4,7,9),true,(152719/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[211, 14, 220, 22, 4, 234, 30],⟨areaIndex (2,5,7),true,(151343/1000000)⟩⟩, .regular ⟨.polynomial 67,[217, 239, 40, 235, 227, 234, 171],⟨areaIndex (1,7,9),true,(12633/125000)⟩⟩,
   .regular ⟨.polynomial 50,[50, 222, 244, 14, 247, 226, 26],⟨areaIndex (0,2,7),true,(2882/15625)⟩⟩, .regular ⟨.polynomial 51,[26, 214, 247, 223, 18, 4, 43],⟨areaIndex (0,7,8),true,(98503/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[18, 215, 26, 224, 100, 35, 176],⟨areaIndex (1,7,8),true,(25703/250000)⟩⟩, .regular ⟨.polynomial 14,[27, 245, 251, 3, 259, 33, 48],⟨areaIndex (5,7,9),true,(147653/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(147653/1000000)⟩, ⟨areaIndex (1,7,8),true,(25703/250000)⟩, ⟨areaIndex (0,7,8),true,(98503/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(2882/15625)⟩, ⟨areaIndex (1,7,9),true,(12633/125000)⟩, ⟨areaIndex (2,5,7),true,(151343/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(152719/1000000)⟩, ⟨areaIndex (4,7,8),true,(53963/500000)⟩, ⟨areaIndex (0,8,9),true,(35777/250000)⟩,
   ⟨areaIndex (0,3,7),true,(37089/200000)⟩, ⟨areaIndex (2,5,8),true,(157667/1000000)⟩, ⟨areaIndex (3,8,9),true,(143987/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 53,[213, 13, 248],⟨areaIndex (2,4,8),false,(557239/1000000)⟩⟩, .regular ⟨.polynomial 68,[214, 28, 180],⟨areaIndex (0,4,9),false,(156103/200000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 248, 44],⟨areaIndex (0,2,9),true,(41177/100000)⟩⟩, .regular ⟨.polynomial 18,[254, 251, 15],⟨areaIndex (0,3,4),true,(302269/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[252, 6, 11],⟨areaIndex (0,4,7),true,(299429/1000000)⟩⟩, .regular ⟨.polynomial 55,[23, 231, 42],⟨areaIndex (2,3,8),true,(335423/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[236, 232, 13],⟨areaIndex (2,4,8),true,(146963/500000)⟩⟩, .regular ⟨.polynomial 58,[12, 49, 7],⟨areaIndex (2,5,9),true,(216659/500000)⟩⟩,
   .regular ⟨.polynomial 19,[46, 15, 225],⟨areaIndex (4,5,7),true,(304699/1000000)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (0,1,3),false,(697731/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[35],⟨areaIndex (0,1,4),false,(66133/100000)⟩⟩, .regular ⟨.polynomial 22,[56],⟨areaIndex (2,4,5),false,(170693/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(170693/200000)⟩, ⟨areaIndex (0,1,4),false,(66133/100000)⟩, ⟨areaIndex (0,1,3),false,(697731/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(304699/1000000)⟩, ⟨areaIndex (2,5,9),true,(216659/500000)⟩, ⟨areaIndex (2,4,8),true,(146963/500000)⟩,
   ⟨areaIndex (2,3,8),true,(335423/1000000)⟩, ⟨areaIndex (0,4,7),true,(299429/1000000)⟩, ⟨areaIndex (0,3,4),true,(302269/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(41177/100000)⟩, ⟨areaIndex (0,4,9),false,(156103/200000)⟩, ⟨areaIndex (2,4,8),false,(557239/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 59,[4],⟨areaIndex (4,5,9),false,(283341/500000)⟩⟩, .support 70 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [44, 56] ⟨areaIndex (0,3,4),false,(133889/250000)⟩,
   .support 60 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [37, 13] ⟨areaIndex (2,4,9),true,(75507/500000)⟩, .support 61 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [8, 54] ⟨areaIndex (4,8,9),true,(36059/250000)⟩,
   .regular ⟨.polynomial 62,[36],⟨areaIndex (1,2,5),true,(12347/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[7, 257, 26, 31, 6, 3],⟨areaIndex (0,4,7),false,(541157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[8, 258, 27, 32, 15, 261, 250],⟨areaIndex (2,7,9),true,(2117/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[234, 23, 265, 33, 15, 44, 241],⟨areaIndex (3,4,7),true,(19327/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[233, 13, 268, 33, 233],⟨areaIndex (0,2,8),false,(494651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[234, 14, 269, 34, 271, 252],⟨areaIndex (4,5,8),true,(104219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[234, 3, 268, 25, 273, 16, 33],⟨areaIndex (3,7,8),true,(34783/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[9, 35, 271, 274, 13, 40],⟨areaIndex (1,3,8),false,(298043/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(298043/500000)⟩, ⟨areaIndex (3,7,8),true,(34783/250000)⟩, ⟨areaIndex (4,5,8),true,(104219/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(494651/1000000)⟩, ⟨areaIndex (3,4,7),true,(19327/125000)⟩, ⟨areaIndex (2,7,9),true,(2117/15625)⟩,
   ⟨areaIndex (0,4,7),false,(541157/1000000)⟩, ⟨areaIndex (1,2,5),true,(12347/100000)⟩, ⟨areaIndex (4,8,9),true,(36059/250000)⟩,
   ⟨areaIndex (2,4,9),true,(75507/500000)⟩, ⟨areaIndex (0,3,4),false,(133889/250000)⟩, ⟨areaIndex (4,5,9),false,(283341/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,3, true⟩,[10, 36, 272, 275, 238, 200],⟨areaIndex (2,3,8),false,(315379/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, true⟩,[11, 37, 273, 276, 238, 41],⟨areaIndex (2,4,8),false,(551463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[12, 38, 274, 277, 272, 60, 32],⟨areaIndex (7,8,9),true,(106097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[205, 248, 37, 21, 206, 249, 14],⟨areaIndex (4,8,9),false,(212639/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,9, false⟩,[3, 5, 254, 46, 207, 250, 0],⟨areaIndex (4,7,9),false,(322553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[17, 20, 34, 259, 261, 251, 168],⟨areaIndex (3,7,9),true,(108929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[18, 21, 35, 260, 18],⟨areaIndex (4,5,7),false,(304561/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[19, 9, 41, 24, 207, 208],⟨areaIndex (3,4,8),false,(249471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[6, 39, 258, 262, 208, 0],⟨areaIndex (3,4,7),false,(244863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[2, 250, 40, 11, 210, 0],⟨areaIndex (3,4,8),false,(12441/50000)⟩⟩,
   .regular ⟨.polynomial 63,[36, 260],⟨areaIndex (0,2,4),true,(698353/1000000)⟩⟩, .regular ⟨.polynomial 64,[36, 252],⟨areaIndex (1,3,5),true,(351331/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(351331/500000)⟩, ⟨areaIndex (0,2,4),true,(698353/1000000)⟩, ⟨areaIndex (3,4,8),false,(12441/50000)⟩,
   ⟨areaIndex (3,4,7),false,(244863/1000000)⟩, ⟨areaIndex (3,4,8),false,(249471/1000000)⟩, ⟨areaIndex (4,5,7),false,(304561/500000)⟩,
   ⟨areaIndex (3,7,9),true,(108929/1000000)⟩, ⟨areaIndex (4,7,9),false,(322553/1000000)⟩, ⟨areaIndex (4,8,9),false,(212639/500000)⟩,
   ⟨areaIndex (7,8,9),true,(106097/1000000)⟩, ⟨areaIndex (2,4,8),false,(551463/1000000)⟩, ⟨areaIndex (2,3,8),false,(315379/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 65,[284, 44, 20],⟨areaIndex (0,4,9),true,(47543/125000)⟩⟩, .regular ⟨.polynomial 27,[277, 276, 17],⟨areaIndex (1,3,4),true,(42577/125000)⟩⟩,
   .regular ⟨.polynomial 28,[56, 264, 15],⟨areaIndex (2,3,8),true,(337587/1000000)⟩⟩, .regular ⟨.polynomial 30,[265, 20, 12],⟨areaIndex (2,8,9),true,(66917/200000)⟩⟩,
   .regular ⟨.polynomial 31,[261, 17, 257],⟨areaIndex (3,5,7),true,(81283/250000)⟩⟩, .regular ⟨.polynomial 32,[302, 291, 301, 6, 30],⟨areaIndex (0,2,5),true,(27821/250000)⟩⟩,
   .regular ⟨.polynomial 33,[287, 274, 285, 58, 221],⟨areaIndex (1,2,3),true,(126693/1000000)⟩⟩, .regular ⟨.polynomial 35,[0, 265, 5, 275, 219],⟨areaIndex (1,3,9),true,(5681/40000)⟩⟩,
   .regular ⟨.polynomial 36,[1, 3, 284, 279, 252],⟨areaIndex (2,3,7),true,(106783/1000000)⟩⟩, .regular ⟨.polynomial 69,[253, 12, 285, 268, 4],⟨areaIndex (1,3,4),false,(143823/200000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 268, 42, 31, 44],⟨areaIndex (2,3,4),true,(141693/1000000)⟩⟩, .regular ⟨.polynomial 41,[56, 286, 42, 287, 14],⟨areaIndex (0,1,7),true,(184157/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(184157/1000000)⟩, ⟨areaIndex (2,3,4),true,(141693/1000000)⟩, ⟨areaIndex (1,3,4),false,(143823/200000)⟩,
   ⟨areaIndex (2,3,7),true,(106783/1000000)⟩, ⟨areaIndex (1,3,9),true,(5681/40000)⟩, ⟨areaIndex (1,2,3),true,(126693/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(27821/250000)⟩, ⟨areaIndex (3,5,7),true,(81283/250000)⟩, ⟨areaIndex (2,8,9),true,(66917/200000)⟩,
   ⟨areaIndex (2,3,8),true,(337587/1000000)⟩, ⟨areaIndex (1,3,4),true,(42577/125000)⟩, ⟨areaIndex (0,4,9),true,(47543/125000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 10,[299, 41, 296, 9, 14],⟨areaIndex (0,2,8),true,(59009/250000)⟩⟩, .regular ⟨.polynomial 10,[300, 42, 297, 10, 28],⟨areaIndex (3,4,8),true,(118731/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[298, 10, 58, 43, 29],⟨areaIndex (4,8,9),true,(147941/1000000)⟩⟩, .regular ⟨.polynomial 44,[283, 0, 11, 273, 230],⟨areaIndex (3,8,9),true,(2933/20000)⟩⟩,
   .regular ⟨.polynomial 11,[57, 300, 269, 17, 278, 302, 34],⟨areaIndex (2,5,8),true,(81003/500000)⟩⟩, .regular ⟨.polynomial 45,[6, 299, 275, 56, 285, 48, 232],⟨areaIndex (0,3,7),true,(47531/250000)⟩⟩,
   .regular ⟨.polynomial 46,[276, 5, 39, 305, 286, 302, 230],⟨areaIndex (0,8,9),true,(145897/1000000)⟩⟩, .regular ⟨.polynomial 47,[285, 0, 281, 18, 48, 301, 267],⟨areaIndex (4,7,8),true,(55067/500000)⟩⟩,
   .regular ⟨.polynomial 48,[51, 12, 302, 18, 19, 296, 46],⟨areaIndex (4,7,9),true,(31409/200000)⟩⟩, .regular ⟨.polynomial 49,[274, 14, 283, 21, 4, 297, 33],⟨areaIndex (2,5,7),true,(154669/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[280, 302, 43, 298, 290, 297, 234],⟨areaIndex (1,7,9),true,(4097/40000)⟩⟩, .regular ⟨.polynomial 50,[55, 285, 307, 14, 310, 289, 25],⟨areaIndex (0,2,7),true,(187649/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(187649/1000000)⟩, ⟨areaIndex (1,7,9),true,(4097/40000)⟩, ⟨areaIndex (2,5,7),true,(154669/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(31409/200000)⟩, ⟨areaIndex (4,7,8),true,(55067/500000)⟩, ⟨areaIndex (0,8,9),true,(145897/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(47531/250000)⟩, ⟨areaIndex (2,5,8),true,(81003/500000)⟩, ⟨areaIndex (3,8,9),true,(2933/20000)⟩,
   ⟨areaIndex (4,8,9),true,(147941/1000000)⟩, ⟨areaIndex (3,4,8),true,(118731/1000000)⟩, ⟨areaIndex (0,2,8),true,(59009/250000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 51,[25, 277, 310, 286, 18, 4, 48],⟨areaIndex (0,7,8),true,(6287/62500)⟩⟩, .regular ⟨.polynomial 52,[18, 278, 25, 287, 44, 38, 239],⟨areaIndex (1,7,8),true,(51989/500000)⟩⟩,
   .regular ⟨.polynomial 14,[26, 308, 314, 3, 322, 32, 52],⟨areaIndex (5,7,9),true,(37283/250000)⟩⟩, .regular ⟨.polynomial 17,[3, 309, 44],⟨areaIndex (0,2,9),true,(416137/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[315, 312, 14],⟨areaIndex (0,3,4),true,(304731/1000000)⟩⟩, .regular ⟨.polynomial 54,[313, 4, 9],⟨areaIndex (0,4,7),true,(151863/500000)⟩⟩,
   .regular ⟨.polynomial 72,[48, 312, 37],⟨areaIndex (0,4,9),false,(77071/100000)⟩⟩, .regular ⟨.polynomial 73,[315, 12, 16],⟨areaIndex (0,4,9),true,(193419/500000)⟩⟩,
   .regular ⟨.polynomial 55,[23, 294, 45],⟨areaIndex (2,3,8),true,(67783/200000)⟩⟩, .regular ⟨.polynomial 57,[299, 295, 13],⟨areaIndex (2,4,8),true,(148067/500000)⟩⟩,
   .regular ⟨.polynomial 58,[12, 51, 7],⟨areaIndex (2,5,9),true,(439289/1000000)⟩⟩, .regular ⟨.polynomial 19,[49, 15, 288],⟨areaIndex (4,5,7),true,(307353/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(307353/1000000)⟩, ⟨areaIndex (2,5,9),true,(439289/1000000)⟩, ⟨areaIndex (2,4,8),true,(148067/500000)⟩,
   ⟨areaIndex (2,3,8),true,(67783/200000)⟩, ⟨areaIndex (0,4,9),true,(193419/500000)⟩, ⟨areaIndex (0,4,9),false,(77071/100000)⟩,
   ⟨areaIndex (0,4,7),true,(151863/500000)⟩, ⟨areaIndex (0,3,4),true,(304731/1000000)⟩, ⟨areaIndex (0,2,9),true,(416137/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(37283/250000)⟩, ⟨areaIndex (1,7,8),true,(51989/500000)⟩, ⟨areaIndex (0,7,8),true,(6287/62500)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 20,[7],⟨areaIndex (0,1,3),false,(695269/1000000)⟩⟩, .regular ⟨.polynomial 21,[35],⟨areaIndex (0,1,4),false,(82423/125000)⟩⟩,
   .regular ⟨.polynomial 22,[59],⟨areaIndex (2,4,5),false,(424493/500000)⟩⟩, .regular ⟨.polynomial 59,[4],⟨areaIndex (4,5,9),false,(560711/1000000)⟩⟩,
   .support 70 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [43, 58] ⟨areaIndex (0,3,4),false,(519869/1000000)⟩, .support 60 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [37, 51] ⟨areaIndex (2,4,9),true,(77111/500000)⟩,
   .regular ⟨.polynomial 62,[35],⟨areaIndex (1,2,5),true,(126693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[6, 319, 25, 31, 5, 2],⟨areaIndex (0,4,7),false,(534231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[7, 320, 26, 32, 16, 323, 312],⟨areaIndex (2,7,9),true,(136223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[296, 22, 327, 33, 16, 43, 303],⟨areaIndex (3,4,7),true,(155621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[295, 12, 330, 33, 295],⟨areaIndex (0,2,8),false,(492443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[296, 13, 331, 34, 333, 314],⟨areaIndex (4,5,8),true,(104451/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(104451/1000000)⟩, ⟨areaIndex (0,2,8),false,(492443/1000000)⟩, ⟨areaIndex (3,4,7),true,(155621/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(136223/1000000)⟩, ⟨areaIndex (0,4,7),false,(534231/1000000)⟩, ⟨areaIndex (1,2,5),true,(126693/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(77111/500000)⟩, ⟨areaIndex (0,3,4),false,(519869/1000000)⟩, ⟨areaIndex (4,5,9),false,(560711/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(424493/500000)⟩, ⟨areaIndex (0,1,4),false,(82423/125000)⟩, ⟨areaIndex (0,1,3),false,(695269/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[296, 3, 330, 24, 335, 15, 32],⟨areaIndex (3,7,8),true,(70279/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[8, 35, 333, 336, 12, 39],⟨areaIndex (1,3,8),false,(292513/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, true⟩,[9, 36, 334, 337, 300, 262],⟨areaIndex (2,3,8),false,(623087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, true⟩,[10, 37, 335, 338, 300, 40],⟨areaIndex (2,4,8),false,(540817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[11, 38, 336, 339, 334, 58, 31],⟨areaIndex (7,8,9),true,(53653/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[267, 310, 36, 20, 268, 311, 13],⟨areaIndex (4,8,9),false,(41783/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,9, false⟩,[3, 5, 316, 45, 269, 312, 0],⟨areaIndex (4,7,9),false,(316359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[16, 19, 33, 321, 323, 313, 230],⟨areaIndex (3,7,9),true,(109013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[17, 8, 39, 22, 268, 269],⟨areaIndex (3,4,8),false,(247609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[5, 37, 319, 323, 269, 0],⟨areaIndex (3,4,7),false,(243339/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[33, 320],⟨areaIndex (0,2,4),true,(350221/500000)⟩⟩, .regular ⟨.polynomial 64,[33, 312],⟨areaIndex (1,3,5),true,(175957/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(175957/250000)⟩, ⟨areaIndex (0,2,4),true,(350221/500000)⟩, ⟨areaIndex (3,4,7),false,(243339/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(247609/1000000)⟩, ⟨areaIndex (3,7,9),true,(109013/1000000)⟩, ⟨areaIndex (4,7,9),false,(316359/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(41783/100000)⟩, ⟨areaIndex (7,8,9),true,(53653/500000)⟩, ⟨areaIndex (2,4,8),false,(540817/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(623087/1000000)⟩, ⟨areaIndex (1,3,8),false,(292513/500000)⟩, ⟨areaIndex (3,7,8),true,(70279/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 27,[336, 335, 14],⟨areaIndex (1,3,4),true,(341621/1000000)⟩⟩, .regular ⟨.polynomial 28,[52, 323, 12],⟨areaIndex (2,3,8),true,(340341/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[324, 17, 9],⟨areaIndex (2,8,9),true,(336529/1000000)⟩⟩, .regular ⟨.polynomial 31,[320, 14, 316],⟨areaIndex (3,5,7),true,(163279/500000)⟩⟩,
   .regular ⟨.polynomial 32,[361, 350, 360, 5, 26],⟨areaIndex (0,2,5),true,(111907/1000000)⟩⟩, .regular ⟨.polynomial 33,[346, 333, 344, 54, 280],⟨areaIndex (1,2,3),true,(127857/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[0, 324, 5, 334, 278],⟨areaIndex (1,3,9),true,(35671/250000)⟩⟩, .regular ⟨.polynomial 36,[1, 3, 343, 338, 311],⟨areaIndex (2,3,7),true,(107349/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[312, 10, 344, 327, 4],⟨areaIndex (1,3,4),false,(355677/500000)⟩⟩, .regular ⟨.polynomial 38,[10, 327, 40, 27, 38],⟨areaIndex (2,3,4),true,(72749/500000)⟩⟩,
   .regular ⟨.polynomial 41,[52, 345, 40, 346, 12],⟨areaIndex (0,1,7),true,(188741/1000000)⟩⟩, .regular ⟨.polynomial 10,[358, 37, 355, 9, 14],⟨areaIndex (0,2,8),true,(47811/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(47811/200000)⟩, ⟨areaIndex (0,1,7),true,(188741/1000000)⟩, ⟨areaIndex (2,3,4),true,(72749/500000)⟩,
   ⟨areaIndex (1,3,4),false,(355677/500000)⟩, ⟨areaIndex (2,3,7),true,(107349/1000000)⟩, ⟨areaIndex (1,3,9),true,(35671/250000)⟩,
   ⟨areaIndex (1,2,3),true,(127857/1000000)⟩, ⟨areaIndex (0,2,5),true,(111907/1000000)⟩, ⟨areaIndex (3,5,7),true,(163279/500000)⟩,
   ⟨areaIndex (2,8,9),true,(336529/1000000)⟩, ⟨areaIndex (2,3,8),true,(340341/1000000)⟩, ⟨areaIndex (1,3,4),true,(341621/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 10,[359, 38, 356, 10, 25],⟨areaIndex (3,4,8),true,(120201/1000000)⟩⟩, .regular ⟨.polynomial 71,[357, 10, 54, 39, 26],⟨areaIndex (4,8,9),true,(151291/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[342, 0, 11, 332, 289],⟨areaIndex (3,8,9),true,(148259/1000000)⟩⟩, .regular ⟨.polynomial 11,[53, 359, 328, 16, 337, 361, 31],⟨areaIndex (2,5,8),true,(165049/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[6, 358, 334, 52, 344, 46, 291],⟨areaIndex (0,3,7),true,(193559/1000000)⟩⟩, .regular ⟨.polynomial 46,[335, 5, 35, 364, 345, 361, 289],⟨areaIndex (0,8,9),true,(14779/100000)⟩⟩,
   .regular ⟨.polynomial 47,[344, 0, 340, 46, 44, 360, 326],⟨areaIndex (4,7,8),true,(111557/1000000)⟩⟩, .regular ⟨.polynomial 48,[49, 12, 361, 18, 47, 355, 42],⟨areaIndex (4,7,9),true,(15977/100000)⟩⟩,
   .regular ⟨.polynomial 49,[333, 14, 342, 20, 4, 356, 30],⟨areaIndex (2,5,7),true,(9903/62500)⟩⟩, .regular ⟨.polynomial 67,[339, 361, 39, 357, 349, 356, 293],⟨areaIndex (1,7,9),true,(517/5000)⟩⟩,
   .regular ⟨.polynomial 50,[53, 344, 366, 14, 369, 348, 25],⟨areaIndex (0,2,7),true,(23713/125000)⟩⟩, .regular ⟨.polynomial 51,[24, 336, 369, 345, 18, 4, 44],⟨areaIndex (0,7,8),true,(5081/50000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(5081/50000)⟩, ⟨areaIndex (0,2,7),true,(23713/125000)⟩, ⟨areaIndex (1,7,9),true,(517/5000)⟩,
   ⟨areaIndex (2,5,7),true,(9903/62500)⟩, ⟨areaIndex (4,7,9),true,(15977/100000)⟩, ⟨areaIndex (4,7,8),true,(111557/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(14779/100000)⟩, ⟨areaIndex (0,3,7),true,(193559/1000000)⟩, ⟨areaIndex (2,5,8),true,(165049/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(148259/1000000)⟩, ⟨areaIndex (4,8,9),true,(151291/1000000)⟩, ⟨areaIndex (3,4,8),true,(120201/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 52,[18, 337, 24, 346, 41, 35, 298],⟨areaIndex (1,7,8),true,(104911/1000000)⟩⟩, .regular ⟨.polynomial 14,[25, 367, 373, 3, 381, 29, 48],⟨areaIndex (5,7,9),true,(150219/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[335, 57, 298],⟨areaIndex (0,2,3),false,(441423/500000)⟩⟩, .regular ⟨.polynomial 17,[4, 369, 42],⟨areaIndex (0,2,9),true,(418927/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[375, 372, 15],⟨areaIndex (0,3,4),true,(306201/1000000)⟩⟩, .regular ⟨.polynomial 54,[373, 5, 10],⟨areaIndex (0,4,7),true,(306177/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[46, 372, 35],⟨areaIndex (0,4,9),false,(75759/100000)⟩⟩, .regular ⟨.polynomial 73,[375, 13, 17],⟨areaIndex (0,4,9),true,(392081/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[24, 354, 43],⟨areaIndex (2,3,8),true,(340907/1000000)⟩⟩, .regular ⟨.polynomial 57,[359, 355, 14],⟨areaIndex (2,4,8),true,(297557/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[13, 49, 8],⟨areaIndex (2,5,9),true,(44489/100000)⟩⟩, .regular ⟨.polynomial 19,[47, 16, 348],⟨areaIndex (4,5,7),true,(19313/62500)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(19313/62500)⟩, ⟨areaIndex (2,5,9),true,(44489/100000)⟩, ⟨areaIndex (2,4,8),true,(297557/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(340907/1000000)⟩, ⟨areaIndex (0,4,9),true,(392081/1000000)⟩, ⟨areaIndex (0,4,9),false,(75759/100000)⟩,
   ⟨areaIndex (0,4,7),true,(306177/1000000)⟩, ⟨areaIndex (0,3,4),true,(306201/1000000)⟩, ⟨areaIndex (0,2,9),true,(418927/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(441423/500000)⟩, ⟨areaIndex (5,7,9),true,(150219/1000000)⟩, ⟨areaIndex (1,7,8),true,(104911/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 20,[7],⟨areaIndex (0,1,3),false,(693799/1000000)⟩⟩, .regular ⟨.polynomial 21,[36],⟨areaIndex (0,1,4),false,(658379/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[56],⟨areaIndex (2,4,5),false,(422889/500000)⟩⟩, .regular ⟨.polynomial 59,[4],⟨areaIndex (4,5,9),false,(55511/100000)⟩⟩,
   .support 70 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [42, 56] ⟨areaIndex (0,3,4),false,(7958/15625)⟩, .support 60 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [38, 49] ⟨areaIndex (2,4,9),true,(7931/50000)⟩,
   .regular ⟨.polynomial 62,[36],⟨areaIndex (1,2,5),true,(127857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[6, 379, 26, 32, 5, 2],⟨areaIndex (0,4,7),false,(21183/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[7, 380, 27, 33, 16, 383, 372],⟨areaIndex (2,7,9),true,(8543/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[356, 23, 387, 34, 16, 44, 363],⟨areaIndex (3,4,7),true,(78127/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[355, 12, 390, 34, 355],⟨areaIndex (0,2,8),false,(24551/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[356, 13, 391, 35, 393, 374],⟨areaIndex (4,5,8),true,(52301/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(52301/500000)⟩, ⟨areaIndex (0,2,8),false,(24551/50000)⟩, ⟨areaIndex (3,4,7),true,(78127/500000)⟩,
   ⟨areaIndex (2,7,9),true,(8543/62500)⟩, ⟨areaIndex (0,4,7),false,(21183/40000)⟩, ⟨areaIndex (1,2,5),true,(127857/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(7931/50000)⟩, ⟨areaIndex (0,3,4),false,(7958/15625)⟩, ⟨areaIndex (4,5,9),false,(55511/100000)⟩,
   ⟨areaIndex (2,4,5),false,(422889/500000)⟩, ⟨areaIndex (0,1,4),false,(658379/1000000)⟩, ⟨areaIndex (0,1,3),false,(693799/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[356, 3, 390, 25, 395, 15, 33],⟨areaIndex (3,7,8),true,(5657/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[8, 36, 393, 396, 12, 40],⟨areaIndex (1,3,8),false,(577319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, true⟩,[9, 37, 394, 397, 23, 322],⟨areaIndex (2,3,8),false,(154077/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, true⟩,[10, 38, 395, 398, 360, 41],⟨areaIndex (2,4,8),false,(533059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[11, 39, 396, 399, 394, 56, 32],⟨areaIndex (7,8,9),true,(27029/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[327, 370, 37, 20, 328, 371, 13],⟨areaIndex (4,8,9),false,(41163/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,9, false⟩,[3, 5, 376, 46, 329, 372, 0],⟨areaIndex (4,7,9),false,(311243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[16, 19, 34, 381, 383, 373, 290],⟨areaIndex (3,7,9),true,(54537/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[17, 8, 40, 22, 328, 329],⟨areaIndex (3,4,8),false,(123143/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[5, 38, 379, 383, 329, 0],⟨areaIndex (3,4,7),false,(60549/250000)⟩⟩,
   .regular ⟨.polynomial 63,[34, 380],⟨areaIndex (0,2,4),true,(70147/100000)⟩⟩, .regular ⟨.polynomial 64,[34, 372],⟨areaIndex (1,3,5),true,(704761/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(704761/1000000)⟩, ⟨areaIndex (0,2,4),true,(70147/100000)⟩, ⟨areaIndex (3,4,7),false,(60549/250000)⟩,
   ⟨areaIndex (3,4,8),false,(123143/500000)⟩, ⟨areaIndex (3,7,9),true,(54537/500000)⟩, ⟨areaIndex (4,7,9),false,(311243/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(41163/100000)⟩, ⟨areaIndex (7,8,9),true,(27029/250000)⟩, ⟨areaIndex (2,4,8),false,(533059/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(154077/250000)⟩, ⟨areaIndex (1,3,8),false,(577319/1000000)⟩, ⟨areaIndex (3,7,8),true,(5657/40000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 25,[37, 402, 15],⟨areaIndex (0,2,9),true,(6553/15625)⟩⟩, .regular ⟨.polynomial 27,[397, 396, 15],⟨areaIndex (1,3,4),true,(171127/500000)⟩⟩,
   .regular ⟨.polynomial 28,[54, 384, 13],⟨areaIndex (2,3,8),true,(170887/500000)⟩⟩, .regular ⟨.polynomial 30,[385, 18, 10],⟨areaIndex (2,8,9),true,(84451/250000)⟩⟩,
   .regular ⟨.polynomial 31,[381, 15, 377],⟨areaIndex (3,5,7),true,(13097/40000)⟩⟩, .regular ⟨.polynomial 32,[422, 411, 421, 6, 27],⟨areaIndex (0,2,5),true,(112223/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[407, 394, 405, 56, 341],⟨areaIndex (1,2,3),true,(64507/500000)⟩⟩, .regular ⟨.polynomial 35,[0, 385, 5, 395, 339],⟨areaIndex (1,3,9),true,(35807/250000)⟩⟩,
   .regular ⟨.polynomial 36,[1, 3, 404, 399, 372],⟨areaIndex (2,3,7),true,(26961/250000)⟩⟩, .regular ⟨.polynomial 69,[373, 11, 405, 388, 4],⟨areaIndex (1,3,4),false,(706013/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 388, 41, 28, 39],⟨areaIndex (2,3,4),true,(150221/1000000)⟩⟩, .regular ⟨.polynomial 41,[54, 406, 41, 407, 13],⟨areaIndex (0,1,7),true,(191891/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(191891/1000000)⟩, ⟨areaIndex (2,3,4),true,(150221/1000000)⟩, ⟨areaIndex (1,3,4),false,(706013/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(26961/250000)⟩, ⟨areaIndex (1,3,9),true,(35807/250000)⟩, ⟨areaIndex (1,2,3),true,(64507/500000)⟩,
   ⟨areaIndex (0,2,5),true,(112223/1000000)⟩, ⟨areaIndex (3,5,7),true,(13097/40000)⟩, ⟨areaIndex (2,8,9),true,(84451/250000)⟩,
   ⟨areaIndex (2,3,8),true,(170887/500000)⟩, ⟨areaIndex (1,3,4),true,(171127/500000)⟩, ⟨areaIndex (0,2,9),true,(6553/15625)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 10,[419, 38, 416, 9, 15],⟨areaIndex (0,2,8),true,(241417/1000000)⟩⟩, .regular ⟨.polynomial 10,[420, 39, 417, 10, 26],⟨areaIndex (3,4,8),true,(12109/100000)⟩⟩,
   .regular ⟨.polynomial 71,[418, 10, 56, 40, 27],⟨areaIndex (4,8,9),true,(153541/1000000)⟩⟩, .regular ⟨.polynomial 43,[14, 393, 43, 403, 350],⟨areaIndex (0,3,9),true,(7707/31250)⟩⟩,
   .regular ⟨.polynomial 44,[404, 1, 12, 394, 351],⟨areaIndex (3,8,9),true,(14933/100000)⟩⟩, .regular ⟨.polynomial 11,[56, 421, 390, 18, 399, 423, 33],⟨areaIndex (2,5,8),true,(10459/62500)⟩⟩,
   .regular ⟨.polynomial 45,[7, 420, 396, 55, 406, 48, 353],⟨areaIndex (0,3,7),true,(49091/250000)⟩⟩, .regular ⟨.polynomial 46,[397, 6, 37, 426, 407, 423, 351],⟨areaIndex (0,8,9),true,(37461/250000)⟩⟩,
   .regular ⟨.polynomial 47,[406, 0, 402, 48, 46, 422, 388],⟨areaIndex (4,7,8),true,(14091/125000)⟩⟩, .regular ⟨.polynomial 48,[51, 13, 423, 19, 49, 417, 44],⟨areaIndex (4,7,9),true,(4041/25000)⟩⟩,
   .regular ⟨.polynomial 49,[395, 15, 404, 22, 4, 418, 32],⟨areaIndex (2,5,7),true,(161269/1000000)⟩⟩, .regular ⟨.polynomial 67,[401, 423, 41, 419, 411, 418, 355],⟨areaIndex (1,7,9),true,(104737/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(104737/1000000)⟩, ⟨areaIndex (2,5,7),true,(161269/1000000)⟩, ⟨areaIndex (4,7,9),true,(4041/25000)⟩,
   ⟨areaIndex (4,7,8),true,(14091/125000)⟩, ⟨areaIndex (0,8,9),true,(37461/250000)⟩, ⟨areaIndex (0,3,7),true,(49091/250000)⟩,
   ⟨areaIndex (2,5,8),true,(10459/62500)⟩, ⟨areaIndex (3,8,9),true,(14933/100000)⟩, ⟨areaIndex (0,3,9),true,(7707/31250)⟩,
   ⟨areaIndex (4,8,9),true,(153541/1000000)⟩, ⟨areaIndex (3,4,8),true,(12109/100000)⟩, ⟨areaIndex (0,2,8),true,(241417/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 50,[55, 406, 428, 15, 431, 410, 27],⟨areaIndex (0,2,7),true,(38293/200000)⟩⟩, .regular ⟨.polynomial 75,[56, 40, 403, 0, 9, 411, 54],⟨areaIndex (2,3,7),true,(4361/40000)⟩⟩,
   .regular ⟨.polynomial 51,[27, 399, 432, 408, 20, 5, 47],⟨areaIndex (0,7,8),true,(20463/200000)⟩⟩, .regular ⟨.polynomial 52,[20, 400, 27, 409, 44, 38, 361],⟨areaIndex (1,7,8),true,(26357/250000)⟩⟩,
   .regular ⟨.polynomial 14,[28, 430, 436, 4, 444, 32, 51],⟨areaIndex (5,7,9),true,(18901/125000)⟩⟩, .regular ⟨.polynomial 74,[398, 60, 361],⟨areaIndex (0,2,3),false,(27543/31250)⟩⟩,
   .regular ⟨.polynomial 17,[5, 432, 45],⟨areaIndex (0,2,9),true,(421153/1000000)⟩⟩, .regular ⟨.polynomial 18,[438, 435, 17],⟨areaIndex (0,3,4),true,(30709/100000)⟩⟩,
   .regular ⟨.polynomial 54,[436, 5, 11],⟨areaIndex (0,4,7),true,(308043/1000000)⟩⟩, .regular ⟨.polynomial 72,[49, 435, 38],⟨areaIndex (0,4,9),false,(373909/500000)⟩⟩,
   .regular ⟨.polynomial 73,[438, 14, 19],⟨areaIndex (0,4,9),true,(79277/200000)⟩⟩, .regular ⟨.polynomial 55,[9, 417, 46],⟨areaIndex (2,3,8),true,(6869/20000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(6869/20000)⟩, ⟨areaIndex (0,4,9),true,(79277/200000)⟩, ⟨areaIndex (0,4,9),false,(373909/500000)⟩,
   ⟨areaIndex (0,4,7),true,(308043/1000000)⟩, ⟨areaIndex (0,3,4),true,(30709/100000)⟩, ⟨areaIndex (0,2,9),true,(421153/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(27543/31250)⟩, ⟨areaIndex (5,7,9),true,(18901/125000)⟩, ⟨areaIndex (1,7,8),true,(26357/250000)⟩,
   ⟨areaIndex (0,7,8),true,(20463/200000)⟩, ⟨areaIndex (2,3,7),true,(4361/40000)⟩, ⟨areaIndex (0,2,7),true,(38293/200000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 57,[422, 418, 15],⟨areaIndex (2,4,8),true,(37341/125000)⟩⟩, .regular ⟨.polynomial 58,[14, 52, 8],⟨areaIndex (2,5,9),true,(89833/200000)⟩⟩,
   .regular ⟨.polynomial 20,[6],⟨areaIndex (0,1,3),false,(69291/100000)⟩⟩, .regular ⟨.polynomial 21,[37],⟨areaIndex (0,1,4),false,(328873/500000)⟩⟩,
   .regular ⟨.polynomial 22,[58],⟨areaIndex (2,4,5),false,(42069/50000)⟩⟩, .regular ⟨.polynomial 59,[3],⟨areaIndex (4,5,9),false,(110167/200000)⟩⟩,
   .support 70 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [44, 58] ⟨areaIndex (0,3,4),false,(502137/1000000)⟩, .support 60 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [39, 51] ⟨areaIndex (2,4,9),true,(161783/1000000)⟩,
   .regular ⟨.polynomial 62,[37],⟨areaIndex (1,2,5),true,(64507/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[6, 441, 26, 33, 5, 2],⟨areaIndex (0,4,7),false,(526373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[7, 442, 27, 34, 15, 445, 434],⟨areaIndex (2,7,9),true,(137043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[418, 23, 449, 35, 15, 45, 425],⟨areaIndex (3,4,7),true,(78433/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(78433/500000)⟩, ⟨areaIndex (2,7,9),true,(137043/1000000)⟩, ⟨areaIndex (0,4,7),false,(526373/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(64507/500000)⟩, ⟨areaIndex (2,4,9),true,(161783/1000000)⟩, ⟨areaIndex (0,3,4),false,(502137/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(110167/200000)⟩, ⟨areaIndex (2,4,5),false,(42069/50000)⟩, ⟨areaIndex (0,1,4),false,(328873/500000)⟩,
   ⟨areaIndex (0,1,3),false,(69291/100000)⟩, ⟨areaIndex (2,5,9),true,(89833/200000)⟩, ⟨areaIndex (2,4,8),true,(37341/125000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[417, 434, 15, 23, 32, 436, 426],⟨areaIndex (3,7,9),true,(54603/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[418, 12, 453, 36, 418],⟨areaIndex (0,2,8),false,(489849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[419, 13, 454, 37, 456, 437],⟨areaIndex (4,5,8),true,(4189/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[419, 4, 453, 26, 458, 15, 34],⟨areaIndex (3,7,8),true,(142203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[9, 38, 456, 459, 13, 42],⟨areaIndex (1,3,8),false,(286047/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, true⟩,[10, 39, 457, 460, 23, 385],⟨areaIndex (2,3,8),false,(305787/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, true⟩,[11, 40, 458, 461, 423, 43],⟨areaIndex (2,4,8),false,(131801/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[12, 41, 459, 462, 457, 6, 33],⟨areaIndex (7,8,9),true,(54357/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[390, 433, 38, 20, 391, 434, 14],⟨areaIndex (4,8,9),false,(203471/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,9, false⟩,[3, 5, 439, 31, 392, 435, 0],⟨areaIndex (4,7,9),false,(307447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[17, 7, 40, 21, 390, 391],⟨areaIndex (3,4,8),false,(245139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[4, 38, 441, 445, 391, 0],⟨areaIndex (3,4,7),false,(48257/200000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(48257/200000)⟩, ⟨areaIndex (3,4,8),false,(245139/1000000)⟩, ⟨areaIndex (4,7,9),false,(307447/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(203471/500000)⟩, ⟨areaIndex (7,8,9),true,(54357/500000)⟩, ⟨areaIndex (2,4,8),false,(131801/250000)⟩,
   ⟨areaIndex (2,3,8),false,(305787/500000)⟩, ⟨areaIndex (1,3,8),false,(286047/500000)⟩, ⟨areaIndex (3,7,8),true,(142203/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(4189/40000)⟩, ⟨areaIndex (0,2,8),false,(489849/1000000)⟩, ⟨areaIndex (3,7,9),true,(54603/500000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 63,[33, 442],⟨areaIndex (0,2,4),true,(140433/200000)⟩⟩, .regular ⟨.polynomial 64,[33, 434],⟨areaIndex (1,3,5),true,(352639/500000)⟩⟩,
   .regular ⟨.polynomial 25,[37, 464, 15],⟨areaIndex (0,2,9),true,(105377/250000)⟩⟩, .regular ⟨.polynomial 27,[459, 458, 15],⟨areaIndex (1,3,4),true,(171433/500000)⟩⟩,
   .regular ⟨.polynomial 28,[38, 446, 12],⟨areaIndex (2,3,8),true,(86057/250000)⟩⟩, .regular ⟨.polynomial 30,[447, 18, 9],⟨areaIndex (2,8,9),true,(338757/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[483, 472, 482, 5, 26],⟨areaIndex (0,2,5),true,(112429/1000000)⟩⟩, .regular ⟨.polynomial 33,[468, 455, 466, 56, 402],⟨areaIndex (1,2,3),true,(130449/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[0, 446, 4, 456, 400],⟨areaIndex (1,3,9),true,(2877/20000)⟩⟩, .regular ⟨.polynomial 38,[8, 447, 37, 25, 35],⟨areaIndex (2,3,4),true,(76879/500000)⟩⟩,
   .regular ⟨.polynomial 41,[51, 465, 37, 466, 10],⟨areaIndex (0,1,7),true,(12151/62500)⟩⟩, .regular ⟨.polynomial 10,[478, 34, 475, 6, 12],⟨areaIndex (0,2,8),true,(121961/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(121961/500000)⟩, ⟨areaIndex (0,1,7),true,(12151/62500)⟩, ⟨areaIndex (2,3,4),true,(76879/500000)⟩,
   ⟨areaIndex (1,3,9),true,(2877/20000)⟩, ⟨areaIndex (1,2,3),true,(130449/1000000)⟩, ⟨areaIndex (0,2,5),true,(112429/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(338757/1000000)⟩, ⟨areaIndex (2,3,8),true,(86057/250000)⟩, ⟨areaIndex (1,3,4),true,(171433/500000)⟩,
   ⟨areaIndex (0,2,9),true,(105377/250000)⟩, ⟨areaIndex (1,3,5),true,(352639/500000)⟩, ⟨areaIndex (0,2,4),true,(140433/200000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 10,[479, 35, 476, 7, 22],⟨areaIndex (3,4,8),true,(30517/250000)⟩⟩, .regular ⟨.polynomial 71,[477, 7, 53, 36, 23],⟨areaIndex (4,8,9),true,(77847/500000)⟩⟩,
   .regular ⟨.polynomial 43,[11, 452, 39, 462, 409],⟨areaIndex (0,3,9),true,(9943/40000)⟩⟩, .regular ⟨.polynomial 44,[463, 1, 9, 453, 410],⟨areaIndex (3,8,9),true,(75137/500000)⟩⟩,
   .regular ⟨.polynomial 11,[53, 480, 449, 15, 458, 482, 30],⟨areaIndex (2,5,8),true,(168983/1000000)⟩⟩, .regular ⟨.polynomial 45,[7, 479, 455, 52, 465, 44, 412],⟨areaIndex (0,3,7),true,(198541/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[456, 6, 34, 485, 466, 482, 410],⟨areaIndex (0,8,9),true,(151567/1000000)⟩⟩, .regular ⟨.polynomial 47,[465, 0, 461, 44, 42, 481, 447],⟨areaIndex (4,7,8),true,(56847/500000)⟩⟩,
   .regular ⟨.polynomial 48,[47, 11, 482, 16, 45, 476, 41],⟨areaIndex (4,7,9),true,(16317/100000)⟩⟩, .regular ⟨.polynomial 49,[454, 13, 463, 19, 4, 477, 28],⟨areaIndex (2,5,7),true,(81663/500000)⟩⟩,
   .regular ⟨.polynomial 50,[50, 464, 486, 56, 489, 468, 23],⟨areaIndex (0,2,7),true,(96573/500000)⟩⟩, .regular ⟨.polynomial 75,[51, 36, 461, 0, 8, 469, 49],⟨areaIndex (2,3,7),true,(111209/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(111209/1000000)⟩, ⟨areaIndex (0,2,7),true,(96573/500000)⟩, ⟨areaIndex (2,5,7),true,(81663/500000)⟩,
   ⟨areaIndex (4,7,9),true,(16317/100000)⟩, ⟨areaIndex (4,7,8),true,(56847/500000)⟩, ⟨areaIndex (0,8,9),true,(151567/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(198541/1000000)⟩, ⟨areaIndex (2,5,8),true,(168983/1000000)⟩, ⟨areaIndex (3,8,9),true,(75137/500000)⟩,
   ⟨areaIndex (0,3,9),true,(9943/40000)⟩, ⟨areaIndex (4,8,9),true,(77847/500000)⟩, ⟨areaIndex (3,4,8),true,(30517/250000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 51,[23, 457, 490, 466, 17, 4, 43],⟨areaIndex (0,7,8),true,(25771/250000)⟩⟩, .regular ⟨.polynomial 52,[17, 458, 23, 467, 40, 33, 419],⟨areaIndex (1,7,8),true,(105919/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[3, 488, 39],⟨areaIndex (0,2,9),true,(423189/1000000)⟩⟩, .regular ⟨.polynomial 18,[494, 491, 14],⟨areaIndex (0,3,4),true,(77017/250000)⟩⟩,
   .regular ⟨.polynomial 54,[492, 3, 8],⟨areaIndex (0,4,7),true,(154889/500000)⟩⟩, .regular ⟨.polynomial 72,[43, 491, 31],⟨areaIndex (0,4,9),false,(37041/50000)⟩⟩,
   .regular ⟨.polynomial 73,[494, 11, 16],⟨areaIndex (0,4,9),true,(400261/1000000)⟩⟩, .regular ⟨.polynomial 55,[7, 473, 39],⟨areaIndex (2,3,8),true,(86603/250000)⟩⟩,
   .regular ⟨.polynomial 57,[478, 474, 12],⟨areaIndex (2,4,8),true,(149847/500000)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (0,1,3),false,(172983/250000)⟩⟩,
   .regular ⟨.polynomial 21,[30],⟨areaIndex (0,1,4),false,(328567/500000)⟩⟩, .regular ⟨.polynomial 22,[51],⟨areaIndex (2,4,5),false,(838217/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(838217/1000000)⟩, ⟨areaIndex (0,1,4),false,(328567/500000)⟩, ⟨areaIndex (0,1,3),false,(172983/250000)⟩,
   ⟨areaIndex (2,4,8),true,(149847/500000)⟩, ⟨areaIndex (2,3,8),true,(86603/250000)⟩, ⟨areaIndex (0,4,9),true,(400261/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(37041/50000)⟩, ⟨areaIndex (0,4,7),true,(154889/500000)⟩, ⟨areaIndex (0,3,4),true,(77017/250000)⟩,
   ⟨areaIndex (0,2,9),true,(423189/1000000)⟩, ⟨areaIndex (1,7,8),true,(105919/1000000)⟩, ⟨areaIndex (0,7,8),true,(25771/250000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.support 70 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [36, 50] ⟨areaIndex (0,3,4),false,(497023/1000000)⟩, .support 60 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [31, 42] ⟨areaIndex (2,4,9),true,(82089/500000)⟩,
   .regular ⟨.polynomial 62,[30],⟨areaIndex (1,2,5),true,(130449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[5, 495, 21, 28, 4, 2],⟨areaIndex (0,4,7),false,(32739/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[6, 496, 22, 29, 13, 499, 488],⟨areaIndex (2,7,9),true,(137379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[470, 487, 12, 18, 26, 489, 479],⟨areaIndex (3,7,9),true,(27353/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[471, 9, 506, 30, 471],⟨areaIndex (0,2,8),false,(488883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[472, 10, 507, 31, 509, 490],⟨areaIndex (4,5,8),true,(104827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[472, 3, 506, 21, 511, 12, 28],⟨areaIndex (3,7,8),true,(143001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, true⟩,[8, 32, 509, 512, 474, 35],⟨areaIndex (2,4,8),false,(32681/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[9, 33, 510, 513, 508, 4, 25],⟨areaIndex (7,8,9),true,(273/2500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[11, 3, 30, 14, 439, 440],⟨areaIndex (3,4,8),false,(244311/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(244311/1000000)⟩, ⟨areaIndex (7,8,9),true,(273/2500)⟩, ⟨areaIndex (2,4,8),false,(32681/62500)⟩,
   ⟨areaIndex (3,7,8),true,(143001/1000000)⟩, ⟨areaIndex (4,5,8),true,(104827/1000000)⟩, ⟨areaIndex (0,2,8),false,(488883/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(27353/250000)⟩, ⟨areaIndex (2,7,9),true,(137379/1000000)⟩, ⟨areaIndex (0,4,7),false,(32739/62500)⟩,
   ⟨areaIndex (1,2,5),true,(130449/1000000)⟩, ⟨areaIndex (2,4,9),true,(82089/500000)⟩, ⟨areaIndex (0,3,4),false,(497023/1000000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[2, 28, 490, 494, 440, 0],⟨areaIndex (3,4,7),false,(48121/200000)⟩⟩, .regular ⟨.polynomial 63,[24, 491],⟨areaIndex (0,2,4),true,(351467/500000)⟩⟩,
   .regular ⟨.polynomial 64,[24, 483],⟨areaIndex (1,3,5),true,(705769/1000000)⟩⟩, .regular ⟨.polynomial 25,[28, 513, 10],⟨areaIndex (0,2,9),true,(16941/40000)⟩⟩,
   .regular ⟨.polynomial 28,[28, 494, 7],⟨areaIndex (2,3,8),true,(34721/100000)⟩⟩, .regular ⟨.polynomial 30,[495, 12, 6],⟨areaIndex (2,8,9),true,(339579/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[515, 502, 513, 44, 449],⟨areaIndex (1,2,3),true,(32881/250000)⟩⟩, .regular ⟨.polynomial 38,[5, 493, 27, 17, 25],⟨areaIndex (2,3,4),true,(39129/250000)⟩⟩,
   .regular ⟨.polynomial 41,[38, 511, 27, 512, 7],⟨areaIndex (0,1,7),true,(98239/500000)⟩⟩, .regular ⟨.polynomial 10,[524, 24, 521, 4, 9],⟨areaIndex (0,2,8),true,(246251/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[525, 25, 522, 5, 15],⟨areaIndex (3,4,8),true,(6153/50000)⟩⟩, .regular ⟨.polynomial 71,[523, 5, 40, 26, 16],⟨areaIndex (4,8,9),true,(157511/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(157511/1000000)⟩, ⟨areaIndex (3,4,8),true,(6153/50000)⟩, ⟨areaIndex (0,2,8),true,(246251/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(98239/500000)⟩, ⟨areaIndex (2,3,4),true,(39129/250000)⟩, ⟨areaIndex (1,2,3),true,(32881/250000)⟩,
   ⟨areaIndex (2,8,9),true,(339579/1000000)⟩, ⟨areaIndex (2,3,8),true,(34721/100000)⟩, ⟨areaIndex (0,2,9),true,(16941/40000)⟩,
   ⟨areaIndex (1,3,5),true,(705769/1000000)⟩, ⟨areaIndex (0,2,4),true,(351467/500000)⟩, ⟨areaIndex (3,4,7),false,(48121/200000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 43,[8, 498, 29, 508, 455],⟨areaIndex (0,3,9),true,(125183/500000)⟩⟩, .regular ⟨.polynomial 44,[509, 1, 7, 499, 456],⟨areaIndex (3,8,9),true,(37769/250000)⟩⟩,
   .regular ⟨.polynomial 11,[40, 526, 495, 12, 504, 528, 22],⟨areaIndex (2,5,8),true,(170307/1000000)⟩⟩, .regular ⟨.polynomial 45,[7, 525, 501, 40, 511, 34, 458],⟨areaIndex (0,3,7),true,(100209/500000)⟩⟩,
   .regular ⟨.polynomial 46,[502, 6, 26, 531, 512, 528, 456],⟨areaIndex (0,8,9),true,(76501/500000)⟩⟩, .regular ⟨.polynomial 47,[511, 0, 507, 34, 32, 527, 493],⟨areaIndex (4,7,8),true,(114537/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[38, 508, 530, 42, 533, 512, 18],⟨areaIndex (0,2,7),true,(48751/250000)⟩⟩, .regular ⟨.polynomial 75,[39, 26, 505, 0, 6, 513, 37],⟨areaIndex (2,3,7),true,(56519/500000)⟩⟩,
   .regular ⟨.polynomial 52,[13, 501, 17, 510, 29, 23, 462],⟨areaIndex (1,7,8),true,(106419/1000000)⟩⟩, .regular ⟨.polynomial 17,[2, 531, 28],⟨areaIndex (0,2,9),true,(425383/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[537, 534, 11],⟨areaIndex (0,3,4),true,(15453/50000)⟩⟩, .regular ⟨.polynomial 73,[535, 6, 11],⟨areaIndex (0,4,9),true,(403513/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(403513/1000000)⟩, ⟨areaIndex (0,3,4),true,(15453/50000)⟩, ⟨areaIndex (0,2,9),true,(425383/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(106419/1000000)⟩, ⟨areaIndex (2,3,7),true,(56519/500000)⟩, ⟨areaIndex (0,2,7),true,(48751/250000)⟩,
   ⟨areaIndex (4,7,8),true,(114537/1000000)⟩, ⟨areaIndex (0,8,9),true,(76501/500000)⟩, ⟨areaIndex (0,3,7),true,(100209/500000)⟩,
   ⟨areaIndex (2,5,8),true,(170307/1000000)⟩, ⟨areaIndex (3,8,9),true,(37769/250000)⟩, ⟨areaIndex (0,3,9),true,(125183/500000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 55,[4, 514, 27],⟨areaIndex (2,3,8),true,(349039/1000000)⟩⟩, .regular ⟨.polynomial 57,[519, 515, 7],⟨areaIndex (2,4,8),true,(300537/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (0,1,3),false,(34547/50000)⟩⟩, .regular ⟨.polynomial 22,[37],⟨areaIndex (2,4,5),false,(417911/500000)⟩⟩,
   .support 70 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [27, 36] ⟨areaIndex (0,3,4),false,(493091/1000000)⟩, .support 60 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [23, 31] ⟨areaIndex (2,4,9),true,(83003/500000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[3, 534, 14, 21, 8, 537, 526],⟨areaIndex (2,7,9),true,(68869/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[508, 5, 543, 21, 545, 526],⟨areaIndex (4,5,8),true,(26229/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[508, 1, 542, 13, 547, 7, 18],⟨areaIndex (3,7,8),true,(143733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, true⟩,[4, 22, 545, 548, 510, 25],⟨areaIndex (2,4,8),false,(129879/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[6, 2, 19, 8, 474, 475],⟨areaIndex (3,4,8),false,(4873/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[1, 17, 525, 529, 475, 0],⟨areaIndex (3,4,7),false,(240061/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(240061/1000000)⟩, ⟨areaIndex (3,4,8),false,(4873/20000)⟩, ⟨areaIndex (2,4,8),false,(129879/250000)⟩,
   ⟨areaIndex (3,7,8),true,(143733/1000000)⟩, ⟨areaIndex (4,5,8),true,(26229/250000)⟩, ⟨areaIndex (2,7,9),true,(68869/500000)⟩,
   ⟨areaIndex (2,4,9),true,(83003/500000)⟩, ⟨areaIndex (0,3,4),false,(493091/1000000)⟩, ⟨areaIndex (2,4,5),false,(417911/500000)⟩,
   ⟨areaIndex (0,1,3),false,(34547/50000)⟩, ⟨areaIndex (2,4,8),true,(300537/1000000)⟩, ⟨areaIndex (2,3,8),true,(349039/1000000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 64,[15, 517],⟨areaIndex (1,3,5),true,(706269/1000000)⟩⟩, .regular ⟨.polynomial 25,[18, 547, 6],⟨areaIndex (0,2,9),true,(212871/500000)⟩⟩,
   .regular ⟨.polynomial 28,[18, 528, 5],⟨areaIndex (2,3,8),true,(349771/1000000)⟩⟩, .regular ⟨.polynomial 31,[524, 6, 520],⟨areaIndex (3,5,7),true,(329733/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[8, 22, 521],⟨areaIndex (4,5,7),true,(312453/1000000)⟩⟩, .regular ⟨.polynomial 42,[545, 0, 544, 1, 5],⟨areaIndex (1,5,7),true,(248783/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[557, 16, 554, 3, 7],⟨areaIndex (0,2,8),true,(248219/1000000)⟩⟩, .regular ⟨.polynomial 43,[5, 529, 19, 539, 486],⟨areaIndex (0,3,9),true,(63007/250000)⟩⟩,
   .regular ⟨.polynomial 46,[530, 1, 14, 559, 540, 556, 484],⟨areaIndex (0,8,9),true,(38539/250000)⟩⟩, .regular ⟨.polynomial 47,[539, 0, 535, 21, 19, 555, 521],⟨areaIndex (4,7,8),true,(57621/500000)⟩⟩,
   .regular ⟨.polynomial 57,[540, 536, 0],⟨areaIndex (2,4,8),true,(150621/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(150621/500000)⟩, ⟨areaIndex (4,7,8),true,(57621/500000)⟩, ⟨areaIndex (0,8,9),true,(38539/250000)⟩,
   ⟨areaIndex (0,3,9),true,(63007/250000)⟩, ⟨areaIndex (0,2,8),true,(248219/1000000)⟩, ⟨areaIndex (1,5,7),true,(248783/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(312453/1000000)⟩, ⟨areaIndex (3,5,7),true,(329733/1000000)⟩, ⟨areaIndex (2,3,8),true,(349771/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(212871/500000)⟩, ⟨areaIndex (1,3,5),true,(706269/1000000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(248219/1000000)⟩, ⟨areaIndex (0,3,9),true,(63007/250000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(706269/1000000)⟩, ⟨areaIndex (1,5,7),true,(248783/1000000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,4,8),true,(150621/500000)⟩]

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
  have hsub : exported.all (state42.contains) = true := by decide +kernel
  intro e he
  exact hb43 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmppppmStage1
