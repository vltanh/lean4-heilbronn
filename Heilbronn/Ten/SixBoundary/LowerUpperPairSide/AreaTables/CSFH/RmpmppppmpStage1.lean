module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmppppmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmppppmpStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(721/1000)), ((21139/200000),(589857/1000000)), ((432681/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((432681/1000000),(881577/1000000)), ((417863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((58091/200000),(788577/1000000)), ((119863/1000000),(608693/1000000)), ((21133/200000),(290081/500000)), ((323479/1000000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(163631/250000))]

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
   Bracket.fact (0,7,9) true, Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (2,4,8) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(212629774711/250000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,4),false,(567319/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (0,3,4),false,(376009645269/500000000000)⟩, ⟨areaIndex (0,2,9),false,(173059274461/250000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(442486661/500000000)⟩, ⟨areaIndex (0,1,9),false,(35698690959/50000000000)⟩,
   ⟨areaIndex (0,1,3),false,(415356701/500000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (212629774711/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (567319/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (376009645269/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (173059274461/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (35698690959/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation28 : Relation := .fan (1,3,8) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,3,8) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,5,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (2,8,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (3,5,7) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨9,2,3,4,8⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 0 7 2 3 4 9

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 0 8 2 3 4 9

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 0 9 2 4 7 8

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 1 3 0 4 7 9

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 1 3 2 5 7 8

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 2 7 0 3 4 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 7 8 0 2 4 5

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 7 8 1 2 3 5

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (0,1,4,8)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (0,2,4,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (0,4,7,8)

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (2,3,7,8)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (2,4,5,7)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (2,4,7,8)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (2,5,7,9)

def clause60 : Clause := [(relation60.index facts true).getD []]

def terms61 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms62 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms63 : SignedPoly := [((-1),[(2,4,8),(2,8,9)]), ((-1023/1000),[(2,4,8)]), ((1023/1000),[(4,8,9)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 3) (d := 9) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms64 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms65 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause65 : Clause := [(terms65.index facts).getD []]

theorem clause65_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause65).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms65 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms65,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms66 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause66 : Clause := [(terms66.index facts).getD []]

theorem clause66_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause66).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms66 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms66,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation67 : Relation := .fan (0,4,9) 8

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 1 7 2 3 4 9

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .affine (0,2,4,9)

def clause70 : Clause := [(relation70.index facts true).getD []]

def terms71 : SignedPoly := [((-1),[(0,3,4),(0,4,7)]), ((-1023/1000),[(0,3,4)]), ((1023/1000),[(3,4,7)])]

def clause71 : Clause := [(terms71.index facts).getD []]

theorem clause71_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause71).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms71 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 3) (c := 9) (d := 7) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms71,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation72 : Relation := .plucker ⟨8,0,2,4,9⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (0,4,7,9)

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .affine (0,4,8,9)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .fan (0,1,4) 8

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (0,2,3,4)

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 2 7 0 3 4 9

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .fan (4,5,7) 8

def clause78 : Clause := [(relation78.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78]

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
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   clause61_holds S hbox hs,
   clause62_holds S hs,
   clause63_holds S hs,
   clause64_holds S hs,
   clause65_holds S hs,
   clause66_holds S hs,
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   clause71_holds S hs,
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 49, 23],⟨areaIndex (0,4,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 43, 23],⟨areaIndex (0,2,8),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[8, 50, 44],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 2,[4, 26, 24],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[56, 46, 55, 49, 8],⟨areaIndex (0,2,8),true,(15041/125000)⟩⟩, .regular ⟨.polynomial 4,[61, 29, 55, 44, 11],⟨areaIndex (1,2,5),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 5,[57, 25, 1, 29, 3],⟨areaIndex (0,2,7),true,(108877/1000000)⟩⟩, .regular ⟨.polynomial 6,[31, 26, 30, 27, 4],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[36, 23, 33, 24, 10],⟨areaIndex (3,5,9),true,(32253/250000)⟩⟩, .regular ⟨.polynomial 8,[53, 31, 51, 33, 15],⟨areaIndex (4,5,8),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 9,[64, 38, 56, 4, 13],⟨areaIndex (0,2,5),true,(11763/125000)⟩⟩, .regular ⟨.polynomial 10,[56, 33, 53, 37, 9],⟨areaIndex (3,4,8),true,(101837/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(101837/1000000)⟩, ⟨areaIndex (0,2,5),true,(11763/125000)⟩, ⟨areaIndex (4,5,8),true,(25661/250000)⟩,
   ⟨areaIndex (3,5,9),true,(32253/250000)⟩, ⟨areaIndex (2,5,7),true,(105223/1000000)⟩, ⟨areaIndex (0,2,7),true,(108877/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(25661/250000)⟩, ⟨areaIndex (0,2,8),true,(15041/125000)⟩, ⟨areaIndex (4,5,7),false,(695577/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (0,2,8),false,(509577/1000000)⟩, ⟨areaIndex (0,4,7),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[4, 54, 22, 63, 31, 56, 11],⟨areaIndex (2,5,8),true,(119291/1000000)⟩⟩, .regular ⟨.polynomial 12,[41, 53, 4, 6, 38, 54, 13],⟨areaIndex (0,3,7),true,(102569/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[65, 24, 36, 55, 56, 6, 10],⟨areaIndex (0,2,8),true,(901/6250)⟩⟩, .regular ⟨.polynomial 14,[50, 55, 61, 45, 69, 28, 24],⟨areaIndex (5,7,9),true,(5967/50000)⟩⟩,
   .regular ⟨.polynomial 15,[45, 56, 63, 34, 67, 29, 23],⟨areaIndex (4,7,9),true,(22939/200000)⟩⟩, .regular ⟨.polynomial 16,[70, 3, 51],⟨areaIndex (0,1,3),true,(288569/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 58, 36],⟨areaIndex (0,2,9),true,(294877/1000000)⟩⟩, .regular ⟨.polynomial 18,[64, 61, 7],⟨areaIndex (0,3,4),true,(287837/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[10, 31, 30],⟨areaIndex (4,5,7),true,(72161/250000)⟩⟩, .regular ⟨.polynomial 20,[1],⟨areaIndex (0,1,3),false,(712163/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (0,3,4),false,(711431/1000000)⟩⟩, .regular ⟨.polynomial 21,[59],⟨areaIndex (0,1,4),false,(721/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(721/1000)⟩, ⟨areaIndex (0,3,4),false,(711431/1000000)⟩, ⟨areaIndex (0,1,3),false,(712163/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(72161/250000)⟩, ⟨areaIndex (0,3,4),true,(287837/1000000)⟩, ⟨areaIndex (0,2,9),true,(294877/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(288569/1000000)⟩, ⟨areaIndex (4,7,9),true,(22939/200000)⟩, ⟨areaIndex (5,7,9),true,(5967/50000)⟩,
   ⟨areaIndex (0,2,8),true,(901/6250)⟩, ⟨areaIndex (0,3,7),true,(102569/1000000)⟩, ⟨areaIndex (2,5,8),true,(119291/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 21,[79],⟨areaIndex (1,3,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 22,[49],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 23,[42],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 23,[55],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 24,[52],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[7, 63, 15, 82, 5, 6],⟨areaIndex (0,4,7),false,(625597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[8, 64, 16, 83, 11, 67, 55],⟨areaIndex (2,7,9),true,(59681/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[39, 61, 71, 84, 11, 67, 46],⟨areaIndex (3,4,7),true,(71303/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[38, 54, 74, 17, 37, 6],⟨areaIndex (2,8,9),false,(139013/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[39, 55, 75, 18, 13, 62],⟨areaIndex (3,4,8),true,(51793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[39, 3, 74, 27, 79, 60, 46],⟨areaIndex (3,7,8),true,(29497/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[12, 1, 77, 80, 13, 10],⟨areaIndex (1,3,8),false,(625463/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(625463/1000000)⟩, ⟨areaIndex (3,7,8),true,(29497/250000)⟩, ⟨areaIndex (3,4,8),true,(51793/500000)⟩,
   ⟨areaIndex (2,8,9),false,(139013/250000)⟩, ⟨areaIndex (3,4,7),true,(71303/500000)⟩, ⟨areaIndex (2,7,9),true,(59681/500000)⟩,
   ⟨areaIndex (0,4,7),false,(625597/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (1,3,4),false,(721/1000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,3, true⟩,[13, 2, 78, 81, 43, 7],⟨areaIndex (2,3,8),false,(693603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, true⟩,[14, 3, 79, 82, 43, 66],⟨areaIndex (2,4,8),false,(635613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[15, 4, 80, 83, 78, 51, 21],⟨areaIndex (7,8,9),true,(23959/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[3, 4, 70, 73, 76, 64, 56],⟨areaIndex (2,7,9),true,(7541/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[3, 5, 59, 67, 68, 27],⟨areaIndex (2,5,7),true,(13631/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[42, 20, 0, 64, 66, 56, 32],⟨areaIndex (3,7,9),true,(96799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[43, 21, 1, 65, 43],⟨areaIndex (4,5,7),false,(679529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[44, 33, 30, 65, 14, 15],⟨areaIndex (3,4,8),false,(132297/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[6, 55, 63, 67, 95, 29],⟨areaIndex (0,2,7),true,(24527/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[7, 56, 64, 68, 69, 32],⟨areaIndex (2,5,7),true,(118997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[8, 57, 65, 69, 17, 2],⟨areaIndex (3,4,7),false,(25517/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 57, 58, 37, 98, 36, 2],⟨areaIndex (0,2,8),true,(36103/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(36103/200000)⟩, ⟨areaIndex (3,4,7),false,(25517/100000)⟩, ⟨areaIndex (2,5,7),true,(118997/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(24527/200000)⟩, ⟨areaIndex (3,4,8),false,(132297/500000)⟩, ⟨areaIndex (4,5,7),false,(679529/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(96799/1000000)⟩, ⟨areaIndex (2,5,7),true,(13631/125000)⟩, ⟨areaIndex (2,7,9),true,(7541/62500)⟩,
   ⟨areaIndex (7,8,9),true,(23959/250000)⟩, ⟨areaIndex (2,4,8),false,(635613/1000000)⟩, ⟨areaIndex (2,3,8),false,(693603/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[5, 58, 59, 38, 20, 1],⟨areaIndex (3,4,8),false,(64111/250000)⟩⟩, .regular ⟨.polynomial 1,[55, 1, 91],⟨areaIndex (2,4,8),false,(304031/500000)⟩⟩,
   .regular ⟨.polynomial 25,[5, 90, 10],⟨areaIndex (0,2,9),true,(336291/1000000)⟩⟩, .regular ⟨.polynomial 26,[96, 93, 17],⟨areaIndex (0,3,4),true,(144793/500000)⟩⟩,
   .regular ⟨.polynomial 27,[86, 85, 20],⟨areaIndex (1,3,4),true,(164303/500000)⟩⟩, .regular ⟨.polynomial 28,[87, 84, 18],⟨areaIndex (1,3,8),true,(75997/250000)⟩⟩,
   .regular ⟨.polynomial 29,[81, 73, 19],⟨areaIndex (2,3,8),true,(75997/250000)⟩⟩, .regular ⟨.polynomial 30,[9, 15, 39],⟨areaIndex (2,5,9),true,(358993/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[75, 16, 17],⟨areaIndex (2,8,9),true,(77373/250000)⟩⟩, .regular ⟨.polynomial 32,[71, 22, 67],⟨areaIndex (3,5,7),true,(75997/250000)⟩⟩,
   .regular ⟨.polynomial 33,[114, 102, 112, 109, 34],⟨areaIndex (0,2,5),true,(101513/1000000)⟩⟩, .regular ⟨.polynomial 4,[115, 83, 0, 98, 65],⟨areaIndex (1,2,5),true,(52669/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(52669/500000)⟩, ⟨areaIndex (0,2,5),true,(101513/1000000)⟩, ⟨areaIndex (3,5,7),true,(75997/250000)⟩,
   ⟨areaIndex (2,8,9),true,(77373/250000)⟩, ⟨areaIndex (2,5,9),true,(358993/1000000)⟩, ⟨areaIndex (2,3,8),true,(75997/250000)⟩,
   ⟨areaIndex (1,3,8),true,(75997/250000)⟩, ⟨areaIndex (1,3,4),true,(164303/500000)⟩, ⟨areaIndex (0,3,4),true,(144793/500000)⟩,
   ⟨areaIndex (0,2,9),true,(336291/1000000)⟩, ⟨areaIndex (2,4,8),false,(304031/500000)⟩, ⟨areaIndex (3,4,8),false,(64111/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 5,[111, 79, 12, 83, 10],⟨areaIndex (0,2,7),true,(16719/125000)⟩⟩, .regular ⟨.polynomial 34,[100, 86, 98, 90, 35],⟨areaIndex (1,2,3),true,(24157/200000)⟩⟩,
   .regular ⟨.polynomial 35,[91, 6, 87, 86, 35],⟨areaIndex (2,4,9),true,(7377/62500)⟩⟩, .regular ⟨.polynomial 6,[87, 82, 86, 50, 13],⟨areaIndex (2,5,7),true,(31097/250000)⟩⟩,
   .regular ⟨.polynomial 36,[2, 79, 11, 89, 35],⟨areaIndex (1,3,9),true,(136579/1000000)⟩⟩, .regular ⟨.polynomial 37,[3, 7, 99, 93, 68],⟨areaIndex (2,3,7),true,(12783/125000)⟩⟩,
   .regular ⟨.polynomial 7,[94, 81, 91, 82, 37],⟨areaIndex (3,5,9),true,(119593/500000)⟩⟩, .regular ⟨.polynomial 38,[15, 89, 109, 96, 73],⟨areaIndex (3,4,8),true,(5207/50000)⟩⟩,
   .regular ⟨.polynomial 39,[119, 83, 16, 5, 39],⟨areaIndex (0,4,9),true,(161311/500000)⟩⟩, .regular ⟨.polynomial 40,[91, 84, 6, 1, 40],⟨areaIndex (4,8,9),true,(124963/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[56, 103, 113, 104, 23],⟨areaIndex (0,1,7),true,(139067/1000000)⟩⟩, .regular ⟨.polynomial 42,[105, 50, 104, 13, 24],⟨areaIndex (1,5,7),true,(26999/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(26999/125000)⟩, ⟨areaIndex (0,1,7),true,(139067/1000000)⟩, ⟨areaIndex (4,8,9),true,(124963/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(161311/500000)⟩, ⟨areaIndex (3,4,8),true,(5207/50000)⟩, ⟨areaIndex (3,5,9),true,(119593/500000)⟩,
   ⟨areaIndex (2,3,7),true,(12783/125000)⟩, ⟨areaIndex (1,3,9),true,(136579/1000000)⟩, ⟨areaIndex (2,5,7),true,(31097/250000)⟩,
   ⟨areaIndex (2,4,9),true,(7377/62500)⟩, ⟨areaIndex (1,2,3),true,(24157/200000)⟩, ⟨areaIndex (0,2,7),true,(16719/125000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 43,[117, 104, 114, 18, 23],⟨areaIndex (0,1,8),true,(4499/31250)⟩⟩, .regular ⟨.polynomial 10,[118, 95, 115, 18, 24],⟨areaIndex (0,2,8),true,(211421/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[119, 96, 116, 19, 72],⟨areaIndex (3,4,8),true,(106397/1000000)⟩⟩, .regular ⟨.polynomial 44,[24, 90, 6, 100, 49],⟨areaIndex (0,3,9),true,(200257/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[101, 6, 19, 91, 50],⟨areaIndex (3,8,9),true,(3301/25000)⟩⟩, .regular ⟨.polynomial 11,[13, 119, 87, 128, 96, 121, 47],⟨areaIndex (2,5,8),true,(27097/200000)⟩⟩,
   .regular ⟨.polynomial 46,[107, 118, 93, 17, 103, 121, 52],⟨areaIndex (0,3,7),true,(32287/200000)⟩⟩, .regular ⟨.polynomial 47,[94, 5, 16, 124, 104, 121, 50],⟨areaIndex (0,8,9),true,(16049/125000)⟩⟩,
   .regular ⟨.polynomial 48,[103, 0, 99, 11, 102, 120, 85],⟨areaIndex (4,7,8),true,(3923/40000)⟩⟩, .regular ⟨.polynomial 49,[124, 16, 121, 28, 12, 115, 59],⟨areaIndex (4,7,9),true,(138549/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[92, 20, 101, 117, 4, 116, 46],⟨areaIndex (2,5,7),true,(28259/200000)⟩⟩, .regular ⟨.polynomial 51,[31, 102, 125, 17, 128, 106, 34],⟨areaIndex (0,2,7),true,(175831/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(175831/1000000)⟩, ⟨areaIndex (2,5,7),true,(28259/200000)⟩, ⟨areaIndex (4,7,9),true,(138549/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(3923/40000)⟩, ⟨areaIndex (0,8,9),true,(16049/125000)⟩, ⟨areaIndex (0,3,7),true,(32287/200000)⟩,
   ⟨areaIndex (2,5,8),true,(27097/200000)⟩, ⟨areaIndex (3,8,9),true,(3301/25000)⟩, ⟨areaIndex (0,3,9),true,(200257/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(106397/1000000)⟩, ⟨areaIndex (0,2,8),true,(211421/1000000)⟩, ⟨areaIndex (0,1,8),true,(4499/31250)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 52,[135, 94, 128, 103, 25, 3, 85],⟨areaIndex (0,7,8),true,(23579/250000)⟩⟩, .regular ⟨.polynomial 53,[23, 95, 120, 104, 25, 50, 58],⟨areaIndex (1,7,8),true,(97247/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[121, 126, 132, 116, 140, 44, 64],⟨areaIndex (5,7,9),true,(69851/500000)⟩⟩, .regular ⟨.polynomial 16,[16, 8, 121],⟨areaIndex (0,1,3),true,(196751/500000)⟩⟩,
   .regular ⟨.polynomial 54,[15, 130, 120],⟨areaIndex (0,1,4),true,(20623/62500)⟩⟩, .regular ⟨.polynomial 55,[95, 15, 131],⟨areaIndex (2,4,8),false,(144289/250000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 130, 50],⟨areaIndex (0,2,9),true,(389487/1000000)⟩⟩, .regular ⟨.polynomial 18,[136, 133, 16],⟨areaIndex (0,3,4),true,(292397/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[134, 7, 11],⟨areaIndex (0,4,7),true,(285391/1000000)⟩⟩, .regular ⟨.polynomial 57,[27, 112, 58],⟨areaIndex (2,3,8),true,(78313/250000)⟩⟩,
   .regular ⟨.polynomial 58,[95, 117, 11],⟨areaIndex (4,5,7),false,(323641/500000)⟩⟩, .regular ⟨.polynomial 59,[118, 114, 14],⟨areaIndex (2,4,8),true,(11363/40000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(11363/40000)⟩, ⟨areaIndex (4,5,7),false,(323641/500000)⟩, ⟨areaIndex (2,3,8),true,(78313/250000)⟩,
   ⟨areaIndex (0,4,7),true,(285391/1000000)⟩, ⟨areaIndex (0,3,4),true,(292397/1000000)⟩, ⟨areaIndex (0,2,9),true,(389487/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(144289/250000)⟩, ⟨areaIndex (0,1,4),true,(20623/62500)⟩, ⟨areaIndex (0,1,3),true,(196751/500000)⟩,
   ⟨areaIndex (5,7,9),true,(69851/500000)⟩, ⟨areaIndex (1,7,8),true,(97247/1000000)⟩, ⟨areaIndex (0,7,8),true,(23579/250000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 60,[13, 56, 9],⟨areaIndex (2,5,9),true,(401653/1000000)⟩⟩, .regular ⟨.polynomial 19,[87, 16, 107],⟨areaIndex (4,5,7),true,(293719/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[6],⟨areaIndex (0,1,3),false,(707603/1000000)⟩⟩, .regular ⟨.polynomial 20,[11],⟨areaIndex (0,3,4),false,(303249/500000)⟩⟩,
   .regular ⟨.polynomial 21,[47],⟨areaIndex (0,1,4),false,(335697/500000)⟩⟩, .regular ⟨.polynomial 21,[12],⟨areaIndex (1,3,4),false,(41877/62500)⟩⟩,
   .regular ⟨.polynomial 61,[5],⟨areaIndex (4,5,9),false,(598347/1000000)⟩⟩, .support 62 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [46, 13] ⟨areaIndex (2,4,9),true,(67441/500000)⟩,
   .support 63 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [8, 71] ⟨areaIndex (4,8,9),true,(25933/200000)⟩, .regular ⟨.polynomial 64,[43],⟨areaIndex (1,2,5),true,(24157/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[7, 140, 27, 35, 15, 143, 131],⟨areaIndex (2,7,9),true,(131967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[115, 137, 147, 36, 15, 54, 122],⟨areaIndex (3,4,7),true,(74831/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(74831/500000)⟩, ⟨areaIndex (2,7,9),true,(131967/1000000)⟩, ⟨areaIndex (1,2,5),true,(24157/200000)⟩,
   ⟨areaIndex (4,8,9),true,(25933/200000)⟩, ⟨areaIndex (2,4,9),true,(67441/500000)⟩, ⟨areaIndex (4,5,9),false,(598347/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(41877/62500)⟩, ⟨areaIndex (0,1,4),false,(335697/500000)⟩, ⟨areaIndex (0,3,4),false,(303249/500000)⟩,
   ⟨areaIndex (0,1,3),false,(707603/1000000)⟩, ⟨areaIndex (4,5,7),true,(293719/1000000)⟩, ⟨areaIndex (2,5,9),true,(401653/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[114, 131, 15, 24, 32, 133, 123],⟨areaIndex (3,7,9),true,(52157/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[115, 13, 151, 35, 115],⟨areaIndex (0,2,8),false,(252251/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[116, 14, 152, 36, 115, 84],⟨areaIndex (2,8,9),false,(65823/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[117, 15, 153, 37, 19, 140],⟨areaIndex (3,4,8),true,(106713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[118, 16, 154, 38, 156, 136],⟨areaIndex (4,5,8),true,(103179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[118, 6, 153, 29, 159, 141, 46],⟨areaIndex (3,5,7),true,(153939/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[119, 7, 154, 30, 159, 20, 37],⟨areaIndex (3,7,8),true,(66253/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[15, 3, 157, 160, 16, 13],⟨areaIndex (1,3,8),false,(593339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[16, 4, 158, 161, 156, 7, 34],⟨areaIndex (7,8,9),true,(101719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[15, 9, 150, 151, 16, 17],⟨areaIndex (0,4,7),false,(284599/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[121, 4, 46, 152, 56, 146],⟨areaIndex (2,3,7),true,(51369/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[120, 21, 36, 142, 144, 134, 52],⟨areaIndex (3,7,9),true,(108421/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(108421/1000000)⟩, ⟨areaIndex (2,3,7),true,(51369/500000)⟩, ⟨areaIndex (0,4,7),false,(284599/500000)⟩,
   ⟨areaIndex (7,8,9),true,(101719/1000000)⟩, ⟨areaIndex (1,3,8),false,(593339/1000000)⟩, ⟨areaIndex (3,7,8),true,(66253/500000)⟩,
   ⟨areaIndex (3,5,7),true,(153939/500000)⟩, ⟨areaIndex (4,5,8),true,(103179/1000000)⟩, ⟨areaIndex (3,4,8),true,(106713/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(65823/125000)⟩, ⟨areaIndex (0,2,8),false,(252251/500000)⟩, ⟨areaIndex (3,7,9),true,(52157/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[121, 7, 42, 24, 145, 135, 53],⟨areaIndex (3,8,9),true,(70053/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[31, 40, 140, 144, 92, 72],⟨areaIndex (3,4,7),false,(62177/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[27, 132, 41, 9, 94, 0],⟨areaIndex (3,4,8),false,(252903/1000000)⟩⟩, .regular ⟨.polynomial 65,[38, 142],⟨areaIndex (0,2,4),true,(347083/500000)⟩⟩,
   .regular ⟨.polynomial 66,[38, 134],⟨areaIndex (1,3,5),true,(697097/1000000)⟩⟩, .regular ⟨.polynomial 25,[41, 165, 18],⟨areaIndex (0,2,9),true,(200399/500000)⟩⟩,
   .regular ⟨.polynomial 26,[171, 168, 14],⟨areaIndex (0,3,4),true,(292713/1000000)⟩⟩, .regular ⟨.polynomial 67,[169, 47, 22],⟨areaIndex (0,4,9),true,(351057/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[162, 161, 20],⟨areaIndex (1,3,4),true,(167831/500000)⟩⟩, .regular ⟨.polynomial 28,[163, 43, 14],⟨areaIndex (1,3,8),true,(322753/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[11, 149, 15],⟨areaIndex (2,3,8),true,(82061/250000)⟩⟩, .regular ⟨.polynomial 31,[150, 24, 14],⟨areaIndex (2,8,9),true,(163343/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(163343/500000)⟩, ⟨areaIndex (2,3,8),true,(82061/250000)⟩, ⟨areaIndex (1,3,8),true,(322753/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(167831/500000)⟩, ⟨areaIndex (0,4,9),true,(351057/1000000)⟩, ⟨areaIndex (0,3,4),true,(292713/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(200399/500000)⟩, ⟨areaIndex (1,3,5),true,(697097/1000000)⟩, ⟨areaIndex (0,2,4),true,(347083/500000)⟩,
   ⟨areaIndex (3,4,8),false,(252903/1000000)⟩, ⟨areaIndex (3,4,7),false,(62177/250000)⟩, ⟨areaIndex (3,8,9),true,(70053/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 32,[146, 17, 142],⟨areaIndex (3,5,7),true,(159253/500000)⟩⟩, .regular ⟨.polynomial 33,[189, 177, 187, 9, 32],⟨areaIndex (0,2,5),true,(27259/250000)⟩⟩,
   .regular ⟨.polynomial 36,[72, 149, 5, 159, 105],⟨areaIndex (1,3,9),true,(34681/250000)⟩⟩, .regular ⟨.polynomial 37,[73, 2, 169, 163, 138],⟨areaIndex (2,3,7),true,(20807/200000)⟩⟩,
   .regular ⟨.polynomial 68,[160, 151, 32, 152, 33],⟨areaIndex (2,3,4),true,(128831/1000000)⟩⟩, .regular ⟨.polynomial 41,[58, 170, 44, 171, 15],⟨areaIndex (0,1,7),true,(83541/500000)⟩⟩,
   .regular ⟨.polynomial 43,[183, 170, 180, 8, 15],⟨areaIndex (0,1,8),true,(38221/250000)⟩⟩, .regular ⟨.polynomial 10,[184, 43, 181, 8, 16],⟨areaIndex (0,2,8),true,(14073/62500)⟩⟩,
   .regular ⟨.polynomial 10,[185, 44, 182, 9, 30],⟨areaIndex (3,4,8),true,(903/8000)⟩⟩, .regular ⟨.polynomial 11,[58, 183, 151, 17, 160, 185, 23],⟨areaIndex (2,5,8),true,(151699/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[5, 182, 157, 58, 167, 49, 116],⟨areaIndex (0,3,7),true,(179329/1000000)⟩⟩, .regular ⟨.polynomial 47,[158, 3, 39, 188, 168, 185, 114],⟨areaIndex (0,8,9),true,(137691/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(137691/1000000)⟩, ⟨areaIndex (0,3,7),true,(179329/1000000)⟩, ⟨areaIndex (2,5,8),true,(151699/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(903/8000)⟩, ⟨areaIndex (0,2,8),true,(14073/62500)⟩, ⟨areaIndex (0,1,8),true,(38221/250000)⟩,
   ⟨areaIndex (0,1,7),true,(83541/500000)⟩, ⟨areaIndex (2,3,4),true,(128831/1000000)⟩, ⟨areaIndex (2,3,7),true,(20807/200000)⟩,
   ⟨areaIndex (1,3,9),true,(34681/250000)⟩, ⟨areaIndex (0,2,5),true,(27259/250000)⟩, ⟨areaIndex (3,5,7),true,(159253/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 48,[167, 0, 163, 16, 48, 184, 149],⟨areaIndex (4,7,8),true,(51913/500000)⟩⟩, .regular ⟨.polynomial 49,[52, 10, 185, 16, 17, 179, 46],⟨areaIndex (4,7,9),true,(29241/200000)⟩⟩,
   .regular ⟨.polynomial 50,[156, 84, 165, 21, 4, 180, 30],⟨areaIndex (2,5,7),true,(37993/250000)⟩⟩, .regular ⟨.polynomial 69,[162, 185, 43, 181, 172, 180, 118],⟨areaIndex (1,7,9),true,(48761/500000)⟩⟩,
   .regular ⟨.polynomial 51,[21, 167, 190, 12, 193, 171, 25],⟨areaIndex (0,2,7),true,(90047/500000)⟩⟩, .regular ⟨.polynomial 52,[25, 159, 193, 168, 15, 4, 150],⟨areaIndex (0,7,8),true,(95881/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[88, 160, 25, 169, 44, 35, 123],⟨areaIndex (1,7,8),true,(25377/250000)⟩⟩, .regular ⟨.polynomial 16,[13, 8, 185],⟨areaIndex (0,1,3),true,(439411/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[13, 194, 184],⟨areaIndex (0,1,4),true,(84721/250000)⟩⟩, .regular ⟨.polynomial 55,[159, 13, 195],⟨areaIndex (2,4,8),false,(563409/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[160, 28, 128],⟨areaIndex (0,4,9),false,(786779/1000000)⟩⟩, .regular ⟨.polynomial 17,[6, 195, 48],⟨areaIndex (0,2,9),true,(405061/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(405061/1000000)⟩, ⟨areaIndex (0,4,9),false,(786779/1000000)⟩, ⟨areaIndex (2,4,8),false,(563409/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(84721/250000)⟩, ⟨areaIndex (0,1,3),true,(439411/1000000)⟩, ⟨areaIndex (1,7,8),true,(25377/250000)⟩,
   ⟨areaIndex (0,7,8),true,(95881/1000000)⟩, ⟨areaIndex (0,2,7),true,(90047/500000)⟩, ⟨areaIndex (1,7,9),true,(48761/500000)⟩,
   ⟨areaIndex (2,5,7),true,(37993/250000)⟩, ⟨areaIndex (4,7,9),true,(29241/200000)⟩, ⟨areaIndex (4,7,8),true,(51913/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 18,[201, 198, 15],⟨areaIndex (0,3,4),true,(2391/8000)⟩⟩, .regular ⟨.polynomial 56,[199, 7, 12],⟨areaIndex (0,4,7),true,(292707/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[22, 177, 43],⟨areaIndex (2,3,8),true,(329541/1000000)⟩⟩, .regular ⟨.polynomial 59,[182, 178, 14],⟨areaIndex (2,4,8),true,(144913/500000)⟩⟩,
   .regular ⟨.polynomial 19,[47, 15, 170],⟨areaIndex (4,5,7),true,(60001/200000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (0,1,3),false,(5609/8000)⟩⟩,
   .regular ⟨.polynomial 20,[10],⟨areaIndex (0,3,4),false,(560589/1000000)⟩⟩, .regular ⟨.polynomial 21,[34],⟨areaIndex (0,1,4),false,(332169/500000)⟩⟩,
   .regular ⟨.polynomial 21,[11],⟨areaIndex (1,3,4),false,(165279/250000)⟩⟩, .regular ⟨.polynomial 22,[61],⟨areaIndex (2,4,5),false,(432559/500000)⟩⟩,
   .support 62 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [34, 12] ⟨areaIndex (2,4,9),true,(73383/500000)⟩, .support 63 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [7, 56] ⟨areaIndex (4,8,9),true,(140639/1000000)⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(140639/1000000)⟩, ⟨areaIndex (2,4,9),true,(73383/500000)⟩, ⟨areaIndex (2,4,5),false,(432559/500000)⟩,
   ⟨areaIndex (1,3,4),false,(165279/250000)⟩, ⟨areaIndex (0,1,4),false,(332169/500000)⟩, ⟨areaIndex (0,3,4),false,(560589/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(5609/8000)⟩, ⟨areaIndex (4,5,7),true,(60001/200000)⟩, ⟨areaIndex (2,4,8),true,(144913/500000)⟩,
   ⟨areaIndex (2,3,8),true,(329541/1000000)⟩, ⟨areaIndex (0,4,7),true,(292707/1000000)⟩, ⟨areaIndex (0,3,4),true,(2391/8000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[6, 202, 25, 30, 4, 5],⟨areaIndex (0,4,7),false,(275747/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[7, 203, 26, 31, 13, 206, 194],⟨areaIndex (2,7,9),true,(134393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[178, 22, 210, 32, 13, 41, 185],⟨areaIndex (3,4,7),true,(19091/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[177, 11, 213, 31, 177],⟨areaIndex (0,2,8),false,(498751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[178, 12, 214, 32, 177, 146],⟨areaIndex (2,8,9),false,(520561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[179, 13, 215, 33, 217, 197],⟨areaIndex (4,5,8),true,(51893/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[179, 4, 214, 25, 219, 15, 53],⟨areaIndex (3,7,8),true,(137033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[12, 34, 217, 220, 13, 10],⟨areaIndex (1,3,8),false,(289087/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[13, 35, 218, 221, 216, 56, 30],⟨areaIndex (7,8,9),true,(1631/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 16, 30, 200, 202, 192, 110],⟨areaIndex (3,7,9),true,(54357/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[12, 17, 31, 201, 12],⟨areaIndex (4,5,7),false,(310073/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[13, 5, 37, 19, 150, 151],⟨areaIndex (3,4,8),false,(252343/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(252343/1000000)⟩, ⟨areaIndex (4,5,7),false,(310073/500000)⟩, ⟨areaIndex (3,7,9),true,(54357/500000)⟩,
   ⟨areaIndex (7,8,9),true,(1631/15625)⟩, ⟨areaIndex (1,3,8),false,(289087/500000)⟩, ⟨areaIndex (3,7,8),true,(137033/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(51893/500000)⟩, ⟨areaIndex (2,8,9),false,(520561/1000000)⟩, ⟨areaIndex (0,2,8),false,(498751/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(19091/125000)⟩, ⟨areaIndex (2,7,9),true,(134393/1000000)⟩, ⟨areaIndex (0,4,7),false,(275747/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[26, 35, 199, 203, 151, 0],⟨areaIndex (3,4,7),false,(246633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[2, 191, 36, 7, 153, 0],⟨areaIndex (3,4,8),false,(3909/15625)⟩⟩,
   .regular ⟨.polynomial 65,[32, 201],⟨areaIndex (0,2,4),true,(695731/1000000)⟩⟩, .regular ⟨.polynomial 66,[32, 193],⟨areaIndex (1,3,5),true,(350679/500000)⟩⟩,
   .regular ⟨.polynomial 25,[35, 224, 14],⟨areaIndex (0,2,9),true,(407487/1000000)⟩⟩, .regular ⟨.polynomial 67,[227, 41, 17],⟨areaIndex (0,4,9),true,(37133/100000)⟩⟩,
   .regular ⟨.polynomial 27,[220, 219, 15],⟨areaIndex (1,3,4),true,(42341/125000)⟩⟩, .regular ⟨.polynomial 28,[221, 36, 12],⟨areaIndex (1,3,8),true,(331541/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[52, 207, 13],⟨areaIndex (2,3,8),true,(83517/250000)⟩⟩, .regular ⟨.polynomial 31,[208, 19, 12],⟨areaIndex (2,8,9),true,(331777/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[204, 15, 200],⟨areaIndex (3,5,7),true,(323033/1000000)⟩⟩, .regular ⟨.polynomial 33,[247, 235, 245, 8, 27],⟨areaIndex (0,2,5),true,(110413/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(110413/1000000)⟩, ⟨areaIndex (3,5,7),true,(323033/1000000)⟩, ⟨areaIndex (2,8,9),true,(331777/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(83517/250000)⟩, ⟨areaIndex (1,3,8),true,(331541/1000000)⟩, ⟨areaIndex (1,3,4),true,(42341/125000)⟩,
   ⟨areaIndex (0,4,9),true,(37133/100000)⟩, ⟨areaIndex (0,2,9),true,(407487/1000000)⟩, ⟨areaIndex (1,3,5),true,(350679/500000)⟩,
   ⟨areaIndex (0,2,4),true,(695731/1000000)⟩, ⟨areaIndex (3,4,8),false,(3909/15625)⟩, ⟨areaIndex (3,4,7),false,(246633/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 34,[231, 217, 229, 55, 166],⟨areaIndex (1,2,3),true,(30987/250000)⟩⟩, .regular ⟨.polynomial 36,[0, 208, 6, 218, 164],⟨areaIndex (1,3,9),true,(140617/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[1, 3, 228, 222, 197],⟨areaIndex (2,3,7),true,(105619/1000000)⟩⟩, .regular ⟨.polynomial 39,[12, 210, 38, 28, 40],⟨areaIndex (2,3,4),true,(13799/100000)⟩⟩,
   .regular ⟨.polynomial 40,[36, 211, 29, 55, 167],⟨areaIndex (4,8,9),true,(71111/500000)⟩⟩, .regular ⟨.polynomial 41,[54, 230, 39, 231, 16],⟨areaIndex (0,1,7),true,(88997/500000)⟩⟩,
   .regular ⟨.polynomial 43,[243, 230, 240, 10, 16],⟨areaIndex (0,1,8),true,(78909/500000)⟩⟩, .regular ⟨.polynomial 10,[244, 39, 241, 10, 17],⟨areaIndex (0,2,8),true,(9277/40000)⟩⟩,
   .regular ⟨.polynomial 10,[245, 40, 242, 11, 28],⟨areaIndex (3,4,8),true,(58167/500000)⟩⟩, .regular ⟨.polynomial 45,[226, 4, 11, 216, 175],⟨areaIndex (3,8,9),true,(72029/500000)⟩⟩,
   .regular ⟨.polynomial 11,[55, 244, 212, 19, 221, 246, 33],⟨areaIndex (2,5,8),true,(158633/1000000)⟩⟩, .regular ⟨.polynomial 46,[7, 243, 218, 54, 228, 45, 177],⟨areaIndex (0,3,7),true,(5801/31250)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(5801/31250)⟩, ⟨areaIndex (2,5,8),true,(158633/1000000)⟩, ⟨areaIndex (3,8,9),true,(72029/500000)⟩,
   ⟨areaIndex (3,4,8),true,(58167/500000)⟩, ⟨areaIndex (0,2,8),true,(9277/40000)⟩, ⟨areaIndex (0,1,8),true,(78909/500000)⟩,
   ⟨areaIndex (0,1,7),true,(88997/500000)⟩, ⟨areaIndex (4,8,9),true,(71111/500000)⟩, ⟨areaIndex (2,3,4),true,(13799/100000)⟩,
   ⟨areaIndex (2,3,7),true,(105619/1000000)⟩, ⟨areaIndex (1,3,9),true,(140617/1000000)⟩, ⟨areaIndex (1,2,3),true,(30987/250000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 47,[219, 4, 37, 249, 229, 246, 175],⟨areaIndex (0,8,9),true,(143357/1000000)⟩⟩, .regular ⟨.polynomial 48,[228, 0, 224, 19, 45, 245, 210],⟨areaIndex (4,7,8),true,(108083/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[48, 12, 246, 19, 20, 240, 44],⟨areaIndex (4,7,9),true,(152889/1000000)⟩⟩, .regular ⟨.polynomial 50,[217, 14, 226, 23, 4, 241, 31],⟨areaIndex (2,5,7),true,(158267/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[223, 246, 41, 242, 233, 241, 179],⟨areaIndex (1,7,9),true,(50567/500000)⟩⟩, .regular ⟨.polynomial 51,[52, 228, 251, 14, 254, 232, 27],⟨areaIndex (0,2,7),true,(184937/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[27, 220, 254, 229, 18, 4, 44],⟨areaIndex (0,7,8),true,(49291/500000)⟩⟩, .regular ⟨.polynomial 53,[18, 221, 27, 230, 105, 36, 184],⟨areaIndex (1,7,8),true,(12859/125000)⟩⟩,
   .regular ⟨.polynomial 14,[28, 252, 258, 3, 266, 34, 50],⟨areaIndex (5,7,9),true,(29539/200000)⟩⟩, .regular ⟨.polynomial 54,[14, 255, 245],⟨areaIndex (0,1,4),true,(171909/500000)⟩⟩,
   .regular ⟨.polynomial 55,[220, 14, 256],⟨areaIndex (2,4,8),false,(139163/250000)⟩⟩, .regular ⟨.polynomial 70,[221, 30, 189],⟨areaIndex (0,4,9),false,(78009/100000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,4,9),false,(78009/100000)⟩, ⟨areaIndex (2,4,8),false,(139163/250000)⟩, ⟨areaIndex (0,1,4),true,(171909/500000)⟩,
   ⟨areaIndex (5,7,9),true,(29539/200000)⟩, ⟨areaIndex (1,7,8),true,(12859/125000)⟩, ⟨areaIndex (0,7,8),true,(49291/500000)⟩,
   ⟨areaIndex (0,2,7),true,(184937/1000000)⟩, ⟨areaIndex (1,7,9),true,(50567/500000)⟩, ⟨areaIndex (2,5,7),true,(158267/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(152889/1000000)⟩, ⟨areaIndex (4,7,8),true,(108083/1000000)⟩, ⟨areaIndex (0,8,9),true,(143357/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 17,[6, 256, 46],⟨areaIndex (0,2,9),true,(41233/100000)⟩⟩, .regular ⟨.polynomial 18,[262, 259, 16],⟨areaIndex (0,3,4),true,(151167/500000)⟩⟩,
   .regular ⟨.polynomial 56,[260, 7, 12],⟨areaIndex (0,4,7),true,(59933/200000)⟩⟩, .regular ⟨.polynomial 57,[24, 238, 44],⟨areaIndex (2,3,8),true,(83913/250000)⟩⟩,
   .regular ⟨.polynomial 59,[243, 239, 14],⟨areaIndex (2,4,8),true,(294083/1000000)⟩⟩, .regular ⟨.polynomial 60,[13, 51, 8],⟨areaIndex (2,5,9),true,(88071/200000)⟩⟩,
   .regular ⟨.polynomial 19,[48, 16, 232],⟨areaIndex (4,5,7),true,(304869/1000000)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (0,1,3),false,(348833/500000)⟩⟩,
   .regular ⟨.polynomial 21,[37],⟨areaIndex (0,1,4),false,(82659/125000)⟩⟩, .regular ⟨.polynomial 21,[11],⟨areaIndex (1,3,4),false,(328091/500000)⟩⟩,
   .regular ⟨.polynomial 22,[59],⟨areaIndex (2,4,5),false,(426617/500000)⟩⟩, .regular ⟨.polynomial 61,[5],⟨areaIndex (4,5,9),false,(111929/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(111929/200000)⟩, ⟨areaIndex (2,4,5),false,(426617/500000)⟩, ⟨areaIndex (1,3,4),false,(328091/500000)⟩,
   ⟨areaIndex (0,1,4),false,(82659/125000)⟩, ⟨areaIndex (0,1,3),false,(348833/500000)⟩, ⟨areaIndex (4,5,7),true,(304869/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(88071/200000)⟩, ⟨areaIndex (2,4,8),true,(294083/1000000)⟩, ⟨areaIndex (2,3,8),true,(83913/250000)⟩,
   ⟨areaIndex (0,4,7),true,(59933/200000)⟩, ⟨areaIndex (0,3,4),true,(151167/500000)⟩, ⟨areaIndex (0,2,9),true,(41233/100000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.support 71 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [47, 59] ⟨areaIndex (0,3,4),false,(267553/500000)⟩, .support 62 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [39, 14] ⟨areaIndex (2,4,9),true,(37811/250000)⟩,
   .support 63 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [9, 57] ⟨areaIndex (4,8,9),true,(36109/250000)⟩, .regular ⟨.polynomial 64,[38],⟨areaIndex (1,2,5),true,(30987/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[8, 266, 28, 34, 7, 3],⟨areaIndex (0,4,7),false,(108187/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[9, 267, 29, 35, 16, 270, 258],⟨areaIndex (2,7,9),true,(135567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[242, 25, 274, 36, 16, 47, 249],⟨areaIndex (3,4,7),true,(154659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[241, 14, 277, 35, 241],⟨areaIndex (0,2,8),false,(247247/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[242, 15, 278, 36, 280, 260],⟨areaIndex (4,5,8),true,(20847/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[242, 3, 277, 27, 282, 17, 35],⟨areaIndex (3,7,8),true,(3481/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[9, 37, 280, 283, 14, 12],⟨areaIndex (1,3,8),false,(142301/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, true⟩,[10, 38, 281, 284, 246, 210],⟨areaIndex (2,3,8),false,(39409/62500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(39409/62500)⟩, ⟨areaIndex (1,3,8),false,(142301/250000)⟩, ⟨areaIndex (3,7,8),true,(3481/25000)⟩,
   ⟨areaIndex (4,5,8),true,(20847/200000)⟩, ⟨areaIndex (0,2,8),false,(247247/500000)⟩, ⟨areaIndex (3,4,7),true,(154659/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(135567/1000000)⟩, ⟨areaIndex (0,4,7),false,(108187/200000)⟩, ⟨areaIndex (1,2,5),true,(30987/250000)⟩,
   ⟨areaIndex (4,8,9),true,(36109/250000)⟩, ⟨areaIndex (2,4,9),true,(37811/250000)⟩, ⟨areaIndex (0,3,4),false,(267553/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,4, true⟩,[11, 39, 282, 285, 246, 44],⟨areaIndex (2,4,8),false,(137791/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[12, 40, 283, 286, 281, 63, 34],⟨areaIndex (7,8,9),true,(106139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[215, 256, 39, 22, 216, 257, 14],⟨areaIndex (4,8,9),false,(419491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,9, false⟩,[3, 5, 262, 48, 217, 258, 0],⟨areaIndex (4,7,9),false,(159421/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[17, 21, 36, 267, 269, 259, 177],⟨areaIndex (3,7,9),true,(108933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[18, 22, 37, 268, 18],⟨areaIndex (4,5,7),false,(601967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[19, 9, 43, 25, 217, 218],⟨areaIndex (3,4,8),false,(249109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[6, 41, 266, 270, 218, 0],⟨areaIndex (3,4,7),false,(244769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[2, 258, 42, 11, 220, 0],⟨areaIndex (3,4,8),false,(248123/1000000)⟩⟩, .regular ⟨.polynomial 65,[38, 268],⟨areaIndex (0,2,4),true,(10913/15625)⟩⟩,
   .regular ⟨.polynomial 66,[38, 260],⟨areaIndex (1,3,5),true,(351361/500000)⟩⟩, .regular ⟨.polynomial 67,[293, 46, 20],⟨areaIndex (0,4,9),true,(380793/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(380793/1000000)⟩, ⟨areaIndex (1,3,5),true,(351361/500000)⟩, ⟨areaIndex (0,2,4),true,(10913/15625)⟩,
   ⟨areaIndex (3,4,8),false,(248123/1000000)⟩, ⟨areaIndex (3,4,7),false,(244769/1000000)⟩, ⟨areaIndex (3,4,8),false,(249109/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(601967/1000000)⟩, ⟨areaIndex (3,7,9),true,(108933/1000000)⟩, ⟨areaIndex (4,7,9),false,(159421/500000)⟩,
   ⟨areaIndex (4,8,9),false,(419491/1000000)⟩, ⟨areaIndex (7,8,9),true,(106139/1000000)⟩, ⟨areaIndex (2,4,8),false,(137791/250000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 27,[286, 285, 17],⟨areaIndex (1,3,4),true,(340659/1000000)⟩⟩, .regular ⟨.polynomial 28,[287, 41, 15],⟨areaIndex (1,3,8),true,(41889/125000)⟩⟩,
   .regular ⟨.polynomial 29,[59, 273, 16],⟨areaIndex (2,3,8),true,(337859/1000000)⟩⟩, .regular ⟨.polynomial 31,[274, 21, 13],⟨areaIndex (2,8,9),true,(167353/500000)⟩⟩,
   .regular ⟨.polynomial 32,[270, 18, 266],⟨areaIndex (3,5,7),true,(8131/25000)⟩⟩, .regular ⟨.polynomial 33,[313, 301, 311, 7, 32],⟨areaIndex (0,2,5),true,(22261/200000)⟩⟩,
   .regular ⟨.polynomial 34,[297, 283, 295, 62, 232],⟨areaIndex (1,2,3),true,(31683/250000)⟩⟩, .regular ⟨.polynomial 36,[0, 274, 6, 284, 230],⟨areaIndex (1,3,9),true,(2841/20000)⟩⟩,
   .regular ⟨.polynomial 37,[1, 3, 294, 288, 263],⟨areaIndex (2,3,7),true,(10681/100000)⟩⟩, .regular ⟨.polynomial 39,[11, 276, 43, 31, 45],⟨areaIndex (2,3,4),true,(141881/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[58, 295, 43, 296, 14],⟨areaIndex (0,1,7),true,(46097/250000)⟩⟩, .regular ⟨.polynomial 43,[308, 295, 305, 9, 14],⟨areaIndex (0,1,8),true,(80231/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(80231/500000)⟩, ⟨areaIndex (0,1,7),true,(46097/250000)⟩, ⟨areaIndex (2,3,4),true,(141881/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(10681/100000)⟩, ⟨areaIndex (1,3,9),true,(2841/20000)⟩, ⟨areaIndex (1,2,3),true,(31683/250000)⟩,
   ⟨areaIndex (0,2,5),true,(22261/200000)⟩, ⟨areaIndex (3,5,7),true,(8131/25000)⟩, ⟨areaIndex (2,8,9),true,(167353/500000)⟩,
   ⟨areaIndex (2,3,8),true,(337859/1000000)⟩, ⟨areaIndex (1,3,8),true,(41889/125000)⟩, ⟨areaIndex (1,3,4),true,(340659/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 10,[309, 43, 306, 9, 15],⟨areaIndex (0,2,8),true,(11843/50000)⟩⟩, .regular ⟨.polynomial 10,[310, 44, 307, 10, 29],⟨areaIndex (3,4,8),true,(118849/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[308, 10, 61, 45, 30],⟨areaIndex (4,8,9),true,(29641/200000)⟩⟩, .regular ⟨.polynomial 45,[292, 0, 11, 282, 241],⟨areaIndex (3,8,9),true,(146767/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[60, 310, 278, 18, 287, 312, 35],⟨areaIndex (2,5,8),true,(40819/250000)⟩⟩, .regular ⟨.polynomial 46,[7, 309, 284, 59, 294, 50, 243],⟨areaIndex (0,3,7),true,(190401/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[285, 5, 40, 315, 295, 312, 241],⟨areaIndex (0,8,9),true,(146217/1000000)⟩⟩, .regular ⟨.polynomial 48,[294, 0, 290, 19, 50, 311, 276],⟨areaIndex (4,7,8),true,(110311/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[53, 12, 312, 19, 20, 306, 48],⟨areaIndex (4,7,9),true,(2456/15625)⟩⟩, .regular ⟨.polynomial 50,[283, 14, 292, 22, 4, 307, 34],⟨areaIndex (2,5,7),true,(81099/500000)⟩⟩,
   .regular ⟨.polynomial 69,[289, 312, 44, 308, 299, 307, 245],⟨areaIndex (1,7,9),true,(20499/200000)⟩⟩, .regular ⟨.polynomial 51,[57, 294, 317, 14, 320, 298, 26],⟨areaIndex (0,2,7),true,(18821/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(18821/100000)⟩, ⟨areaIndex (1,7,9),true,(20499/200000)⟩, ⟨areaIndex (2,5,7),true,(81099/500000)⟩,
   ⟨areaIndex (4,7,9),true,(2456/15625)⟩, ⟨areaIndex (4,7,8),true,(110311/1000000)⟩, ⟨areaIndex (0,8,9),true,(146217/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(190401/1000000)⟩, ⟨areaIndex (2,5,8),true,(40819/250000)⟩, ⟨areaIndex (3,8,9),true,(146767/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(29641/200000)⟩, ⟨areaIndex (3,4,8),true,(118849/1000000)⟩, ⟨areaIndex (0,2,8),true,(11843/50000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 52,[26, 286, 320, 295, 18, 4, 49],⟨areaIndex (0,7,8),true,(100653/1000000)⟩⟩, .regular ⟨.polynomial 53,[18, 287, 26, 296, 45, 39, 250],⟨areaIndex (1,7,8),true,(26019/250000)⟩⟩,
   .regular ⟨.polynomial 14,[27, 318, 324, 3, 332, 33, 54],⟨areaIndex (5,7,9),true,(149183/1000000)⟩⟩, .regular ⟨.polynomial 16,[16, 9, 313],⟨areaIndex (0,1,3),true,(467789/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[16, 322, 312],⟨areaIndex (0,1,4),true,(173231/500000)⟩⟩, .regular ⟨.polynomial 17,[5, 321, 47],⟨areaIndex (0,2,9),true,(416777/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[327, 324, 16],⟨areaIndex (0,3,4),true,(304849/1000000)⟩⟩, .regular ⟨.polynomial 56,[325, 6, 11],⟨areaIndex (0,4,7),true,(75991/250000)⟩⟩,
   .regular ⟨.polynomial 73,[51, 324, 40],⟨areaIndex (0,4,9),false,(766777/1000000)⟩⟩, .regular ⟨.polynomial 74,[327, 14, 18],⟨areaIndex (0,4,9),true,(193711/500000)⟩⟩,
   .regular ⟨.polynomial 57,[25, 305, 48],⟨areaIndex (2,3,8),true,(6781/20000)⟩⟩, .regular ⟨.polynomial 59,[310, 306, 15],⟨areaIndex (2,4,8),true,(296311/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(296311/1000000)⟩, ⟨areaIndex (2,3,8),true,(6781/20000)⟩, ⟨areaIndex (0,4,9),true,(193711/500000)⟩,
   ⟨areaIndex (0,4,9),false,(766777/1000000)⟩, ⟨areaIndex (0,4,7),true,(75991/250000)⟩, ⟨areaIndex (0,3,4),true,(304849/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(416777/1000000)⟩, ⟨areaIndex (0,1,4),true,(173231/500000)⟩, ⟨areaIndex (0,1,3),true,(467789/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(149183/1000000)⟩, ⟨areaIndex (1,7,8),true,(26019/250000)⟩, ⟨areaIndex (0,7,8),true,(100653/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 60,[14, 54, 9],⟨areaIndex (2,5,9),true,(111737/250000)⟩⟩, .regular ⟨.polynomial 19,[52, 17, 299],⟨areaIndex (4,5,7),true,(153773/500000)⟩⟩,
   .regular ⟨.polynomial 20,[7],⟨areaIndex (0,1,3),false,(695151/1000000)⟩⟩, .regular ⟨.polynomial 21,[38],⟨areaIndex (0,1,4),false,(659341/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[11],⟨areaIndex (1,3,4),false,(326769/500000)⟩⟩, .regular ⟨.polynomial 22,[63],⟨areaIndex (2,4,5),false,(212189/250000)⟩⟩,
   .regular ⟨.polynomial 61,[5],⟨areaIndex (4,5,9),false,(138263/250000)⟩⟩, .support 71 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [47, 62] ⟨areaIndex (0,3,4),false,(51943/100000)⟩,
   .support 62 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [40, 55] ⟨areaIndex (2,4,9),true,(247/1600)⟩, .regular ⟨.polynomial 64,[38],⟨areaIndex (1,2,5),true,(31683/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[7, 332, 28, 35, 6, 2],⟨areaIndex (0,4,7),false,(534021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[8, 333, 29, 36, 17, 336, 324],⟨areaIndex (2,7,9),true,(34079/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(34079/250000)⟩, ⟨areaIndex (0,4,7),false,(534021/1000000)⟩, ⟨areaIndex (1,2,5),true,(31683/250000)⟩,
   ⟨areaIndex (2,4,9),true,(247/1600)⟩, ⟨areaIndex (0,3,4),false,(51943/100000)⟩, ⟨areaIndex (4,5,9),false,(138263/250000)⟩,
   ⟨areaIndex (2,4,5),false,(212189/250000)⟩, ⟨areaIndex (1,3,4),false,(326769/500000)⟩, ⟨areaIndex (0,1,4),false,(659341/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(695151/1000000)⟩, ⟨areaIndex (4,5,7),true,(153773/500000)⟩, ⟨areaIndex (2,5,9),true,(111737/250000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[308, 25, 340, 37, 17, 47, 315],⟨areaIndex (3,4,7),true,(155671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[307, 13, 343, 36, 307],⟨areaIndex (0,2,8),false,(246133/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[308, 14, 344, 37, 346, 326],⟨areaIndex (4,5,8),true,(10447/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[308, 3, 343, 27, 348, 16, 35],⟨areaIndex (3,7,8),true,(70337/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[8, 38, 346, 349, 13, 11],⟨areaIndex (1,3,8),false,(563239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, true⟩,[9, 39, 347, 350, 312, 276],⟨areaIndex (2,3,8),false,(124573/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, true⟩,[10, 40, 348, 351, 312, 44],⟨areaIndex (2,4,8),false,(108099/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[11, 41, 349, 352, 347, 62, 34],⟨areaIndex (7,8,9),true,(6709/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[281, 322, 39, 21, 282, 323, 13],⟨areaIndex (4,8,9),false,(20571/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,9, false⟩,[3, 5, 328, 48, 283, 324, 0],⟨areaIndex (4,7,9),false,(39037/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[16, 20, 36, 333, 283, 326],⟨areaIndex (3,5,7),false,(308259/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[17, 21, 37, 334, 336, 326, 244],⟨areaIndex (3,7,9),true,(109017/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(109017/1000000)⟩, ⟨areaIndex (3,5,7),false,(308259/500000)⟩, ⟨areaIndex (4,7,9),false,(39037/125000)⟩,
   ⟨areaIndex (4,8,9),false,(20571/50000)⟩, ⟨areaIndex (7,8,9),true,(6709/62500)⟩, ⟨areaIndex (2,4,8),false,(108099/200000)⟩,
   ⟨areaIndex (2,3,8),false,(124573/200000)⟩, ⟨areaIndex (1,3,8),false,(563239/1000000)⟩, ⟨areaIndex (3,7,8),true,(70337/500000)⟩,
   ⟨areaIndex (4,5,8),true,(10447/100000)⟩, ⟨areaIndex (0,2,8),false,(246133/500000)⟩, ⟨areaIndex (3,4,7),true,(155671/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[18, 22, 38, 335, 18],⟨areaIndex (4,5,7),false,(296779/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[19, 10, 44, 25, 284, 285],⟨areaIndex (3,4,8),false,(49427/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[7, 42, 333, 337, 285, 0],⟨areaIndex (3,4,7),false,(12161/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 325, 11, 329, 35, 369, 52],⟨areaIndex (0,1,8),true,(163321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[3, 326, 44, 13, 288, 1],⟨areaIndex (3,4,8),false,(123503/500000)⟩⟩, .regular ⟨.polynomial 65,[40, 336],⟨areaIndex (0,2,4),true,(700503/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[40, 328],⟨areaIndex (1,3,5),true,(351963/500000)⟩⟩, .regular ⟨.polynomial 75,[3, 361, 351],⟨areaIndex (0,1,4),true,(349321/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[354, 353, 19],⟨areaIndex (1,3,4),true,(341671/1000000)⟩⟩, .regular ⟨.polynomial 29,[60, 340, 17],⟨areaIndex (2,3,8),true,(85121/250000)⟩⟩,
   .regular ⟨.polynomial 31,[341, 22, 14],⟨areaIndex (2,8,9),true,(16833/50000)⟩⟩, .regular ⟨.polynomial 32,[337, 19, 333],⟨areaIndex (3,5,7),true,(163337/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(163337/500000)⟩, ⟨areaIndex (2,8,9),true,(16833/50000)⟩, ⟨areaIndex (2,3,8),true,(85121/250000)⟩,
   ⟨areaIndex (1,3,4),true,(341671/1000000)⟩, ⟨areaIndex (0,1,4),true,(349321/1000000)⟩, ⟨areaIndex (1,3,5),true,(351963/500000)⟩,
   ⟨areaIndex (0,2,4),true,(700503/1000000)⟩, ⟨areaIndex (3,4,8),false,(123503/500000)⟩, ⟨areaIndex (0,1,8),true,(163321/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(12161/50000)⟩, ⟨areaIndex (3,4,8),false,(49427/200000)⟩, ⟨areaIndex (4,5,7),false,(296779/500000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 33,[380, 368, 378, 6, 32],⟨areaIndex (0,2,5),true,(111923/1000000)⟩⟩, .regular ⟨.polynomial 34,[364, 350, 362, 63, 299],⟨areaIndex (1,2,3),true,(63957/500000)⟩⟩,
   .regular ⟨.polynomial 36,[0, 341, 5, 351, 297],⟨areaIndex (1,3,9),true,(142717/1000000)⟩⟩, .regular ⟨.polynomial 37,[1, 3, 361, 355, 330],⟨areaIndex (2,3,7),true,(107383/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 343, 45, 31, 43],⟨areaIndex (2,3,4),true,(4573/31250)⟩⟩, .regular ⟨.polynomial 41,[59, 362, 45, 363, 14],⟨areaIndex (0,1,7),true,(18903/100000)⟩⟩,
   .regular ⟨.polynomial 10,[375, 42, 372, 8, 13],⟨areaIndex (0,2,8),true,(239759/1000000)⟩⟩, .regular ⟨.polynomial 10,[376, 43, 373, 9, 29],⟨areaIndex (3,4,8),true,(7519/62500)⟩⟩,
   .regular ⟨.polynomial 72,[374, 9, 61, 44, 30],⟨areaIndex (4,8,9),true,(30323/200000)⟩⟩, .regular ⟨.polynomial 45,[358, 0, 10, 348, 307],⟨areaIndex (3,8,9),true,(148397/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[60, 376, 344, 16, 353, 378, 35],⟨areaIndex (2,5,8),true,(33287/200000)⟩⟩, .regular ⟨.polynomial 46,[6, 375, 350, 59, 360, 51, 309],⟨areaIndex (0,3,7),true,(24257/125000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(24257/125000)⟩, ⟨areaIndex (2,5,8),true,(33287/200000)⟩, ⟨areaIndex (3,8,9),true,(148397/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(30323/200000)⟩, ⟨areaIndex (3,4,8),true,(7519/62500)⟩, ⟨areaIndex (0,2,8),true,(239759/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(18903/100000)⟩, ⟨areaIndex (2,3,4),true,(4573/31250)⟩, ⟨areaIndex (2,3,7),true,(107383/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(142717/1000000)⟩, ⟨areaIndex (1,2,3),true,(63957/500000)⟩, ⟨areaIndex (0,2,5),true,(111923/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 47,[351, 5, 39, 381, 361, 378, 307],⟨areaIndex (0,8,9),true,(2961/20000)⟩⟩, .regular ⟨.polynomial 48,[360, 0, 356, 51, 49, 377, 342],⟨areaIndex (4,7,8),true,(111747/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[54, 11, 378, 17, 52, 372, 47],⟨areaIndex (4,7,9),true,(31989/200000)⟩⟩, .regular ⟨.polynomial 50,[349, 13, 358, 20, 4, 373, 34],⟨areaIndex (2,5,7),true,(164831/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[355, 378, 43, 374, 365, 373, 311],⟨areaIndex (1,7,9),true,(103447/1000000)⟩⟩, .regular ⟨.polynomial 51,[58, 360, 383, 13, 386, 364, 24],⟨areaIndex (0,2,7),true,(11889/62500)⟩⟩,
   .regular ⟨.polynomial 52,[24, 352, 386, 361, 17, 4, 48],⟨areaIndex (0,7,8),true,(101681/1000000)⟩⟩, .regular ⟨.polynomial 53,[17, 353, 24, 362, 45, 39, 316],⟨areaIndex (1,7,8),true,(104949/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[25, 384, 390, 3, 398, 32, 53],⟨areaIndex (5,7,9),true,(150277/1000000)⟩⟩, .regular ⟨.polynomial 16,[15, 9, 379],⟨areaIndex (0,1,3),true,(238043/500000)⟩⟩,
   .regular ⟨.polynomial 76,[352, 63, 317],⟨areaIndex (0,2,3),false,(110341/125000)⟩⟩, .regular ⟨.polynomial 17,[5, 387, 47],⟨areaIndex (0,2,9),true,(20977/50000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(20977/50000)⟩, ⟨areaIndex (0,2,3),false,(110341/125000)⟩, ⟨areaIndex (0,1,3),true,(238043/500000)⟩,
   ⟨areaIndex (5,7,9),true,(150277/1000000)⟩, ⟨areaIndex (1,7,8),true,(104949/1000000)⟩, ⟨areaIndex (0,7,8),true,(101681/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(11889/62500)⟩, ⟨areaIndex (1,7,9),true,(103447/1000000)⟩, ⟨areaIndex (2,5,7),true,(164831/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(31989/200000)⟩, ⟨areaIndex (4,7,8),true,(111747/1000000)⟩, ⟨areaIndex (0,8,9),true,(2961/20000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 18,[393, 390, 16],⟨areaIndex (0,3,4),true,(4786/15625)⟩⟩, .regular ⟨.polynomial 56,[391, 6, 11],⟨areaIndex (0,4,7),true,(76607/250000)⟩⟩,
   .regular ⟨.polynomial 73,[51, 390, 40],⟨areaIndex (0,4,9),false,(753317/1000000)⟩⟩, .regular ⟨.polynomial 74,[393, 14, 18],⟨areaIndex (0,4,9),true,(78533/200000)⟩⟩,
   .regular ⟨.polynomial 57,[24, 371, 48],⟨areaIndex (2,3,8),true,(341057/1000000)⟩⟩, .regular ⟨.polynomial 59,[376, 372, 15],⟨areaIndex (2,4,8),true,(297747/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[14, 54, 9],⟨areaIndex (2,5,9),true,(14107/31250)⟩⟩, .regular ⟨.polynomial 19,[52, 17, 365],⟨areaIndex (4,5,7),true,(309217/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[7],⟨areaIndex (0,1,3),false,(10839/15625)⟩⟩, .regular ⟨.polynomial 21,[36],⟨areaIndex (0,1,4),false,(658329/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[38],⟨areaIndex (1,3,4),false,(650679/1000000)⟩⟩, .regular ⟨.polynomial 22,[62],⟨areaIndex (2,4,5),false,(1353/1600)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(1353/1600)⟩, ⟨areaIndex (1,3,4),false,(650679/1000000)⟩, ⟨areaIndex (0,1,4),false,(658329/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(10839/15625)⟩, ⟨areaIndex (4,5,7),true,(309217/1000000)⟩, ⟨areaIndex (2,5,9),true,(14107/31250)⟩,
   ⟨areaIndex (2,4,8),true,(297747/1000000)⟩, ⟨areaIndex (2,3,8),true,(341057/1000000)⟩, ⟨areaIndex (0,4,9),true,(78533/200000)⟩,
   ⟨areaIndex (0,4,9),false,(753317/1000000)⟩, ⟨areaIndex (0,4,7),true,(76607/250000)⟩, ⟨areaIndex (0,3,4),true,(4786/15625)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 61,[5],⟨areaIndex (4,5,9),false,(17143/31250)⟩⟩, .support 71 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [46, 62] ⟨areaIndex (0,3,4),false,(101769/200000)⟩,
   .support 62 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [39, 55] ⟨areaIndex (2,4,9),true,(39697/250000)⟩, .regular ⟨.polynomial 64,[37],⟨areaIndex (1,2,5),true,(63957/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[7, 398, 28, 34, 6, 2],⟨areaIndex (0,4,7),false,(529337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[8, 399, 29, 35, 17, 402, 390],⟨areaIndex (2,7,9),true,(136777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[374, 25, 406, 36, 17, 45, 381],⟨areaIndex (3,4,7),true,(19537/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[373, 13, 409, 36, 373],⟨areaIndex (0,2,8),false,(49083/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[374, 14, 410, 37, 412, 392],⟨areaIndex (4,5,8),true,(52311/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[374, 3, 409, 27, 414, 16, 35],⟨areaIndex (3,7,8),true,(35387/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[8, 38, 412, 415, 13, 11],⟨areaIndex (1,3,8),false,(11181/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, true⟩,[9, 39, 413, 416, 24, 342],⟨areaIndex (2,3,8),false,(153997/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(153997/250000)⟩, ⟨areaIndex (1,3,8),false,(11181/20000)⟩, ⟨areaIndex (3,7,8),true,(35387/250000)⟩,
   ⟨areaIndex (4,5,8),true,(52311/500000)⟩, ⟨areaIndex (0,2,8),false,(49083/100000)⟩, ⟨areaIndex (3,4,7),true,(19537/125000)⟩,
   ⟨areaIndex (2,7,9),true,(136777/1000000)⟩, ⟨areaIndex (0,4,7),false,(529337/1000000)⟩, ⟨areaIndex (1,2,5),true,(63957/500000)⟩,
   ⟨areaIndex (2,4,9),true,(39697/250000)⟩, ⟨areaIndex (0,3,4),false,(101769/200000)⟩, ⟨areaIndex (4,5,9),false,(17143/31250)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,4, true⟩,[10, 40, 414, 417, 378, 43],⟨areaIndex (2,4,8),false,(266293/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[11, 41, 415, 418, 413, 61, 34],⟨areaIndex (7,8,9),true,(54081/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[347, 388, 39, 21, 348, 389, 13],⟨areaIndex (4,8,9),false,(202987/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,9, false⟩,[3, 5, 394, 47, 349, 390, 0],⟨areaIndex (4,7,9),false,(76917/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[16, 20, 36, 399, 349, 392],⟨areaIndex (3,5,7),false,(612329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[17, 21, 37, 400, 402, 392, 310],⟨areaIndex (3,7,9),true,(109077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[18, 9, 43, 24, 349, 350],⟨areaIndex (3,4,8),false,(122887/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[6, 41, 398, 402, 350, 0],⟨areaIndex (3,4,7),false,(4841/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 390, 10, 394, 34, 434, 50],⟨areaIndex (0,1,8),true,(165767/1000000)⟩⟩, .regular ⟨.polynomial 65,[38, 400],⟨areaIndex (0,2,4),true,(701531/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[38, 392],⟨areaIndex (1,3,5),true,(704799/1000000)⟩⟩, .regular ⟨.polynomial 75,[2, 425, 415],⟨areaIndex (0,1,4),true,(351767/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(351767/1000000)⟩, ⟨areaIndex (1,3,5),true,(704799/1000000)⟩, ⟨areaIndex (0,2,4),true,(701531/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(165767/1000000)⟩, ⟨areaIndex (3,4,7),false,(4841/20000)⟩, ⟨areaIndex (3,4,8),false,(122887/500000)⟩,
   ⟨areaIndex (3,7,9),true,(109077/1000000)⟩, ⟨areaIndex (3,5,7),false,(612329/1000000)⟩, ⟨areaIndex (4,7,9),false,(76917/250000)⟩,
   ⟨areaIndex (4,8,9),false,(202987/500000)⟩, ⟨areaIndex (7,8,9),true,(54081/500000)⟩, ⟨areaIndex (2,4,8),false,(266293/500000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 25,[42, 424, 18],⟨areaIndex (0,2,9),true,(420001/1000000)⟩⟩, .regular ⟨.polynomial 27,[419, 418, 18],⟨areaIndex (1,3,4),true,(42787/125000)⟩⟩,
   .regular ⟨.polynomial 29,[58, 405, 16],⟨areaIndex (2,3,8),true,(341931/1000000)⟩⟩, .regular ⟨.polynomial 31,[406, 21, 13],⟨areaIndex (2,8,9),true,(337939/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[402, 18, 398],⟨areaIndex (3,5,7),true,(81887/250000)⟩⟩, .regular ⟨.polynomial 33,[445, 433, 443, 7, 31],⟨areaIndex (0,2,5),true,(1403/12500)⟩⟩,
   .regular ⟨.polynomial 34,[429, 415, 427, 61, 364],⟨areaIndex (1,2,3),true,(32317/250000)⟩⟩, .regular ⟨.polynomial 36,[0, 406, 5, 416, 362],⟨areaIndex (1,3,9),true,(71659/500000)⟩⟩,
   .regular ⟨.polynomial 37,[1, 3, 426, 420, 395],⟨areaIndex (2,3,7),true,(13493/125000)⟩⟩, .regular ⟨.polynomial 39,[11, 408, 44, 30, 42],⟨areaIndex (2,3,4),true,(151171/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[58, 427, 44, 428, 14],⟨areaIndex (0,1,7),true,(38459/200000)⟩⟩, .regular ⟨.polynomial 10,[440, 41, 437, 8, 16],⟨areaIndex (0,2,8),true,(242051/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(242051/1000000)⟩, ⟨areaIndex (0,1,7),true,(38459/200000)⟩, ⟨areaIndex (2,3,4),true,(151171/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(13493/125000)⟩, ⟨areaIndex (1,3,9),true,(71659/500000)⟩, ⟨areaIndex (1,2,3),true,(32317/250000)⟩,
   ⟨areaIndex (0,2,5),true,(1403/12500)⟩, ⟨areaIndex (3,5,7),true,(81887/250000)⟩, ⟨areaIndex (2,8,9),true,(337939/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(341931/1000000)⟩, ⟨areaIndex (1,3,4),true,(42787/125000)⟩, ⟨areaIndex (0,2,9),true,(420001/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 10,[441, 42, 438, 9, 28],⟨areaIndex (3,4,8),true,(60601/500000)⟩⟩, .regular ⟨.polynomial 72,[439, 9, 60, 43, 29],⟨areaIndex (4,8,9),true,(1923/12500)⟩⟩,
   .regular ⟨.polynomial 44,[13, 413, 46, 423, 372],⟨areaIndex (0,3,9),true,(123493/500000)⟩⟩, .regular ⟨.polynomial 45,[424, 1, 11, 414, 373],⟨areaIndex (3,8,9),true,(74731/500000)⟩⟩,
   .regular ⟨.polynomial 11,[60, 442, 410, 18, 419, 444, 35],⟨areaIndex (2,5,8),true,(168551/1000000)⟩⟩, .regular ⟨.polynomial 46,[7, 441, 416, 59, 426, 51, 375],⟨areaIndex (0,3,7),true,(196887/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[417, 6, 39, 447, 427, 444, 373],⟨areaIndex (0,8,9),true,(18761/125000)⟩⟩, .regular ⟨.polynomial 48,[426, 0, 422, 51, 49, 443, 408],⟨areaIndex (4,7,8),true,(56459/500000)⟩⟩,
   .regular ⟨.polynomial 49,[54, 12, 444, 18, 52, 438, 47],⟨areaIndex (4,7,9),true,(2023/12500)⟩⟩, .regular ⟨.polynomial 50,[415, 14, 424, 22, 4, 439, 34],⟨areaIndex (2,5,7),true,(166789/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[421, 444, 43, 440, 431, 439, 377],⟨areaIndex (1,7,9),true,(26197/250000)⟩⟩, .regular ⟨.polynomial 51,[58, 426, 449, 14, 452, 430, 28],⟨areaIndex (0,2,7),true,(9597/50000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(9597/50000)⟩, ⟨areaIndex (1,7,9),true,(26197/250000)⟩, ⟨areaIndex (2,5,7),true,(166789/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(2023/12500)⟩, ⟨areaIndex (4,7,8),true,(56459/500000)⟩, ⟨areaIndex (0,8,9),true,(18761/125000)⟩,
   ⟨areaIndex (0,3,7),true,(196887/1000000)⟩, ⟨areaIndex (2,5,8),true,(168551/1000000)⟩, ⟨areaIndex (3,8,9),true,(74731/500000)⟩,
   ⟨areaIndex (0,3,9),true,(123493/500000)⟩, ⟨areaIndex (4,8,9),true,(1923/12500)⟩, ⟨areaIndex (3,4,8),true,(60601/500000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 77,[59, 42, 423, 0, 9, 431, 57],⟨areaIndex (2,3,7),true,(109801/1000000)⟩⟩, .regular ⟨.polynomial 52,[27, 419, 453, 428, 19, 5, 49],⟨areaIndex (0,7,8),true,(3199/31250)⟩⟩,
   .regular ⟨.polynomial 53,[19, 420, 27, 429, 46, 40, 383],⟨areaIndex (1,7,8),true,(26371/250000)⟩⟩, .regular ⟨.polynomial 14,[28, 451, 457, 4, 465, 33, 54],⟨areaIndex (5,7,9),true,(18907/125000)⟩⟩,
   .regular ⟨.polynomial 76,[418, 63, 383],⟨areaIndex (0,2,3),false,(881273/1000000)⟩⟩, .regular ⟨.polynomial 17,[5, 453, 47],⟨areaIndex (0,2,9),true,(421717/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[459, 456, 17],⟨areaIndex (0,3,4),true,(153601/500000)⟩⟩, .regular ⟨.polynomial 56,[457, 5, 11],⟨areaIndex (0,4,7),true,(154143/500000)⟩⟩,
   .regular ⟨.polynomial 73,[51, 456, 40],⟨areaIndex (0,4,9),false,(148801/200000)⟩⟩, .regular ⟨.polynomial 74,[459, 14, 19],⟨areaIndex (0,4,9),true,(6202/15625)⟩⟩,
   .regular ⟨.polynomial 57,[9, 437, 48],⟨areaIndex (2,3,8),true,(344349/1000000)⟩⟩, .regular ⟨.polynomial 59,[442, 438, 15],⟨areaIndex (2,4,8),true,(149459/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(149459/500000)⟩, ⟨areaIndex (2,3,8),true,(344349/1000000)⟩, ⟨areaIndex (0,4,9),true,(6202/15625)⟩,
   ⟨areaIndex (0,4,9),false,(148801/200000)⟩, ⟨areaIndex (0,4,7),true,(154143/500000)⟩, ⟨areaIndex (0,3,4),true,(153601/500000)⟩,
   ⟨areaIndex (0,2,9),true,(421717/1000000)⟩, ⟨areaIndex (0,2,3),false,(881273/1000000)⟩, ⟨areaIndex (5,7,9),true,(18907/125000)⟩,
   ⟨areaIndex (1,7,8),true,(26371/250000)⟩, ⟨areaIndex (0,7,8),true,(3199/31250)⟩, ⟨areaIndex (2,3,7),true,(109801/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 60,[14, 54, 8],⟨areaIndex (2,5,9),true,(227411/500000)⟩⟩, .regular ⟨.polynomial 20,[6],⟨areaIndex (0,1,3),false,(346399/500000)⟩⟩,
   .regular ⟨.polynomial 21,[36],⟨areaIndex (0,1,4),false,(82213/125000)⟩⟩, .regular ⟨.polynomial 21,[39],⟨areaIndex (1,3,4),false,(648233/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[61],⟨areaIndex (2,4,5),false,(210303/250000)⟩⟩, .regular ⟨.polynomial 61,[4],⟨areaIndex (4,5,9),false,(272589/500000)⟩⟩,
   .support 71 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [46, 61] ⟨areaIndex (0,3,4),false,(62699/125000)⟩, .support 62 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [39, 54] ⟨areaIndex (2,4,9),true,(162003/1000000)⟩,
   .regular ⟨.polynomial 64,[37],⟨areaIndex (1,2,5),true,(32317/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[7, 463, 27, 34, 6, 2],⟨areaIndex (0,4,7),false,(105217/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[8, 464, 28, 35, 16, 467, 455],⟨areaIndex (2,7,9),true,(68563/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[439, 24, 471, 36, 16, 45, 446],⟨areaIndex (3,4,7),true,(15691/100000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(15691/100000)⟩, ⟨areaIndex (2,7,9),true,(68563/500000)⟩, ⟨areaIndex (0,4,7),false,(105217/200000)⟩,
   ⟨areaIndex (1,2,5),true,(32317/250000)⟩, ⟨areaIndex (2,4,9),true,(162003/1000000)⟩, ⟨areaIndex (0,3,4),false,(62699/125000)⟩,
   ⟨areaIndex (4,5,9),false,(272589/500000)⟩, ⟨areaIndex (2,4,5),false,(210303/250000)⟩, ⟨areaIndex (1,3,4),false,(648233/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(82213/125000)⟩, ⟨areaIndex (0,1,3),false,(346399/500000)⟩, ⟨areaIndex (2,5,9),true,(227411/500000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[438, 455, 16, 24, 33, 457, 447],⟨areaIndex (3,7,9),true,(27311/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[439, 13, 475, 37, 439],⟨areaIndex (0,2,8),false,(489659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[440, 14, 476, 38, 478, 458],⟨areaIndex (4,5,8),true,(20949/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[440, 4, 475, 27, 480, 16, 35],⟨areaIndex (3,7,8),true,(142423/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[9, 39, 478, 481, 14, 12],⟨areaIndex (1,3,8),false,(139021/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, true⟩,[10, 40, 479, 482, 24, 408],⟨areaIndex (2,3,8),false,(38201/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, true⟩,[11, 41, 480, 483, 444, 44],⟨areaIndex (2,4,8),false,(526643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[12, 42, 481, 484, 479, 6, 34],⟨areaIndex (7,8,9),true,(4351/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[413, 454, 39, 21, 414, 455, 14],⟨areaIndex (4,8,9),false,(402059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,9, false⟩,[3, 5, 460, 32, 415, 456, 0],⟨areaIndex (4,7,9),false,(6087/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[17, 7, 41, 22, 413, 414],⟨areaIndex (3,4,8),false,(15293/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[4, 39, 462, 466, 414, 0],⟨areaIndex (3,4,7),false,(241137/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(241137/1000000)⟩, ⟨areaIndex (3,4,8),false,(15293/62500)⟩, ⟨areaIndex (4,7,9),false,(6087/20000)⟩,
   ⟨areaIndex (4,8,9),false,(402059/1000000)⟩, ⟨areaIndex (7,8,9),true,(4351/40000)⟩, ⟨areaIndex (2,4,8),false,(526643/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(38201/62500)⟩, ⟨areaIndex (1,3,8),false,(139021/250000)⟩, ⟨areaIndex (3,7,8),true,(142423/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(20949/200000)⟩, ⟨areaIndex (0,2,8),false,(489659/1000000)⟩, ⟨areaIndex (3,7,9),true,(27311/250000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 65,[34, 463],⟨areaIndex (0,2,4),true,(351109/500000)⟩⟩, .regular ⟨.polynomial 66,[34, 455],⟨areaIndex (1,3,5),true,(352667/500000)⟩⟩,
   .regular ⟨.polynomial 25,[38, 486, 15],⟨areaIndex (0,2,9),true,(211033/500000)⟩⟩, .regular ⟨.polynomial 27,[481, 480, 15],⟨areaIndex (1,3,4),true,(34291/100000)⟩⟩,
   .regular ⟨.polynomial 29,[39, 467, 12],⟨areaIndex (2,3,8),true,(43153/125000)⟩⟩, .regular ⟨.polynomial 31,[468, 18, 9],⟨areaIndex (2,8,9),true,(338901/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[506, 494, 504, 5, 27],⟨areaIndex (0,2,5),true,(28111/250000)⟩⟩, .regular ⟨.polynomial 34,[490, 476, 488, 57, 425],⟨areaIndex (1,2,3),true,(65369/500000)⟩⟩,
   .regular ⟨.polynomial 36,[0, 467, 4, 477, 423],⟨areaIndex (1,3,9),true,(143951/1000000)⟩⟩, .regular ⟨.polynomial 39,[8, 468, 38, 25, 36],⟨areaIndex (2,3,4),true,(38667/250000)⟩⟩,
   .regular ⟨.polynomial 41,[52, 487, 38, 488, 10],⟨areaIndex (0,1,7),true,(194831/1000000)⟩⟩, .regular ⟨.polynomial 10,[500, 35, 497, 6, 12],⟨areaIndex (0,2,8),true,(122411/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(122411/500000)⟩, ⟨areaIndex (0,1,7),true,(194831/1000000)⟩, ⟨areaIndex (2,3,4),true,(38667/250000)⟩,
   ⟨areaIndex (1,3,9),true,(143951/1000000)⟩, ⟨areaIndex (1,2,3),true,(65369/500000)⟩, ⟨areaIndex (0,2,5),true,(28111/250000)⟩,
   ⟨areaIndex (2,8,9),true,(338901/1000000)⟩, ⟨areaIndex (2,3,8),true,(43153/125000)⟩, ⟨areaIndex (1,3,4),true,(34291/100000)⟩,
   ⟨areaIndex (0,2,9),true,(211033/500000)⟩, ⟨areaIndex (1,3,5),true,(352667/500000)⟩, ⟨areaIndex (0,2,4),true,(351109/500000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 10,[501, 36, 498, 7, 22],⟨areaIndex (3,4,8),true,(6117/50000)⟩⟩, .regular ⟨.polynomial 72,[499, 7, 54, 37, 23],⟨areaIndex (4,8,9),true,(155989/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 473, 40, 483, 432],⟨areaIndex (0,3,9),true,(248909/1000000)⟩⟩, .regular ⟨.polynomial 45,[484, 1, 9, 474, 433],⟨areaIndex (3,8,9),true,(150407/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[54, 502, 470, 15, 479, 504, 30],⟨areaIndex (2,5,8),true,(170061/1000000)⟩⟩, .regular ⟨.polynomial 46,[7, 501, 476, 53, 486, 45, 435],⟨areaIndex (0,3,7),true,(49759/250000)⟩⟩,
   .regular ⟨.polynomial 47,[477, 6, 34, 507, 487, 504, 433],⟨areaIndex (0,8,9),true,(151907/1000000)⟩⟩, .regular ⟨.polynomial 48,[486, 0, 482, 45, 43, 503, 468],⟨areaIndex (4,7,8),true,(113893/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[48, 11, 504, 16, 46, 498, 42],⟨areaIndex (4,7,9),true,(16337/100000)⟩⟩, .regular ⟨.polynomial 50,[475, 13, 484, 19, 4, 499, 28],⟨areaIndex (2,5,7),true,(84133/500000)⟩⟩,
   .regular ⟨.polynomial 51,[51, 485, 508, 57, 511, 489, 23],⟨areaIndex (0,2,7),true,(193839/1000000)⟩⟩, .regular ⟨.polynomial 77,[52, 36, 482, 0, 8, 490, 50],⟨areaIndex (2,3,7),true,(55981/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(55981/500000)⟩, ⟨areaIndex (0,2,7),true,(193839/1000000)⟩, ⟨areaIndex (2,5,7),true,(84133/500000)⟩,
   ⟨areaIndex (4,7,9),true,(16337/100000)⟩, ⟨areaIndex (4,7,8),true,(113893/1000000)⟩, ⟨areaIndex (0,8,9),true,(151907/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(49759/250000)⟩, ⟨areaIndex (2,5,8),true,(170061/1000000)⟩, ⟨areaIndex (3,8,9),true,(150407/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(248909/1000000)⟩, ⟨areaIndex (4,8,9),true,(155989/1000000)⟩, ⟨areaIndex (3,4,8),true,(6117/50000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 52,[23, 478, 512, 487, 17, 4, 43],⟨areaIndex (0,7,8),true,(103139/1000000)⟩⟩, .regular ⟨.polynomial 53,[17, 479, 23, 488, 40, 33, 442],⟨areaIndex (1,7,8),true,(4241/40000)⟩⟩,
   .regular ⟨.polynomial 17,[3, 510, 39],⟨areaIndex (0,2,9),true,(84793/200000)⟩⟩, .regular ⟨.polynomial 18,[516, 513, 14],⟨areaIndex (0,3,4),true,(15417/50000)⟩⟩,
   .regular ⟨.polynomial 56,[514, 3, 8],⟨areaIndex (0,4,7),true,(19377/62500)⟩⟩, .regular ⟨.polynomial 73,[43, 513, 31],⟨areaIndex (0,4,9),false,(147487/200000)⟩⟩,
   .regular ⟨.polynomial 74,[516, 11, 16],⟨areaIndex (0,4,9),true,(6264/15625)⟩⟩, .regular ⟨.polynomial 57,[7, 494, 39],⟨areaIndex (2,3,8),true,(69477/200000)⟩⟩,
   .regular ⟨.polynomial 59,[499, 495, 12],⟨areaIndex (2,4,8),true,(299893/1000000)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (0,1,3),false,(34583/50000)⟩⟩,
   .regular ⟨.polynomial 21,[30],⟨areaIndex (0,1,4),false,(65709/100000)⟩⟩, .regular ⟨.polynomial 22,[51],⟨areaIndex (2,4,5),false,(837997/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(837997/1000000)⟩, ⟨areaIndex (0,1,4),false,(65709/100000)⟩, ⟨areaIndex (0,1,3),false,(34583/50000)⟩,
   ⟨areaIndex (2,4,8),true,(299893/1000000)⟩, ⟨areaIndex (2,3,8),true,(69477/200000)⟩, ⟨areaIndex (0,4,9),true,(6264/15625)⟩,
   ⟨areaIndex (0,4,9),false,(147487/200000)⟩, ⟨areaIndex (0,4,7),true,(19377/62500)⟩, ⟨areaIndex (0,3,4),true,(15417/50000)⟩,
   ⟨areaIndex (0,2,9),true,(84793/200000)⟩, ⟨areaIndex (1,7,8),true,(4241/40000)⟩, ⟨areaIndex (0,7,8),true,(103139/1000000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.support 71 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [36, 50] ⟨areaIndex (0,3,4),false,(49643/100000)⟩, .support 62 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [31, 42] ⟨areaIndex (2,4,9),true,(164433/1000000)⟩,
   .regular ⟨.polynomial 64,[30],⟨areaIndex (1,2,5),true,(65369/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[5, 517, 21, 28, 4, 2],⟨areaIndex (0,4,7),false,(523483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[6, 518, 22, 29, 13, 521, 509],⟨areaIndex (2,7,9),true,(137501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[491, 508, 12, 18, 26, 510, 500],⟨areaIndex (3,7,9),true,(109447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[492, 9, 528, 30, 492],⟨areaIndex (0,2,8),false,(122171/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[493, 10, 529, 31, 531, 511],⟨areaIndex (4,5,8),true,(6553/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[493, 3, 528, 21, 533, 12, 28],⟨areaIndex (3,7,8),true,(573/4000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, true⟩,[8, 32, 531, 534, 495, 35],⟨areaIndex (2,4,8),false,(522297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[9, 33, 532, 535, 530, 4, 25],⟨areaIndex (7,8,9),true,(6829/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[11, 3, 30, 14, 462, 463],⟨areaIndex (3,4,8),false,(121951/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(121951/500000)⟩, ⟨areaIndex (7,8,9),true,(6829/62500)⟩, ⟨areaIndex (2,4,8),false,(522297/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(573/4000)⟩, ⟨areaIndex (4,5,8),true,(6553/62500)⟩, ⟨areaIndex (0,2,8),false,(122171/250000)⟩,
   ⟨areaIndex (3,7,9),true,(109447/1000000)⟩, ⟨areaIndex (2,7,9),true,(137501/1000000)⟩, ⟨areaIndex (0,4,7),false,(523483/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(65369/500000)⟩, ⟨areaIndex (2,4,9),true,(164433/1000000)⟩, ⟨areaIndex (0,3,4),false,(49643/100000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[2, 28, 511, 515, 463, 0],⟨areaIndex (3,4,7),false,(240457/1000000)⟩⟩, .regular ⟨.polynomial 65,[24, 512],⟨areaIndex (0,2,4),true,(702989/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[24, 504],⟨areaIndex (1,3,5),true,(5647/8000)⟩⟩, .regular ⟨.polynomial 25,[28, 535, 10],⟨areaIndex (0,2,9),true,(21217/50000)⟩⟩,
   .regular ⟨.polynomial 29,[28, 515, 7],⟨areaIndex (2,3,8),true,(87053/250000)⟩⟩, .regular ⟨.polynomial 31,[516, 12, 6],⟨areaIndex (2,8,9),true,(67953/200000)⟩⟩,
   .regular ⟨.polynomial 34,[537, 523, 535, 44, 472],⟨areaIndex (1,2,3),true,(131801/1000000)⟩⟩, .regular ⟨.polynomial 39,[5, 514, 27, 17, 25],⟨areaIndex (2,3,4),true,(157409/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[38, 533, 27, 534, 7],⟨areaIndex (0,1,7),true,(24611/125000)⟩⟩, .regular ⟨.polynomial 10,[546, 24, 543, 4, 9],⟨areaIndex (0,2,8),true,(123561/500000)⟩⟩,
   .regular ⟨.polynomial 10,[547, 25, 544, 5, 15],⟨areaIndex (3,4,8),true,(61669/500000)⟩⟩, .regular ⟨.polynomial 72,[545, 5, 40, 26, 16],⟨areaIndex (4,8,9),true,(157881/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(157881/1000000)⟩, ⟨areaIndex (3,4,8),true,(61669/500000)⟩, ⟨areaIndex (0,2,8),true,(123561/500000)⟩,
   ⟨areaIndex (0,1,7),true,(24611/125000)⟩, ⟨areaIndex (2,3,4),true,(157409/1000000)⟩, ⟨areaIndex (1,2,3),true,(131801/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(67953/200000)⟩, ⟨areaIndex (2,3,8),true,(87053/250000)⟩, ⟨areaIndex (0,2,9),true,(21217/50000)⟩,
   ⟨areaIndex (1,3,5),true,(5647/8000)⟩, ⟨areaIndex (0,2,4),true,(702989/1000000)⟩, ⟨areaIndex (3,4,7),false,(240457/1000000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 44,[8, 519, 29, 529, 478],⟨areaIndex (0,3,9),true,(250807/1000000)⟩⟩, .regular ⟨.polynomial 45,[530, 1, 7, 520, 479],⟨areaIndex (3,8,9),true,(30249/200000)⟩⟩,
   .regular ⟨.polynomial 11,[40, 548, 516, 12, 525, 550, 22],⟨areaIndex (2,5,8),true,(34261/200000)⟩⟩, .regular ⟨.polynomial 46,[7, 547, 522, 40, 532, 34, 481],⟨areaIndex (0,3,7),true,(200977/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[523, 6, 26, 553, 533, 550, 479],⟨areaIndex (0,8,9),true,(30669/200000)⟩⟩, .regular ⟨.polynomial 48,[532, 0, 528, 34, 32, 549, 514],⟨areaIndex (4,7,8),true,(459/4000)⟩⟩,
   .regular ⟨.polynomial 51,[38, 529, 552, 42, 555, 533, 18],⟨areaIndex (0,2,7),true,(97861/500000)⟩⟩, .regular ⟨.polynomial 77,[39, 26, 526, 0, 6, 534, 37],⟨areaIndex (2,3,7),true,(22761/200000)⟩⟩,
   .regular ⟨.polynomial 53,[13, 522, 17, 531, 29, 23, 485],⟨areaIndex (1,7,8),true,(5327/50000)⟩⟩, .regular ⟨.polynomial 17,[2, 553, 28],⟨areaIndex (0,2,9),true,(426223/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[559, 556, 11],⟨areaIndex (0,3,4),true,(154669/500000)⟩⟩, .regular ⟨.polynomial 74,[557, 6, 11],⟨areaIndex (0,4,9),true,(202113/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(202113/500000)⟩, ⟨areaIndex (0,3,4),true,(154669/500000)⟩, ⟨areaIndex (0,2,9),true,(426223/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(5327/50000)⟩, ⟨areaIndex (2,3,7),true,(22761/200000)⟩, ⟨areaIndex (0,2,7),true,(97861/500000)⟩,
   ⟨areaIndex (4,7,8),true,(459/4000)⟩, ⟨areaIndex (0,8,9),true,(30669/200000)⟩, ⟨areaIndex (0,3,7),true,(200977/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(34261/200000)⟩, ⟨areaIndex (3,8,9),true,(30249/200000)⟩, ⟨areaIndex (0,3,9),true,(250807/1000000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 57,[4, 535, 27],⟨areaIndex (2,3,8),true,(70011/200000)⟩⟩, .regular ⟨.polynomial 59,[540, 536, 7],⟨areaIndex (2,4,8),true,(1203/4000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (0,1,3),false,(345331/500000)⟩⟩, .regular ⟨.polynomial 22,[37],⟨areaIndex (2,4,5),false,(835567/1000000)⟩⟩,
   .support 71 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [27, 36] ⟨areaIndex (0,3,4),false,(492451/1000000)⟩, .support 62 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [23, 31] ⟨areaIndex (2,4,9),true,(20787/125000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[3, 556, 14, 21, 8, 559, 547],⟨areaIndex (2,7,9),true,(137869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[529, 5, 565, 21, 567, 547],⟨areaIndex (4,5,8),true,(52469/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[529, 1, 564, 13, 569, 7, 18],⟨areaIndex (3,7,8),true,(72001/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, true⟩,[4, 22, 567, 570, 531, 25],⟨areaIndex (2,4,8),false,(518877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[6, 2, 19, 8, 497, 498],⟨areaIndex (3,4,8),false,(48653/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[1, 17, 546, 550, 498, 0],⟨areaIndex (3,4,7),false,(239911/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(239911/1000000)⟩, ⟨areaIndex (3,4,8),false,(48653/200000)⟩, ⟨areaIndex (2,4,8),false,(518877/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(72001/500000)⟩, ⟨areaIndex (4,5,8),true,(52469/500000)⟩, ⟨areaIndex (2,7,9),true,(137869/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(20787/125000)⟩, ⟨areaIndex (0,3,4),false,(492451/1000000)⟩, ⟨areaIndex (2,4,5),false,(835567/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(345331/500000)⟩, ⟨areaIndex (2,4,8),true,(1203/4000)⟩, ⟨areaIndex (2,3,8),true,(70011/200000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 66,[15, 538],⟨areaIndex (1,3,5),true,(70639/100000)⟩⟩, .regular ⟨.polynomial 25,[18, 569, 6],⟨areaIndex (0,2,9),true,(426591/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[18, 549, 5],⟨areaIndex (2,3,8),true,(350807/1000000)⟩⟩, .regular ⟨.polynomial 32,[545, 6, 541],⟨areaIndex (3,5,7),true,(165001/500000)⟩⟩,
   .regular ⟨.polynomial 78,[8, 22, 542],⟨areaIndex (4,5,7),true,(19543/62500)⟩⟩, .regular ⟨.polynomial 42,[567, 0, 566, 1, 5],⟨areaIndex (1,5,7),true,(124567/500000)⟩⟩,
   .regular ⟨.polynomial 10,[579, 16, 576, 3, 7],⟨areaIndex (0,2,8),true,(249089/1000000)⟩⟩, .regular ⟨.polynomial 44,[5, 550, 19, 560, 509],⟨areaIndex (0,3,9),true,(252503/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[551, 1, 14, 581, 561, 578, 507],⟨areaIndex (0,8,9),true,(154509/1000000)⟩⟩, .regular ⟨.polynomial 48,[560, 0, 556, 21, 19, 577, 542],⟨areaIndex (4,7,8),true,(115469/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[561, 557, 0],⟨areaIndex (2,4,8),true,(301469/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(301469/1000000)⟩, ⟨areaIndex (4,7,8),true,(115469/1000000)⟩, ⟨areaIndex (0,8,9),true,(154509/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(252503/1000000)⟩, ⟨areaIndex (0,2,8),true,(249089/1000000)⟩, ⟨areaIndex (1,5,7),true,(124567/500000)⟩,
   ⟨areaIndex (4,5,7),true,(19543/62500)⟩, ⟨areaIndex (3,5,7),true,(165001/500000)⟩, ⟨areaIndex (2,3,8),true,(350807/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(426591/1000000)⟩, ⟨areaIndex (1,3,5),true,(70639/100000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(249089/1000000)⟩, ⟨areaIndex (0,3,9),true,(252503/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(70639/100000)⟩, ⟨areaIndex (1,5,7),true,(124567/500000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,4,8),true,(301469/1000000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmppppmpStage1
