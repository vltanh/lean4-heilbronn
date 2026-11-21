module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpppppmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(32739/50000)), ((21139/200000),(290301/500000)), ((478257/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((478257/1000000),(881577/1000000)), ((465083/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((54019/200000),(788577/1000000)), ((5989/31250),(20851/31250)), ((21133/200000),(580613/1000000)), ((213531/500000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(121213/200000))]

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
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(955522099/1000000000)⟩, ⟨areaIndex (1,8,9),false,(40118268801/50000000000)⟩,
   ⟨areaIndex (1,4,9),false,(424824300497/500000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(73933224767/100000000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(43856567547/50000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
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
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(478257/1000000)⟩,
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (955522099/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (424824300497/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (73933224767/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (43856567547/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (478257/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation20 : Relation := .fan (1,2,4) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (1,3,4) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (2,4,8) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (2,5,9) 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .fan (2,8,9) 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (3,5,7) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (4,5,7) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 1 3 2 5 7 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 1 7 2 3 4 9

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 5 8 1 3 4 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 7 8 0 2 4 5

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 7 9 2 3 4 5

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (0,7,8,9)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (1,3,5,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (2,3,5,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (2,3,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (0,8,9) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (1,3,5) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43]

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
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 32, 26],⟨areaIndex (3,5,7),false,(769523/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 26, 18],⟨areaIndex (2,3,8),false,(769523/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 30, 28],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 28, 18],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[43, 40, 42, 41, 10],⟨areaIndex (1,5,7),true,(15299/125000)⟩⟩, .regular ⟨.polynomial 5,[34, 29, 33, 30, 1],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[45, 19, 1, 23, 5],⟨areaIndex (1,5,8),true,(12333/125000)⟩⟩, .regular ⟨.polynomial 7,[36, 20, 1, 22, 4],⟨areaIndex (2,5,8),true,(106857/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[48, 54, 30, 62, 47, 55, 12],⟨areaIndex (0,3,8),true,(22491/200000)⟩⟩, .regular ⟨.polynomial 9,[48, 33, 27, 51, 47, 1, 7],⟨areaIndex (1,5,7),true,(26101/200000)⟩⟩,
   .regular ⟨.polynomial 10,[67, 26, 61, 46, 66, 31, 15],⟨areaIndex (0,4,7),true,(113553/1000000)⟩⟩, .regular ⟨.polynomial 11,[2, 57, 28],⟨areaIndex (0,3,5),true,(59691/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(59691/200000)⟩, ⟨areaIndex (0,4,7),true,(113553/1000000)⟩, ⟨areaIndex (1,5,7),true,(26101/200000)⟩,
   ⟨areaIndex (0,3,8),true,(22491/200000)⟩, ⟨areaIndex (2,5,8),true,(106857/1000000)⟩, ⟨areaIndex (1,5,8),true,(12333/125000)⟩,
   ⟨areaIndex (2,5,7),true,(105223/1000000)⟩, ⟨areaIndex (1,5,7),true,(15299/125000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(695577/1000000)⟩, ⟨areaIndex (2,3,8),false,(769523/1000000)⟩, ⟨areaIndex (3,5,7),false,(769523/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[17, 5, 29],⟨areaIndex (1,3,8),false,(798507/1000000)⟩⟩, .regular ⟨.polynomial 13,[42],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 14,[62],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 15,[37],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 15,[49],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 16,[46],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[28, 50, 68, 70, 65, 45, 38],⟨areaIndex (4,7,8),true,(112721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[28, 47, 8, 71, 68, 49, 38],⟨areaIndex (3,7,9),true,(112621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[28, 35, 66, 67, 75, 56, 10],⟨areaIndex (1,7,8),true,(19499/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[29, 36, 67, 68, 71, 42, 39],⟨areaIndex (3,7,8),true,(115293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[29, 36, 67, 11, 80, 65, 63],⟨areaIndex (1,2,7),true,(112653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[10, 1, 2, 61, 64, 53, 46],⟨areaIndex (2,7,9),true,(57331/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(57331/500000)⟩, ⟨areaIndex (1,2,7),true,(112653/1000000)⟩, ⟨areaIndex (3,7,8),true,(115293/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(19499/200000)⟩, ⟨areaIndex (3,7,9),true,(112621/1000000)⟩, ⟨areaIndex (4,7,8),true,(112721/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (1,3,8),false,(798507/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[26, 35, 59, 3, 64, 44, 43],⟨areaIndex (3,4,7),true,(57279/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[9, 42, 17, 56, 83, 82, 81],⟨areaIndex (0,1,8),true,(114913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[10, 43, 18, 57, 70, 31],⟨areaIndex (1,3,8),false,(762451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[11, 44, 19, 58, 11],⟨areaIndex (2,3,8),false,(707143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[12, 45, 20, 59, 62, 28],⟨areaIndex (2,4,8),false,(673371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[1, 7, 53, 61, 87, 86, 3],⟨areaIndex (0,1,7),true,(120343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[2, 8, 54, 62, 63, 22],⟨areaIndex (2,5,7),true,(26331/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[31, 47, 0, 59, 15, 53],⟨areaIndex (3,5,7),false,(345923/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[32, 48, 1, 60, 32],⟨areaIndex (4,5,7),false,(683253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[33, 48, 25, 60, 15, 16],⟨areaIndex (3,4,8),false,(26891/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[5, 15, 58, 62, 63, 26],⟨areaIndex (2,5,7),true,(110607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[6, 16, 59, 63, 17, 1],⟨areaIndex (3,4,7),false,(32327/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(32327/125000)⟩, ⟨areaIndex (2,5,7),true,(110607/1000000)⟩, ⟨areaIndex (3,4,8),false,(26891/100000)⟩,
   ⟨areaIndex (4,5,7),false,(683253/1000000)⟩, ⟨areaIndex (3,5,7),false,(345923/500000)⟩, ⟨areaIndex (2,5,7),true,(26331/250000)⟩,
   ⟨areaIndex (0,1,7),true,(120343/1000000)⟩, ⟨areaIndex (2,4,8),false,(673371/1000000)⟩, ⟨areaIndex (2,3,8),false,(707143/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(762451/1000000)⟩, ⟨areaIndex (0,1,8),true,(114913/1000000)⟩, ⟨areaIndex (3,4,7),true,(57279/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 49, 14, 53, 93, 92, 6],⟨areaIndex (0,1,8),true,(60839/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[4, 50, 18, 52, 66, 2],⟨areaIndex (2,5,8),true,(109517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[5, 51, 19, 53, 21, 2],⟨areaIndex (3,4,8),false,(2579/10000)⟩⟩, .regular ⟨.polynomial 17,[18, 52],⟨areaIndex (1,3,5),true,(139469/200000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 90, 78],⟨areaIndex (0,1,3),true,(306343/1000000)⟩⟩, .regular ⟨.polynomial 19,[91, 86, 21],⟨areaIndex (0,3,9),true,(298621/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[19, 78, 70],⟨areaIndex (1,2,4),true,(298653/1000000)⟩⟩, .regular ⟨.polynomial 21,[81, 79, 18],⟨areaIndex (1,3,4),true,(150279/500000)⟩⟩,
   .regular ⟨.polynomial 2,[44, 72, 9],⟨areaIndex (4,5,7),false,(67797/100000)⟩⟩, .regular ⟨.polynomial 22,[73, 69, 26],⟨areaIndex (2,4,8),true,(298721/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 22, 58],⟨areaIndex (2,5,9),true,(318269/1000000)⟩⟩, .regular ⟨.polynomial 24,[71, 23, 58],⟨areaIndex (2,8,9),true,(150331/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(150331/500000)⟩, ⟨areaIndex (2,5,9),true,(318269/1000000)⟩, ⟨areaIndex (2,4,8),true,(298721/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(67797/100000)⟩, ⟨areaIndex (1,3,4),true,(150279/500000)⟩, ⟨areaIndex (1,2,4),true,(298653/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(298621/1000000)⟩, ⟨areaIndex (0,1,3),true,(306343/1000000)⟩, ⟨areaIndex (1,3,5),true,(139469/200000)⟩,
   ⟨areaIndex (3,4,8),false,(2579/10000)⟩, ⟨areaIndex (2,5,8),true,(109517/1000000)⟩, ⟨areaIndex (0,1,8),true,(60839/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 25,[65, 26, 61],⟨areaIndex (3,5,7),true,(301293/1000000)⟩⟩, .regular ⟨.polynomial 26,[64, 30, 62],⟨areaIndex (4,5,7),true,(298721/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[108, 79, 35, 7, 59],⟨areaIndex (1,2,5),true,(167729/1000000)⟩⟩, .regular ⟨.polynomial 28,[8, 81, 92, 85, 37],⟨areaIndex (1,2,3),true,(63379/500000)⟩⟩,
   .regular ⟨.polynomial 29,[86, 5, 82, 81, 36],⟨areaIndex (2,4,9),true,(56357/500000)⟩⟩, .regular ⟨.polynomial 5,[82, 77, 81, 15, 24],⟨areaIndex (2,5,7),true,(55487/500000)⟩⟩,
   .regular ⟨.polynomial 30,[2, 5, 92, 87, 59],⟨areaIndex (2,3,7),true,(103753/1000000)⟩⟩, .regular ⟨.polynomial 7,[84, 68, 1, 70, 10],⟨areaIndex (2,5,8),true,(110421/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[94, 6, 92, 7, 20],⟨areaIndex (1,5,7),true,(26971/125000)⟩⟩, .regular ⟨.polynomial 8,[13, 103, 79, 20, 17, 104, 61],⟨areaIndex (0,3,8),true,(118107/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[71, 6, 82, 18, 2, 96, 31],⟨areaIndex (2,5,7),true,(28497/250000)⟩⟩, .regular ⟨.polynomial 33,[78, 36, 6, 97, 89, 95, 41],⟨areaIndex (1,7,9),true,(48379/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(48379/500000)⟩, ⟨areaIndex (2,5,7),true,(28497/250000)⟩, ⟨areaIndex (0,3,8),true,(118107/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(26971/125000)⟩, ⟨areaIndex (2,5,8),true,(110421/1000000)⟩, ⟨areaIndex (2,3,7),true,(103753/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(55487/500000)⟩, ⟨areaIndex (2,4,9),true,(56357/500000)⟩, ⟨areaIndex (1,2,3),true,(63379/500000)⟩,
   ⟨areaIndex (1,2,5),true,(167729/1000000)⟩, ⟨areaIndex (4,5,7),true,(298721/1000000)⟩, ⟨areaIndex (3,5,7),true,(301293/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 10,[19, 10, 48, 96, 116, 35, 65],⟨areaIndex (0,4,7),true,(131211/1000000)⟩⟩, .regular ⟨.polynomial 34,[17, 74, 97, 78, 99, 76, 25],⟨areaIndex (1,5,8),true,(174969/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[115, 75, 110, 86, 47, 43, 62],⟨areaIndex (0,7,8),true,(57779/500000)⟩⟩, .regular ⟨.polynomial 36,[97, 75, 85, 39, 92, 43, 47],⟨areaIndex (4,7,9),true,(13759/125000)⟩⟩,
   .regular ⟨.polynomial 11,[6, 110, 81],⟨areaIndex (0,3,5),true,(304107/1000000)⟩⟩, .regular ⟨.polynomial 37,[2, 110, 76],⟨areaIndex (0,8,9),true,(150779/500000)⟩⟩,
   .regular ⟨.polynomial 38,[71, 104, 9],⟨areaIndex (3,5,7),false,(681403/1000000)⟩⟩, .regular ⟨.polynomial 12,[72, 5, 84],⟨areaIndex (1,3,8),false,(361101/500000)⟩⟩,
   .regular ⟨.polynomial 39,[52, 12, 85],⟨areaIndex (2,3,8),false,(703579/1000000)⟩⟩, .regular ⟨.polynomial 40,[14, 93, 47],⟨areaIndex (2,3,8),true,(156023/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[80, 15, 120, 122, 117, 24, 90],⟨areaIndex (4,7,8),true,(28703/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[80, 99, 10, 123, 29, 101, 90],⟨areaIndex (3,7,9),true,(114691/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(114691/1000000)⟩, ⟨areaIndex (4,7,8),true,(28703/250000)⟩, ⟨areaIndex (2,3,8),true,(156023/500000)⟩,
   ⟨areaIndex (2,3,8),false,(703579/1000000)⟩, ⟨areaIndex (1,3,8),false,(361101/500000)⟩, ⟨areaIndex (3,5,7),false,(681403/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(150779/500000)⟩, ⟨areaIndex (0,3,5),true,(304107/1000000)⟩, ⟨areaIndex (4,7,9),true,(13759/125000)⟩,
   ⟨areaIndex (0,7,8),true,(57779/500000)⟩, ⟨areaIndex (1,5,8),true,(174969/1000000)⟩, ⟨areaIndex (0,4,7),true,(131211/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[80, 87, 118, 119, 42, 108, 15],⟨areaIndex (1,7,8),true,(6937/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[81, 88, 119, 120, 123, 48, 24],⟨areaIndex (3,7,8),true,(120549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[81, 10, 119, 13, 132, 31, 115],⟨areaIndex (1,2,7),true,(11473/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,4,5, true⟩,[80, 26, 18, 113, 79, 58],⟨areaIndex (4,5,7),false,(673353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[8, 2, 3, 114, 117, 106, 28],⟨areaIndex (2,7,9),true,(119741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[80, 13, 17, 113, 40, 124, 11],⟨areaIndex (0,7,8),true,(119543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[80, 89, 18, 5, 34, 98, 97],⟨areaIndex (3,4,7),true,(117057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[63, 96, 23, 9, 113, 79],⟨areaIndex (2,4,8),false,(669441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[11, 6, 104, 25, 138, 39, 43],⟨areaIndex (0,1,7),true,(31357/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[12, 7, 105, 26, 30, 41, 19],⟨areaIndex (1,5,7),true,(238801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[2, 11, 106, 110, 64, 43],⟨areaIndex (3,4,7),false,(32101/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[16, 96, 9, 100, 42, 139, 2],⟨areaIndex (0,1,8),true,(126543/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(126543/1000000)⟩, ⟨areaIndex (3,4,7),false,(32101/125000)⟩, ⟨areaIndex (1,5,7),true,(238801/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(31357/250000)⟩, ⟨areaIndex (2,4,8),false,(669441/1000000)⟩, ⟨areaIndex (3,4,7),true,(117057/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(119543/1000000)⟩, ⟨areaIndex (2,7,9),true,(119741/1000000)⟩, ⟨areaIndex (4,5,7),false,(673353/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(11473/100000)⟩, ⟨areaIndex (3,7,8),true,(120549/1000000)⟩, ⟨areaIndex (1,7,8),true,(6937/62500)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[8, 97, 13, 99, 67, 1],⟨areaIndex (3,4,8),false,(256943/1000000)⟩⟩, .regular ⟨.polynomial 17,[12, 98],⟨areaIndex (1,3,5),true,(355421/500000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 136, 124],⟨areaIndex (0,1,3),true,(77857/250000)⟩⟩, .regular ⟨.polynomial 19,[137, 132, 15],⟨areaIndex (0,3,9),true,(300691/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[10, 133, 99],⟨areaIndex (0,8,9),true,(305543/1000000)⟩⟩, .regular ⟨.polynomial 20,[14, 125, 117],⟨areaIndex (1,2,4),true,(30073/100000)⟩⟩,
   .regular ⟨.polynomial 21,[128, 126, 11],⟨areaIndex (1,3,4),true,(303057/1000000)⟩⟩, .regular ⟨.polynomial 42,[96, 129, 9],⟨areaIndex (3,5,7),false,(65837/100000)⟩⟩,
   .regular ⟨.polynomial 22,[120, 116, 21],⟨areaIndex (2,4,8),true,(75203/250000)⟩⟩, .regular ⟨.polynomial 23,[34, 16, 105],⟨areaIndex (2,5,9),true,(326729/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[118, 17, 105],⟨areaIndex (2,8,9),true,(305741/1000000)⟩⟩, .regular ⟨.polynomial 25,[112, 21, 108],⟨areaIndex (3,5,7),true,(306549/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(306549/1000000)⟩, ⟨areaIndex (2,8,9),true,(305741/1000000)⟩, ⟨areaIndex (2,5,9),true,(326729/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(75203/250000)⟩, ⟨areaIndex (3,5,7),false,(65837/100000)⟩, ⟨areaIndex (1,3,4),true,(303057/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(30073/100000)⟩, ⟨areaIndex (0,8,9),true,(305543/1000000)⟩, ⟨areaIndex (0,3,9),true,(300691/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(77857/250000)⟩, ⟨areaIndex (1,3,5),true,(355421/500000)⟩, ⟨areaIndex (3,4,8),false,(256943/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 26,[111, 25, 109],⟨areaIndex (4,5,7),true,(75203/250000)⟩⟩, .regular ⟨.polynomial 27,[155, 126, 82, 7, 106],⟨areaIndex (1,2,5),true,(84193/500000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 128, 139, 132, 84],⟨areaIndex (1,2,3),true,(127389/1000000)⟩⟩, .regular ⟨.polynomial 29,[133, 5, 129, 128, 83],⟨areaIndex (2,4,9),true,(113819/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[1, 4, 138, 133, 105],⟨areaIndex (2,3,7),true,(104621/1000000)⟩⟩, .regular ⟨.polynomial 43,[134, 114, 42, 118, 9],⟨areaIndex (2,5,8),true,(57067/500000)⟩⟩,
   .regular ⟨.polynomial 8,[11, 148, 124, 18, 16, 149, 106],⟨areaIndex (0,3,8),true,(30077/250000)⟩⟩, .regular ⟨.polynomial 32,[116, 4, 127, 17, 1, 141, 35],⟨areaIndex (2,5,7),true,(61319/500000)⟩⟩,
   .regular ⟨.polynomial 33,[123, 29, 4, 142, 134, 140, 86],⟨areaIndex (1,7,9),true,(3909/40000)⟩⟩, .regular ⟨.polynomial 10,[18, 8, 40, 141, 161, 26, 110],⟨areaIndex (0,4,7),true,(16771/125000)⟩⟩,
   .regular ⟨.polynomial 34,[15, 119, 142, 123, 144, 121, 23],⟨areaIndex (1,5,8),true,(88553/500000)⟩⟩, .regular ⟨.polynomial 36,[141, 119, 129, 30, 136, 35, 91],⟨areaIndex (4,7,9),true,(112177/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(112177/1000000)⟩, ⟨areaIndex (1,5,8),true,(88553/500000)⟩, ⟨areaIndex (0,4,7),true,(16771/125000)⟩,
   ⟨areaIndex (1,7,9),true,(3909/40000)⟩, ⟨areaIndex (2,5,7),true,(61319/500000)⟩, ⟨areaIndex (0,3,8),true,(30077/250000)⟩,
   ⟨areaIndex (2,5,8),true,(57067/500000)⟩, ⟨areaIndex (2,3,7),true,(104621/1000000)⟩, ⟨areaIndex (2,4,9),true,(113819/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(127389/1000000)⟩, ⟨areaIndex (1,2,5),true,(84193/500000)⟩, ⟨areaIndex (4,5,7),true,(75203/250000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 11,[5, 154, 125],⟨areaIndex (0,3,5),true,(76577/250000)⟩⟩, .regular ⟨.polynomial 12,[114, 2, 126],⟨areaIndex (1,3,8),false,(144013/200000)⟩⟩,
   .regular ⟨.polynomial 39,[94, 8, 127],⟨areaIndex (2,3,8),false,(349933/500000)⟩⟩, .regular ⟨.polynomial 40,[10, 135, 37],⟨areaIndex (2,3,8),true,(31817/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[122, 11, 162, 164, 159, 19, 132],⟨areaIndex (4,7,8),true,(115033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[122, 141, 7, 165, 25, 143, 132],⟨areaIndex (3,7,9),true,(114909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[122, 129, 160, 161, 33, 150, 32],⟨areaIndex (1,7,8),true,(57181/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[123, 130, 161, 162, 165, 36, 19],⟨areaIndex (3,7,8),true,(121479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[123, 8, 161, 10, 174, 26, 157],⟨areaIndex (1,2,7),true,(114949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[7, 1, 2, 155, 158, 147, 22],⟨areaIndex (2,7,9),true,(30119/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[121, 10, 13, 154, 34, 165, 29],⟨areaIndex (0,7,8),true,(30173/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[121, 130, 14, 4, 28, 139, 138],⟨areaIndex (3,4,7),true,(117347/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(117347/1000000)⟩, ⟨areaIndex (0,7,8),true,(30173/250000)⟩, ⟨areaIndex (2,7,9),true,(30119/250000)⟩,
   ⟨areaIndex (1,2,7),true,(114949/1000000)⟩, ⟨areaIndex (3,7,8),true,(121479/1000000)⟩, ⟨areaIndex (1,7,8),true,(57181/500000)⟩,
   ⟨areaIndex (3,7,9),true,(114909/1000000)⟩, ⟨areaIndex (4,7,8),true,(115033/1000000)⟩, ⟨areaIndex (2,3,8),true,(31817/100000)⟩,
   ⟨areaIndex (2,3,8),false,(349933/500000)⟩, ⟨areaIndex (1,3,8),false,(144013/200000)⟩, ⟨areaIndex (0,3,5),true,(76577/250000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[104, 137, 18, 8, 154, 120],⟨areaIndex (2,4,8),false,(665347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[10, 5, 145, 20, 179, 34, 37],⟨areaIndex (0,1,7),true,(127039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[11, 6, 146, 21, 24, 36, 15],⟨areaIndex (1,5,7),true,(60443/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[123, 26, 19, 151, 176, 108],⟨areaIndex (0,2,7),true,(95963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[3, 11, 148, 152, 106, 39],⟨areaIndex (3,4,7),false,(64093/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[33, 138, 9, 142, 38, 181, 3],⟨areaIndex (0,1,8),true,(64331/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[34, 139, 10, 143, 109, 1],⟨areaIndex (3,4,8),false,(51153/200000)⟩⟩, .regular ⟨.polynomial 17,[12, 140],⟨areaIndex (1,3,5),true,(178553/250000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 178, 166],⟨areaIndex (0,1,3),true,(313039/1000000)⟩⟩, .regular ⟨.polynomial 19,[179, 174, 15],⟨areaIndex (0,3,9),true,(300909/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[11, 175, 141],⟨areaIndex (0,8,9),true,(76673/250000)⟩⟩, .regular ⟨.polynomial 20,[14, 167, 159],⟨areaIndex (1,2,4),true,(300949/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(300949/1000000)⟩, ⟨areaIndex (0,8,9),true,(76673/250000)⟩, ⟨areaIndex (0,3,9),true,(300909/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(313039/1000000)⟩, ⟨areaIndex (1,3,5),true,(178553/250000)⟩, ⟨areaIndex (3,4,8),false,(51153/200000)⟩,
   ⟨areaIndex (0,1,8),true,(64331/500000)⟩, ⟨areaIndex (3,4,7),false,(64093/250000)⟩, ⟨areaIndex (0,2,7),true,(95963/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(60443/250000)⟩, ⟨areaIndex (0,1,7),true,(127039/1000000)⟩, ⟨areaIndex (2,4,8),false,(665347/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 21,[170, 168, 12],⟨areaIndex (1,3,4),true,(303347/1000000)⟩⟩, .regular ⟨.polynomial 42,[138, 171, 10],⟨areaIndex (3,5,7),false,(655399/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[162, 158, 21],⟨areaIndex (2,4,8),true,(301033/1000000)⟩⟩, .regular ⟨.polynomial 23,[31, 17, 147],⟨areaIndex (2,5,9),true,(168057/500000)⟩⟩,
   .regular ⟨.polynomial 24,[160, 18, 147],⟨areaIndex (2,8,9),true,(76619/250000)⟩⟩, .regular ⟨.polynomial 25,[154, 21, 150],⟨areaIndex (3,5,7),true,(307479/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[153, 25, 151],⟨areaIndex (4,5,7),true,(301033/1000000)⟩⟩, .regular ⟨.polynomial 27,[197, 168, 124, 7, 148],⟨areaIndex (1,2,5),true,(33691/200000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 170, 181, 174, 126],⟨areaIndex (1,2,3),true,(3983/31250)⟩⟩, .regular ⟨.polynomial 29,[175, 5, 171, 170, 125],⟨areaIndex (2,4,9),true,(28761/250000)⟩⟩,
   .regular ⟨.polynomial 30,[1, 4, 180, 175, 147],⟨areaIndex (2,3,7),true,(104761/1000000)⟩⟩, .regular ⟨.polynomial 43,[176, 156, 39, 160, 9],⟨areaIndex (2,5,8),true,(115879/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(115879/1000000)⟩, ⟨areaIndex (2,3,7),true,(104761/1000000)⟩, ⟨areaIndex (2,4,9),true,(28761/250000)⟩,
   ⟨areaIndex (1,2,3),true,(3983/31250)⟩, ⟨areaIndex (1,2,5),true,(33691/200000)⟩, ⟨areaIndex (4,5,7),true,(301033/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(307479/1000000)⟩, ⟨areaIndex (2,8,9),true,(76619/250000)⟩, ⟨areaIndex (2,5,9),true,(168057/500000)⟩,
   ⟨areaIndex (2,4,8),true,(301033/1000000)⟩, ⟨areaIndex (3,5,7),false,(655399/1000000)⟩, ⟨areaIndex (1,3,4),true,(303347/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 8,[11, 190, 166, 18, 16, 191, 148],⟨areaIndex (0,3,8),true,(60459/500000)⟩⟩, .regular ⟨.polynomial 32,[158, 4, 169, 17, 1, 183, 35],⟨areaIndex (2,5,7),true,(123671/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[165, 29, 4, 184, 176, 182, 128],⟨areaIndex (1,7,9),true,(24541/250000)⟩⟩, .regular ⟨.polynomial 10,[18, 8, 38, 183, 203, 27, 152],⟨areaIndex (0,4,7),true,(134961/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[15, 161, 184, 165, 186, 163, 23],⟨areaIndex (1,5,8),true,(22189/125000)⟩⟩, .regular ⟨.polynomial 36,[183, 161, 171, 31, 178, 35, 133],⟨areaIndex (4,7,9),true,(112419/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[5, 196, 167],⟨areaIndex (0,3,5),true,(153459/500000)⟩⟩, .regular ⟨.polynomial 12,[156, 2, 168],⟨areaIndex (1,3,8),false,(719659/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[136, 8, 169],⟨areaIndex (2,3,8),false,(698121/1000000)⟩⟩, .regular ⟨.polynomial 40,[10, 177, 37],⟨areaIndex (2,3,8),true,(7981/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[164, 11, 204, 30, 201, 19, 174],⟨areaIndex (4,7,8),true,(115057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[164, 183, 7, 31, 25, 185, 174],⟨areaIndex (3,7,9),true,(28733/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(28733/250000)⟩, ⟨areaIndex (4,7,8),true,(115057/1000000)⟩, ⟨areaIndex (2,3,8),true,(7981/25000)⟩,
   ⟨areaIndex (2,3,8),false,(698121/1000000)⟩, ⟨areaIndex (1,3,8),false,(719659/1000000)⟩, ⟨areaIndex (0,3,5),true,(153459/500000)⟩,
   ⟨areaIndex (4,7,9),true,(112419/1000000)⟩, ⟨areaIndex (1,5,8),true,(22189/125000)⟩, ⟨areaIndex (0,4,7),true,(134961/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(24541/250000)⟩, ⟨areaIndex (2,5,7),true,(123671/1000000)⟩, ⟨areaIndex (0,3,8),true,(60459/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[164, 171, 202, 203, 34, 192, 33],⟨areaIndex (1,7,8),true,(114911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[165, 172, 203, 204, 207, 37, 19],⟨areaIndex (3,7,8),true,(973/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[165, 8, 203, 10, 216, 26, 199],⟨areaIndex (1,2,7),true,(114973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[7, 1, 2, 197, 200, 189, 22],⟨areaIndex (2,7,9),true,(120587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[163, 10, 13, 196, 34, 207, 29],⟨areaIndex (0,7,8),true,(30277/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[163, 172, 14, 4, 28, 181, 180],⟨areaIndex (3,4,7),true,(5869/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[146, 179, 18, 8, 196, 162],⟨areaIndex (2,4,8),false,(10366/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[10, 5, 187, 20, 221, 34, 37],⟨areaIndex (0,1,7),true,(127663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[11, 6, 188, 21, 24, 36, 15],⟨areaIndex (1,5,7),true,(60629/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[165, 26, 19, 193, 218, 150],⟨areaIndex (0,2,7),true,(24131/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[3, 11, 190, 194, 148, 39],⟨areaIndex (3,4,7),false,(256063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[33, 180, 9, 184, 38, 223, 3],⟨areaIndex (0,1,8),true,(129141/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(129141/1000000)⟩, ⟨areaIndex (3,4,7),false,(256063/1000000)⟩, ⟨areaIndex (0,2,7),true,(24131/250000)⟩,
   ⟨areaIndex (1,5,7),true,(60629/250000)⟩, ⟨areaIndex (0,1,7),true,(127663/1000000)⟩, ⟨areaIndex (2,4,8),false,(10366/15625)⟩,
   ⟨areaIndex (3,4,7),true,(5869/50000)⟩, ⟨areaIndex (0,7,8),true,(30277/250000)⟩, ⟨areaIndex (2,7,9),true,(120587/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(114973/1000000)⟩, ⟨areaIndex (3,7,8),true,(973/8000)⟩, ⟨areaIndex (1,7,8),true,(114911/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[34, 181, 10, 185, 151, 1],⟨areaIndex (3,4,8),false,(127747/500000)⟩⟩, .regular ⟨.polynomial 17,[12, 182],⟨areaIndex (1,3,5),true,(714761/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 220, 208],⟨areaIndex (0,1,3),true,(313663/1000000)⟩⟩, .regular ⟨.polynomial 19,[221, 216, 15],⟨areaIndex (0,3,9),true,(75233/250000)⟩⟩,
   .regular ⟨.polynomial 41,[11, 217, 183],⟨areaIndex (0,8,9),true,(76777/250000)⟩⟩, .regular ⟨.polynomial 20,[14, 209, 201],⟨areaIndex (1,2,4),true,(300973/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[212, 210, 12],⟨areaIndex (1,3,4),true,(15169/50000)⟩⟩, .regular ⟨.polynomial 42,[180, 213, 10],⟨areaIndex (3,5,7),false,(130931/200000)⟩⟩,
   .regular ⟨.polynomial 22,[204, 200, 21],⟨areaIndex (2,4,8),true,(301057/1000000)⟩⟩, .regular ⟨.polynomial 23,[31, 17, 189],⟨areaIndex (2,5,9),true,(168629/500000)⟩⟩,
   .regular ⟨.polynomial 24,[202, 18, 189],⟨areaIndex (2,8,9),true,(306587/1000000)⟩⟩, .regular ⟨.polynomial 25,[196, 21, 192],⟨areaIndex (3,5,7),true,(2461/8000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(2461/8000)⟩, ⟨areaIndex (2,8,9),true,(306587/1000000)⟩, ⟨areaIndex (2,5,9),true,(168629/500000)⟩,
   ⟨areaIndex (2,4,8),true,(301057/1000000)⟩, ⟨areaIndex (3,5,7),false,(130931/200000)⟩, ⟨areaIndex (1,3,4),true,(15169/50000)⟩,
   ⟨areaIndex (1,2,4),true,(300973/1000000)⟩, ⟨areaIndex (0,8,9),true,(76777/250000)⟩, ⟨areaIndex (0,3,9),true,(75233/250000)⟩,
   ⟨areaIndex (0,1,3),true,(313663/1000000)⟩, ⟨areaIndex (1,3,5),true,(714761/1000000)⟩, ⟨areaIndex (3,4,8),false,(127747/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 26,[195, 25, 193],⟨areaIndex (4,5,7),true,(301057/1000000)⟩⟩, .regular ⟨.polynomial 27,[239, 210, 166, 7, 190],⟨areaIndex (1,2,5),true,(168463/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 212, 223, 216, 168],⟨areaIndex (1,2,3),true,(127463/1000000)⟩⟩, .regular ⟨.polynomial 29,[217, 5, 213, 212, 167],⟨areaIndex (2,4,9),true,(57597/500000)⟩⟩,
   .regular ⟨.polynomial 30,[1, 4, 222, 217, 189],⟨areaIndex (2,3,7),true,(52391/500000)⟩⟩, .regular ⟨.polynomial 43,[218, 198, 39, 202, 9],⟨areaIndex (2,5,8),true,(116157/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[199, 3, 210, 16, 0, 224, 34],⟨areaIndex (2,5,7),true,(123849/1000000)⟩⟩, .regular ⟨.polynomial 33,[206, 28, 3, 225, 217, 223, 169],⟨areaIndex (1,7,9),true,(98217/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[17, 7, 37, 224, 244, 26, 193],⟨areaIndex (0,4,7),true,(135219/1000000)⟩⟩, .regular ⟨.polynomial 34,[14, 202, 225, 206, 227, 204, 22],⟨areaIndex (1,5,8),true,(88869/500000)⟩⟩,
   .regular ⟨.polynomial 36,[224, 202, 212, 30, 219, 34, 174],⟨areaIndex (4,7,9),true,(1757/15625)⟩⟩, .regular ⟨.polynomial 12,[196, 1, 208],⟨areaIndex (1,3,8),false,(719433/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(719433/1000000)⟩, ⟨areaIndex (4,7,9),true,(1757/15625)⟩, ⟨areaIndex (1,5,8),true,(88869/500000)⟩,
   ⟨areaIndex (0,4,7),true,(135219/1000000)⟩, ⟨areaIndex (1,7,9),true,(98217/1000000)⟩, ⟨areaIndex (2,5,7),true,(123849/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(116157/1000000)⟩, ⟨areaIndex (2,3,7),true,(52391/500000)⟩, ⟨areaIndex (2,4,9),true,(57597/500000)⟩,
   ⟨areaIndex (1,2,3),true,(127463/1000000)⟩, ⟨areaIndex (1,2,5),true,(168463/1000000)⟩, ⟨areaIndex (4,5,7),true,(301057/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 39,[176, 6, 209],⟨areaIndex (2,3,8),false,(697843/1000000)⟩⟩, .regular ⟨.polynomial 40,[8, 217, 35],⟨areaIndex (2,3,8),true,(319407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[204, 9, 244, 28, 241, 17, 214],⟨areaIndex (4,7,8),true,(115059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[204, 223, 6, 29, 23, 225, 214],⟨areaIndex (3,7,9),true,(22987/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[204, 211, 242, 243, 32, 232, 31],⟨areaIndex (1,7,8),true,(4603/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[205, 212, 243, 244, 247, 35, 17],⟨areaIndex (3,7,8),true,(121647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[205, 7, 243, 9, 256, 24, 239],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[7, 1, 2, 237, 240, 229, 20],⟨areaIndex (2,7,9),true,(12061/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[203, 9, 12, 236, 32, 247, 27],⟨areaIndex (0,7,8),true,(60609/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[203, 212, 13, 4, 26, 221, 220],⟨areaIndex (3,4,7),true,(14673/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[186, 219, 16, 8, 236, 202],⟨areaIndex (2,4,8),false,(663117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[10, 5, 227, 18, 261, 32, 35],⟨areaIndex (0,1,7),true,(127833/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(127833/1000000)⟩, ⟨areaIndex (2,4,8),false,(663117/1000000)⟩, ⟨areaIndex (3,4,7),true,(14673/125000)⟩,
   ⟨areaIndex (0,7,8),true,(60609/500000)⟩, ⟨areaIndex (2,7,9),true,(12061/100000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩,
   ⟨areaIndex (3,7,8),true,(121647/1000000)⟩, ⟨areaIndex (1,7,8),true,(4603/40000)⟩, ⟨areaIndex (3,7,9),true,(22987/200000)⟩,
   ⟨areaIndex (4,7,8),true,(115059/1000000)⟩, ⟨areaIndex (2,3,8),true,(319407/1000000)⟩, ⟨areaIndex (2,3,8),false,(697843/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[11, 6, 228, 19, 22, 34, 14],⟨areaIndex (1,5,7),true,(242659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[2, 10, 229, 233, 187, 36],⟨areaIndex (3,4,7),false,(128001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[30, 219, 8, 223, 35, 262, 2],⟨areaIndex (0,1,8),true,(25859/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[31, 220, 9, 224, 190, 1],⟨areaIndex (3,4,8),false,(63857/250000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 221],⟨areaIndex (1,3,5),true,(28597/40000)⟩⟩, .regular ⟨.polynomial 18,[5, 259, 247],⟨areaIndex (0,1,3),true,(313833/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[9, 255, 221],⟨areaIndex (0,8,9),true,(153609/500000)⟩⟩, .regular ⟨.polynomial 20,[12, 247, 239],⟨areaIndex (1,2,4),true,(12039/40000)⟩⟩,
   .regular ⟨.polynomial 21,[250, 248, 10],⟨areaIndex (1,3,4),true,(37923/125000)⟩⟩, .regular ⟨.polynomial 42,[218, 251, 8],⟨areaIndex (3,5,7),false,(40907/62500)⟩⟩,
   .regular ⟨.polynomial 22,[242, 238, 19],⟨areaIndex (2,4,8),true,(301059/1000000)⟩⟩, .regular ⟨.polynomial 23,[28, 15, 227],⟨areaIndex (2,5,9),true,(337459/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(337459/1000000)⟩, ⟨areaIndex (2,4,8),true,(301059/1000000)⟩, ⟨areaIndex (3,5,7),false,(40907/62500)⟩,
   ⟨areaIndex (1,3,4),true,(37923/125000)⟩, ⟨areaIndex (1,2,4),true,(12039/40000)⟩, ⟨areaIndex (0,8,9),true,(153609/500000)⟩,
   ⟨areaIndex (0,1,3),true,(313833/1000000)⟩, ⟨areaIndex (1,3,5),true,(28597/40000)⟩, ⟨areaIndex (3,4,8),false,(63857/250000)⟩,
   ⟨areaIndex (0,1,8),true,(25859/200000)⟩, ⟨areaIndex (3,4,7),false,(128001/500000)⟩, ⟨areaIndex (1,5,7),true,(242659/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 24,[240, 16, 227],⟨areaIndex (2,8,9),true,(30661/100000)⟩⟩, .regular ⟨.polynomial 25,[234, 19, 230],⟨areaIndex (3,5,7),true,(307647/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[276, 247, 203, 6, 227],⟨areaIndex (1,2,5),true,(10529/62500)⟩⟩, .regular ⟨.polynomial 28,[7, 249, 260, 253, 205],⟨areaIndex (1,2,3),true,(15933/125000)⟩⟩,
   .regular ⟨.polynomial 29,[254, 4, 250, 249, 204],⟨areaIndex (2,4,9),true,(5761/50000)⟩⟩, .regular ⟨.polynomial 30,[1, 3, 259, 254, 226],⟨areaIndex (2,3,7),true,(20957/200000)⟩⟩,
   .regular ⟨.polynomial 43,[255, 235, 35, 239, 8],⟨areaIndex (2,5,8),true,(7263/62500)⟩⟩, .regular ⟨.polynomial 32,[236, 3, 247, 14, 0, 261, 31],⟨areaIndex (2,5,7),true,(30979/250000)⟩⟩,
   .regular ⟨.polynomial 33,[243, 25, 3, 262, 254, 260, 206],⟨areaIndex (1,7,9),true,(3929/40000)⟩⟩, .regular ⟨.polynomial 34,[12, 238, 261, 242, 263, 240, 19],⟨areaIndex (1,5,8),true,(88891/500000)⟩⟩,
   .regular ⟨.polynomial 36,[260, 238, 248, 26, 255, 30, 210],⟨areaIndex (4,7,9),true,(112453/1000000)⟩⟩, .regular ⟨.polynomial 12,[232, 1, 244],⟨areaIndex (1,3,8),false,(719389/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(719389/1000000)⟩, ⟨areaIndex (4,7,9),true,(112453/1000000)⟩, ⟨areaIndex (1,5,8),true,(88891/500000)⟩,
   ⟨areaIndex (1,7,9),true,(3929/40000)⟩, ⟨areaIndex (2,5,7),true,(30979/250000)⟩, ⟨areaIndex (2,5,8),true,(7263/62500)⟩,
   ⟨areaIndex (2,3,7),true,(20957/200000)⟩, ⟨areaIndex (2,4,9),true,(5761/50000)⟩, ⟨areaIndex (1,2,3),true,(15933/125000)⟩,
   ⟨areaIndex (1,2,5),true,(10529/62500)⟩, ⟨areaIndex (3,5,7),true,(307647/1000000)⟩, ⟨areaIndex (2,8,9),true,(30661/100000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 39,[212, 5, 245],⟨areaIndex (2,3,8),false,(10903/15625)⟩⟩, .regular ⟨.polynomial 40,[7, 253, 31],⟨areaIndex (2,3,8),true,(39929/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[238, 245, 276, 277, 26, 266, 25],⟨areaIndex (1,7,8),true,(115113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[239, 246, 277, 278, 281, 29, 13],⟨areaIndex (3,7,8),true,(2433/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 0, 1, 270, 273, 262, 15],⟨areaIndex (2,7,9),true,(60307/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[236, 6, 8, 269, 26, 280, 22],⟨areaIndex (0,7,8),true,(121251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[236, 245, 9, 3, 21, 254, 253],⟨areaIndex (3,4,7),true,(23477/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[219, 252, 12, 5, 269, 235],⟨areaIndex (2,4,8),false,(663061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[7, 4, 260, 14, 294, 26, 29],⟨areaIndex (0,1,7),true,(63941/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[8, 5, 261, 15, 18, 28, 11],⟨areaIndex (1,5,7),true,(121347/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[2, 43, 262, 266, 220, 30],⟨areaIndex (3,4,7),false,(63997/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[25, 252, 7, 256, 29, 295, 2],⟨areaIndex (0,1,8),true,(64667/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(64667/500000)⟩, ⟨areaIndex (3,4,7),false,(63997/250000)⟩, ⟨areaIndex (1,5,7),true,(121347/500000)⟩,
   ⟨areaIndex (0,1,7),true,(63941/500000)⟩, ⟨areaIndex (2,4,8),false,(663061/1000000)⟩, ⟨areaIndex (3,4,7),true,(23477/200000)⟩,
   ⟨areaIndex (0,7,8),true,(121251/1000000)⟩, ⟨areaIndex (2,7,9),true,(60307/500000)⟩, ⟨areaIndex (3,7,8),true,(2433/20000)⟩,
   ⟨areaIndex (1,7,8),true,(115113/1000000)⟩, ⟨areaIndex (2,3,8),true,(39929/125000)⟩, ⟨areaIndex (2,3,8),false,(10903/15625)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 17,[9, 253],⟨areaIndex (1,3,5),true,(714963/1000000)⟩⟩, .regular ⟨.polynomial 18,[4, 291, 279],⟨areaIndex (0,1,3),true,(156941/500000)⟩⟩,
   .regular ⟨.polynomial 41,[8, 287, 253],⟨areaIndex (0,8,9),true,(307251/1000000)⟩⟩, .regular ⟨.polynomial 21,[281, 279, 8],⟨areaIndex (1,3,4),true,(60677/200000)⟩⟩,
   .regular ⟨.polynomial 42,[249, 282, 6],⟨areaIndex (3,5,7),false,(654477/1000000)⟩⟩, .regular ⟨.polynomial 23,[21, 12, 257],⟨areaIndex (2,5,9),true,(33753/100000)⟩⟩,
   .regular ⟨.polynomial 24,[270, 13, 257],⟨areaIndex (2,8,9),true,(153307/500000)⟩⟩, .regular ⟨.polynomial 25,[264, 15, 260],⟨areaIndex (3,5,7),true,(6153/20000)⟩⟩,
   .regular ⟨.polynomial 29,[282, 2, 278, 277, 232],⟨areaIndex (2,4,9),true,(115229/1000000)⟩⟩, .regular ⟨.polynomial 30,[29, 1, 287, 282, 254],⟨areaIndex (2,3,7),true,(52393/500000)⟩⟩,
   .regular ⟨.polynomial 43,[283, 263, 26, 267, 5],⟨areaIndex (2,5,8),true,(1816/15625)⟩⟩, .regular ⟨.polynomial 32,[264, 31, 275, 10, 0, 289, 23],⟨areaIndex (2,5,7),true,(12393/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(12393/100000)⟩, ⟨areaIndex (2,5,8),true,(1816/15625)⟩, ⟨areaIndex (2,3,7),true,(52393/500000)⟩,
   ⟨areaIndex (2,4,9),true,(115229/1000000)⟩, ⟨areaIndex (3,5,7),true,(6153/20000)⟩, ⟨areaIndex (2,8,9),true,(153307/500000)⟩,
   ⟨areaIndex (2,5,9),true,(33753/100000)⟩, ⟨areaIndex (3,5,7),false,(654477/1000000)⟩, ⟨areaIndex (1,3,4),true,(60677/200000)⟩,
   ⟨areaIndex (0,8,9),true,(307251/1000000)⟩, ⟨areaIndex (0,1,3),true,(156941/500000)⟩, ⟨areaIndex (1,3,5),true,(714963/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 33,[271, 53, 3, 290, 282, 288, 234],⟨areaIndex (1,7,9),true,(24557/250000)⟩⟩, .regular ⟨.polynomial 34,[9, 266, 289, 270, 291, 268, 14],⟨areaIndex (1,5,8),true,(2778/15625)⟩⟩,
   .regular ⟨.polynomial 12,[259, 0, 271],⟨areaIndex (1,3,8),false,(719379/1000000)⟩⟩, .regular ⟨.polynomial 39,[239, 4, 272],⟨areaIndex (2,3,8),false,(43611/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[264, 271, 302, 303, 19, 292, 18],⟨areaIndex (1,7,8),true,(115123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[2, 25, 0, 295, 298, 287, 10],⟨areaIndex (2,7,9),true,(24123/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[261, 31, 5, 294, 18, 305, 15],⟨areaIndex (0,7,8),true,(6063/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[3, 27, 283, 9, 317, 17, 19],⟨areaIndex (0,1,7),true,(25579/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[4, 28, 284, 10, 41, 19, 6],⟨areaIndex (1,5,7),true,(121351/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[16, 274, 29, 278, 19, 317, 1],⟨areaIndex (0,1,8),true,(25869/200000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 312, 300],⟨areaIndex (0,1,3),true,(62779/200000)⟩⟩, .regular ⟨.polynomial 41,[4, 308, 274],⟨areaIndex (0,8,9),true,(15363/50000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(15363/50000)⟩, ⟨areaIndex (0,1,3),true,(62779/200000)⟩, ⟨areaIndex (0,1,8),true,(25869/200000)⟩,
   ⟨areaIndex (1,5,7),true,(121351/500000)⟩, ⟨areaIndex (0,1,7),true,(25579/200000)⟩, ⟨areaIndex (0,7,8),true,(6063/50000)⟩,
   ⟨areaIndex (2,7,9),true,(24123/200000)⟩, ⟨areaIndex (1,7,8),true,(115123/1000000)⟩, ⟨areaIndex (2,3,8),false,(43611/62500)⟩,
   ⟨areaIndex (1,3,8),false,(719379/1000000)⟩, ⟨areaIndex (1,5,8),true,(2778/15625)⟩, ⟨areaIndex (1,7,9),true,(24557/250000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 42,[269, 302, 3],⟨areaIndex (3,5,7),false,(654469/1000000)⟩⟩, .regular ⟨.polynomial 23,[13, 7, 277],⟨areaIndex (2,5,9),true,(67509/200000)⟩⟩,
   .regular ⟨.polynomial 29,[300, 0, 296, 295, 250],⟨areaIndex (2,4,9),true,(115231/1000000)⟩⟩, .regular ⟨.polynomial 43,[300, 280, 15, 284, 2],⟨areaIndex (2,5,8),true,(116227/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[287, 69, 1, 306, 298, 304, 250],⟨areaIndex (1,7,9),true,(98229/1000000)⟩⟩, .regular ⟨.polynomial 39,[253, 1, 286],⟨areaIndex (2,3,8),false,(697773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[273, 43, 1, 306, 8, 317, 6],⟨areaIndex (0,7,8),true,(60631/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[1, 39, 295, 21, 329, 8, 9],⟨areaIndex (0,1,7),true,(127899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[7, 285, 40, 289, 9, 328, 0],⟨areaIndex (0,1,8),true,(32337/250000)⟩⟩, .regular ⟨.polynomial 41,[2, 318, 284],⟨areaIndex (0,8,9),true,(153631/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[277, 47, 5, 310, 1, 321, 0],⟨areaIndex (0,7,8),true,(121263/1000000)⟩⟩, .regular ⟨.polynomial 41,[0, 320, 286],⟨areaIndex (0,8,9),true,(307263/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(307263/1000000)⟩, ⟨areaIndex (0,7,8),true,(121263/1000000)⟩, ⟨areaIndex (0,8,9),true,(153631/500000)⟩,
   ⟨areaIndex (0,1,8),true,(32337/250000)⟩, ⟨areaIndex (0,1,7),true,(127899/1000000)⟩, ⟨areaIndex (0,7,8),true,(60631/500000)⟩,
   ⟨areaIndex (2,3,8),false,(697773/1000000)⟩, ⟨areaIndex (1,7,9),true,(98229/1000000)⟩, ⟨areaIndex (2,5,8),true,(116227/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(115231/1000000)⟩, ⟨areaIndex (2,5,9),true,(67509/200000)⟩, ⟨areaIndex (3,5,7),false,(654469/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(307263/1000000)⟩, ⟨areaIndex (2,4,8),true,(301059/1000000)⟩]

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
  have hsub : exported.all (state22.contains) = true := by decide +kernel
  intro e he
  exact hb23 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpStage1
