module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppppppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppppppmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(341761/500000)), ((21139/200000),(589857/1000000)), ((457237/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((457237/1000000),(881577/1000000)), ((88409/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((281823/1000000),(788577/1000000)), ((119863/1000000),(626253/1000000)), ((21133/200000),(140899/250000)), ((10339/31250),(448587/500000)), ((71/100),(1)), ((119863/1000000),(10856/15625))]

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
   Bracket.fact (0,7,9) true, Bracket.fact (1,4,7) false, Bracket.fact (5,8,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(13444436747/15625000000)⟩, ⟨areaIndex (2,4,9),false,(542763/1000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(957476959/1000000000)⟩, ⟨areaIndex (2,3,4),false,(542763/1000000)⟩, ⟨areaIndex (1,5,9),false,(3024188109/3125000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,9),false,(346725160087/500000000000)⟩, ⟨areaIndex (0,1,9),false,(345082484767/500000000000)⟩, ⟨areaIndex (0,1,3),false,(407671031323/500000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(59732467597/500000000000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(457237/1000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (13444436747/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (542763/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (957476959/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (542763/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (3024188109/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (346725160087/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (345082484767/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (407671031323/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (59732467597/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (457237/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,5,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,5,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,5,7,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,1,2,7,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,1,7,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 7 2 3 5 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 8 1 4 5 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 3 2 5 7 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 3 4 5 7 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 5 2 7 8 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 7 2 3 5 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 8 1 5 7 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 9 1 3 5 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 4 8 2 3 5 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 5 9 1 2 3 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 5 9 1 3 4 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,1,3,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,1,7,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,2,7,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,4,5,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,5,8,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (1,3,4,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,4,7,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,3,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def terms33 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (0,1,9) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (2,4,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,8,9) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (5,7,9) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨9,2,3,4,8⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 0 8 2 3 4 5

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 0 8 2 3 5 9

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 0 8 3 4 5 9

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 1 7 2 3 4 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 1 9 0 2 5 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 2 7 3 4 5 9

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 5 8 2 3 4 9

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 7 8 3 4 5 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (2,3,5,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (2,3,5,9)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (3,4,5,9)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (3,5,7,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def terms57 : SignedPoly := [((1),[(4,8,9),(4,7,9)]), ((-1023/1000),[(4,8,9)]), ((-1023/1000),[(4,7,8)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 8) (c := 0) (d := 7) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   clause33_holds S hbox hs,
   clause34_holds S hbox hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   clause57_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 30, 28],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 29, 25],⟨areaIndex (5,7,9),false,(168611/250000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 29, 15],⟨areaIndex (2,8,9),false,(168611/250000)⟩⟩, .regular ⟨.polynomial 3,[59, 38, 58, 45, 13],⟨areaIndex (1,2,5),true,(1657/15625)⟩⟩,
   .regular ⟨.polynomial 4,[38, 30, 36, 35, 7],⟨areaIndex (2,4,9),true,(153243/1000000)⟩⟩, .regular ⟨.polynomial 5,[32, 29, 31, 30, 2],⟨areaIndex (2,5,7),true,(2713/25000)⟩⟩,
   .regular ⟨.polynomial 6,[39, 27, 38, 29, 10],⟨areaIndex (3,5,9),true,(2107/15625)⟩⟩, .regular ⟨.polynomial 7,[3, 21, 42, 1, 7],⟨areaIndex (1,5,7),true,(60957/500000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 21, 43, 23, 6],⟨areaIndex (1,5,8),true,(112507/1000000)⟩⟩, .regular ⟨.polynomial 9,[40, 2, 35, 32, 12],⟨areaIndex (4,5,9),true,(165149/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[41, 25, 4, 26, 9],⟨areaIndex (2,5,8),true,(53649/500000)⟩⟩, .regular ⟨.polynomial 11,[42, 24, 0, 1, 11],⟨areaIndex (4,5,8),true,(23901/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(23901/250000)⟩, ⟨areaIndex (2,5,8),true,(53649/500000)⟩, ⟨areaIndex (4,5,9),true,(165149/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(112507/1000000)⟩, ⟨areaIndex (1,5,7),true,(60957/500000)⟩, ⟨areaIndex (3,5,9),true,(2107/15625)⟩,
   ⟨areaIndex (2,5,7),true,(2713/25000)⟩, ⟨areaIndex (2,4,9),true,(153243/1000000)⟩, ⟨areaIndex (1,2,5),true,(1657/15625)⟩,
   ⟨areaIndex (2,8,9),false,(168611/250000)⟩, ⟨areaIndex (5,7,9),false,(168611/250000)⟩, ⟨areaIndex (4,5,7),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[6, 25, 38, 27, 10],⟨areaIndex (2,5,8),true,(5533/50000)⟩⟩, .regular ⟨.polynomial 13,[45, 3, 39, 34, 14],⟨areaIndex (3,5,9),true,(147211/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[47, 60, 0, 65, 46, 62, 14],⟨areaIndex (0,3,7),true,(100973/1000000)⟩⟩, .regular ⟨.polynomial 15,[5, 68, 50, 64, 51, 62, 21],⟨areaIndex (0,8,9),true,(60033/500000)⟩⟩,
   .regular ⟨.polynomial 16,[10, 54, 30, 61, 42, 55, 23],⟨areaIndex (2,7,9),true,(101579/1000000)⟩⟩, .regular ⟨.polynomial 17,[34, 55, 31, 58, 7, 56, 24],⟨areaIndex (4,7,9),true,(120329/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[43, 53, 30, 14, 1, 9, 15],⟨areaIndex (1,5,7),true,(3977/31250)⟩⟩, .regular ⟨.polynomial 19,[5, 63, 45, 58, 51, 0, 22],⟨areaIndex (1,7,9),true,(23517/250000)⟩⟩,
   .regular ⟨.polynomial 20,[34, 63, 0, 7, 55, 45, 17],⟨areaIndex (1,5,7),true,(74801/500000)⟩⟩, .regular ⟨.polynomial 21,[41, 63, 0, 53, 60, 47, 28],⟨areaIndex (2,7,9),true,(52719/500000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 51, 48, 44, 54, 10, 25],⟨areaIndex (4,8,9),true,(11959/100000)⟩⟩, .regular ⟨.polynomial 23,[68, 37, 62, 49, 67, 9, 28],⟨areaIndex (2,3,7),true,(26913/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(26913/250000)⟩, ⟨areaIndex (4,8,9),true,(11959/100000)⟩, ⟨areaIndex (2,7,9),true,(52719/500000)⟩,
   ⟨areaIndex (1,5,7),true,(74801/500000)⟩, ⟨areaIndex (1,7,9),true,(23517/250000)⟩, ⟨areaIndex (1,5,7),true,(3977/31250)⟩,
   ⟨areaIndex (4,7,9),true,(120329/1000000)⟩, ⟨areaIndex (2,7,9),true,(101579/1000000)⟩, ⟨areaIndex (0,8,9),true,(60033/500000)⟩,
   ⟨areaIndex (0,3,7),true,(100973/1000000)⟩, ⟨areaIndex (3,5,9),true,(147211/1000000)⟩, ⟨areaIndex (2,5,8),true,(5533/50000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[65, 38, 61, 10, 63, 14, 29],⟨areaIndex (3,4,7),true,(110453/1000000)⟩⟩, .regular ⟨.polynomial 25,[79, 10, 64],⟨areaIndex (0,1,3),true,(286973/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[80, 72, 6],⟨areaIndex (0,1,9),true,(70017/250000)⟩⟩, .regular ⟨.polynomial 27,[78, 73, 5],⟨areaIndex (0,2,9),true,(145719/500000)⟩⟩,
   .regular ⟨.polynomial 28,[77, 75, 16],⟨areaIndex (0,4,5),true,(70401/250000)⟩⟩, .regular ⟨.polynomial 29,[76, 13, 42],⟨areaIndex (0,5,9),true,(153033/500000)⟩⟩,
   .regular ⟨.polynomial 30,[69, 67, 5],⟨areaIndex (1,3,4),true,(296453/1000000)⟩⟩, .regular ⟨.polynomial 31,[68, 11, 13],⟨areaIndex (1,4,9),true,(307397/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 57, 50],⟨areaIndex (2,3,8),true,(73413/250000)⟩⟩, .regular ⟨.polynomial 33,[64],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 33,[29],⟨areaIndex (2,4,5),false,(846757/1000000)⟩⟩, .regular ⟨.polynomial 34,[25],⟨areaIndex (2,5,9),false,(834851/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(834851/1000000)⟩, ⟨areaIndex (2,4,5),false,(846757/1000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩,
   ⟨areaIndex (2,3,8),true,(73413/250000)⟩, ⟨areaIndex (1,4,9),true,(307397/1000000)⟩, ⟨areaIndex (1,3,4),true,(296453/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(153033/500000)⟩, ⟨areaIndex (0,4,5),true,(70401/250000)⟩, ⟨areaIndex (0,2,9),true,(145719/500000)⟩,
   ⟨areaIndex (0,1,9),true,(70017/250000)⟩, ⟨areaIndex (0,1,3),true,(286973/1000000)⟩, ⟨areaIndex (3,4,7),true,(110453/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[62],⟨areaIndex (4,5,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 35,[8],⟨areaIndex (0,2,5),true,(70401/250000)⟩⟩,
   .regular ⟨.polynomial 36,[61],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 37,[70],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[51, 79, 25, 94, 12, 82, 72],⟨areaIndex (2,7,9),true,(57817/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[51, 21, 87, 95, 91, 10, 62],⟨areaIndex (3,4,7),true,(62011/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[51, 1, 88, 93, 91, 71, 19],⟨areaIndex (4,7,8),true,(12151/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[51, 31, 90, 92, 17, 12, 83],⟨areaIndex (1,3,8),true,(67379/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,9, false⟩,[52, 32, 91, 93, 17, 12, 79],⟨areaIndex (1,8,9),true,(332957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[53, 33, 92, 94, 30, 3, 65],⟨areaIndex (3,7,8),true,(125073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, false⟩,[54, 34, 93, 95, 92, 28, 60],⟨areaIndex (7,8,9),true,(118569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[54, 67, 26, 86, 89, 79, 73],⟨areaIndex (2,7,9),true,(149447/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(149447/1000000)⟩, ⟨areaIndex (7,8,9),true,(118569/1000000)⟩, ⟨areaIndex (3,7,8),true,(125073/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(332957/1000000)⟩, ⟨areaIndex (1,3,8),true,(67379/200000)⟩, ⟨areaIndex (4,7,8),true,(12151/100000)⟩,
   ⟨areaIndex (3,4,7),true,(62011/500000)⟩, ⟨areaIndex (2,7,9),true,(57817/500000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(70401/250000)⟩, ⟨areaIndex (4,5,9),false,(153/500)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[55, 67, 39, 4, 90, 80, 74],⟨areaIndex (2,8,9),true,(297483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[54, 62, 4, 40, 18, 72, 70],⟨areaIndex (3,4,8),true,(112551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[11, 69, 37, 17, 11],⟨areaIndex (2,3,8),false,(35167/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[12, 70, 38, 18, 17, 72, 14],⟨areaIndex (4,8,9),false,(6433/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,9, false⟩,[1, 6, 77, 28, 18, 73, 0],⟨areaIndex (4,7,9),false,(245791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[18, 41, 40, 82, 18],⟨areaIndex (2,4,8),false,(640493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[0, 11, 79, 84, 85, 41],⟨areaIndex (2,5,7),true,(116837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,5, true⟩,[19, 69, 7, 0, 20, 18],⟨areaIndex (4,5,7),false,(619501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,5,9, false⟩,[20, 70, 8, 1, 20],⟨areaIndex (5,7,9),false,(568567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[21, 70, 8, 44, 113, 112, 30],⟨areaIndex (0,1,8),true,(23559/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[22, 71, 9, 45, 22],⟨areaIndex (2,8,9),false,(631191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[23, 72, 10, 46, 90, 49],⟨areaIndex (4,5,8),true,(62/625)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(62/625)⟩, ⟨areaIndex (2,8,9),false,(631191/1000000)⟩, ⟨areaIndex (0,1,8),true,(23559/200000)⟩,
   ⟨areaIndex (5,7,9),false,(568567/1000000)⟩, ⟨areaIndex (4,5,7),false,(619501/1000000)⟩, ⟨areaIndex (2,5,7),true,(116837/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(640493/1000000)⟩, ⟨areaIndex (4,7,9),false,(245791/1000000)⟩, ⟨areaIndex (4,8,9),false,(6433/25000)⟩,
   ⟨areaIndex (2,3,8),false,(35167/50000)⟩, ⟨areaIndex (3,4,8),true,(112551/1000000)⟩, ⟨areaIndex (2,8,9),true,(297483/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[1, 13, 12, 85, 116, 2, 33],⟨areaIndex (0,1,7),true,(126433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[2, 14, 13, 86, 23, 108, 31],⟨areaIndex (0,5,7),true,(79911/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[3, 15, 14, 87, 49, 88],⟨areaIndex (2,5,7),true,(25691/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[7, 78, 20, 3, 115, 25, 114],⟨areaIndex (0,2,8),true,(5771/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[7, 17, 77, 79, 1, 90],⟨areaIndex (2,5,8),true,(2102/15625)⟩⟩, .regular ⟨.polynomial 38,[4, 111, 45],⟨areaIndex (0,1,9),true,(313501/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[96, 91, 23],⟨areaIndex (2,4,8),true,(30751/100000)⟩⟩, .regular ⟨.polynomial 1,[31, 4, 19],⟨areaIndex (5,7,9),false,(556949/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[32, 3, 81],⟨areaIndex (2,8,9),false,(607323/1000000)⟩⟩, .regular ⟨.polynomial 40,[94, 21, 22],⟨areaIndex (2,8,9),true,(45127/125000)⟩⟩,
   .regular ⟨.polynomial 41,[85, 83, 23],⟨areaIndex (5,7,9),true,(304569/1000000)⟩⟩, .regular ⟨.polynomial 4,[105, 97, 103, 102, 32],⟨areaIndex (2,4,9),true,(40443/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(40443/250000)⟩, ⟨areaIndex (5,7,9),true,(304569/1000000)⟩, ⟨areaIndex (2,8,9),true,(45127/125000)⟩,
   ⟨areaIndex (2,8,9),false,(607323/1000000)⟩, ⟨areaIndex (5,7,9),false,(556949/1000000)⟩, ⟨areaIndex (2,4,8),true,(30751/100000)⟩,
   ⟨areaIndex (0,1,9),true,(313501/1000000)⟩, ⟨areaIndex (2,5,8),true,(2102/15625)⟩, ⟨areaIndex (0,2,8),true,(5771/31250)⟩,
   ⟨areaIndex (2,5,7),true,(25691/200000)⟩, ⟨areaIndex (0,5,7),true,(79911/500000)⟩, ⟨areaIndex (0,1,7),true,(126433/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 5,[7, 24, 98, 97, 3],⟨areaIndex (2,5,7),true,(8711/62500)⟩⟩, .regular ⟨.polynomial 6,[106, 94, 105, 96, 33],⟨areaIndex (3,5,9),true,(119593/500000)⟩⟩,
   .regular ⟨.polynomial 42,[105, 95, 2, 97, 37],⟨areaIndex (2,3,4),true,(260087/1000000)⟩⟩, .regular ⟨.polynomial 42,[106, 96, 3, 98, 35],⟨areaIndex (4,5,9),true,(260087/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[36, 39, 4, 99, 97],⟨areaIndex (2,4,5),false,(845067/1000000)⟩⟩, .regular ⟨.polynomial 43,[10, 98, 5, 27, 37],⟨areaIndex (4,8,9),true,(478/3125)⟩⟩,
   .regular ⟨.polynomial 9,[109, 4, 104, 101, 41],⟨areaIndex (2,3,5),true,(753389/1000000)⟩⟩, .regular ⟨.polynomial 9,[40, 42, 105, 102, 110],⟨areaIndex (3,5,9),false,(306917/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[111, 93, 15, 4, 44],⟨areaIndex (4,5,8),true,(5961/50000)⟩⟩, .regular ⟨.polynomial 12,[8, 94, 107, 96, 13],⟨areaIndex (2,5,8),true,(69579/500000)⟩⟩,
   .regular ⟨.polynomial 13,[114, 6, 108, 103, 2],⟨areaIndex (2,4,9),true,(289101/1000000)⟩⟩, .regular ⟨.polynomial 13,[115, 7, 109, 104, 49],⟨areaIndex (3,5,9),true,(289967/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(289967/1000000)⟩, ⟨areaIndex (2,4,9),true,(289101/1000000)⟩, ⟨areaIndex (2,5,8),true,(69579/500000)⟩,
   ⟨areaIndex (4,5,8),true,(5961/50000)⟩, ⟨areaIndex (3,5,9),false,(306917/1000000)⟩, ⟨areaIndex (2,3,5),true,(753389/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(478/3125)⟩, ⟨areaIndex (2,4,5),false,(845067/1000000)⟩, ⟨areaIndex (4,5,9),true,(260087/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(260087/1000000)⟩, ⟨areaIndex (3,5,9),true,(119593/500000)⟩, ⟨areaIndex (2,5,7),true,(8711/62500)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 13,[50, 4, 110, 105, 8],⟨areaIndex (2,3,9),false,(56471/500000)⟩⟩, .regular ⟨.polynomial 13,[51, 5, 117, 9, 111],⟨areaIndex (3,4,9),false,(50237/500000)⟩⟩,
   .regular ⟨.polynomial 44,[118, 8, 16, 107, 52],⟨areaIndex (3,8,9),true,(9763/62500)⟩⟩, .regular ⟨.polynomial 45,[12, 134, 110, 23, 8, 136, 10],⟨areaIndex (0,3,8),true,(8241/62500)⟩⟩,
   .regular ⟨.polynomial 46,[4, 24, 114, 0, 120, 135, 49],⟨areaIndex (0,8,9),true,(84733/500000)⟩⟩, .regular ⟨.polynomial 47,[112, 0, 5, 138, 110, 136, 52],⟨areaIndex (0,3,8),true,(20987/125000)⟩⟩,
   .regular ⟨.polynomial 48,[111, 134, 7, 129, 122, 127, 50],⟨areaIndex (1,7,9),true,(144393/1000000)⟩⟩, .regular ⟨.polynomial 49,[53, 0, 18, 25, 29, 133, 96],⟨areaIndex (0,2,7),true,(102527/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[115, 44, 8, 122, 113, 19, 55],⟨areaIndex (2,3,7),true,(87953/500000)⟩⟩, .regular ⟨.polynomial 22,[9, 26, 119, 43, 125, 12, 54],⟨areaIndex (4,8,9),true,(98327/500000)⟩⟩,
   .regular ⟨.polynomial 51,[19, 107, 115, 12, 126, 13, 60],⟨areaIndex (3,5,8),true,(39393/250000)⟩⟩, .regular ⟨.polynomial 52,[118, 48, 11, 52, 116, 110, 58],⟨areaIndex (3,7,8),true,(179443/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(179443/1000000)⟩, ⟨areaIndex (3,5,8),true,(39393/250000)⟩, ⟨areaIndex (4,8,9),true,(98327/500000)⟩,
   ⟨areaIndex (2,3,7),true,(87953/500000)⟩, ⟨areaIndex (0,2,7),true,(102527/1000000)⟩, ⟨areaIndex (1,7,9),true,(144393/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(20987/125000)⟩, ⟨areaIndex (0,8,9),true,(84733/500000)⟩, ⟨areaIndex (0,3,8),true,(8241/62500)⟩,
   ⟨areaIndex (3,8,9),true,(9763/62500)⟩, ⟨areaIndex (3,4,9),false,(50237/500000)⟩, ⟨areaIndex (2,3,9),false,(56471/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 53,[57, 14, 1],⟨areaIndex (2,3,8),false,(61027/100000)⟩⟩, .regular ⟨.polynomial 54,[12, 123, 13],⟨areaIndex (2,3,5),true,(34841/40000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 123, 2],⟨areaIndex (2,3,8),true,(448349/1000000)⟩⟩, .regular ⟨.polynomial 55,[122, 13, 15],⟨areaIndex (4,5,9),true,(282493/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[5, 4, 115],⟨areaIndex (3,5,7),true,(86003/200000)⟩⟩, .regular ⟨.polynomial 33,[18],⟨areaIndex (2,4,5),false,(710899/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[2],⟨areaIndex (2,5,9),false,(717507/1000000)⟩⟩, .support 57 ⟨areaIndex (4,8,9), areaIndex (4,7,9), areaIndex (4,7,8), (1023/1000)⟩ [9, 50] ⟨areaIndex (4,7,8),true,(37351/250000)⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[113, 56, 150, 12, 14, 5, 17],⟨areaIndex (3,7,8),true,(98953/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[66, 4, 32, 12, 136, 128],⟨areaIndex (4,5,7),true,(343321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[67, 11, 24, 7, 137, 129],⟨areaIndex (4,5,8),true,(33709/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[10, 2, 132, 14, 9, 25],⟨areaIndex (2,5,7),true,(10803/62500)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(10803/62500)⟩, ⟨areaIndex (4,5,8),true,(33709/250000)⟩, ⟨areaIndex (4,5,7),true,(343321/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(98953/500000)⟩, ⟨areaIndex (4,7,8),true,(37351/250000)⟩, ⟨areaIndex (2,5,9),false,(717507/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(710899/1000000)⟩, ⟨areaIndex (3,5,7),true,(86003/200000)⟩, ⟨areaIndex (4,5,9),true,(282493/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(448349/1000000)⟩, ⟨areaIndex (2,3,5),true,(34841/40000)⟩, ⟨areaIndex (2,3,8),false,(61027/100000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[6, 2, 0, 138, 25, 134],⟨areaIndex (2,7,9),true,(161081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[7, 3, 1, 139, 7],⟨areaIndex (4,5,7),false,(445051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[8, 3, 28, 43, 8],⟨areaIndex (2,4,8),false,(87381/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[0, 7, 136, 141, 142, 29],⟨areaIndex (2,5,7),true,(88673/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,2,5, false⟩,[9, 41, 3, 0, 9],⟨areaIndex (2,5,7),false,(251857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,9, true⟩,[10, 42, 4, 1, 30, 13],⟨areaIndex (4,7,9),true,(93069/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,5,9, false⟩,[11, 43, 5, 2, 11],⟨areaIndex (5,7,9),false,(9477/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[12, 128, 45, 33, 146, 15],⟨areaIndex (4,5,8),true,(144741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,7,9, false⟩,[6, 131, 12, 0, 2, 45],⟨areaIndex (7,8,9),true,(7057/50000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,7, true⟩,[2, 0, 130, 132, 4, 8],⟨areaIndex (2,7,8),false,(88763/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,7,8),false,(88763/1000000)⟩, ⟨areaIndex (7,8,9),true,(7057/50000)⟩, ⟨areaIndex (4,5,8),true,(144741/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(9477/25000)⟩, ⟨areaIndex (4,7,9),true,(93069/500000)⟩, ⟨areaIndex (2,5,7),false,(251857/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(88673/500000)⟩, ⟨areaIndex (2,4,8),false,(87381/200000)⟩, ⟨areaIndex (4,5,7),false,(445051/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(161081/1000000)⟩] ++ state8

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
  exact false_of_endpoints (l := 143) (u := 0)
    (index := areaIndex (2,7,8)) (low := (93/1000))
    (high := (88763/1000000)) hb10
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppppppmpStage0
