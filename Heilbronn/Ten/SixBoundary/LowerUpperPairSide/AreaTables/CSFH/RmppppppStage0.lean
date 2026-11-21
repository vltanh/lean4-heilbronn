module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpppppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppppppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(341761/500000)), ((21139/200000),(589857/1000000)), ((45169/100000),(881577/1000000)), ((83193/200000),(907/1000)), ((45169/100000),(881577/1000000)), ((436341/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((541/3125),(788577/1000000)), ((119863/1000000),(543/800)), ((21133/200000),(580613/1000000)), ((10339/31250),(448587/500000)), ((71/100),(1)), ((119863/1000000),(10856/15625))]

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
   Bracket.fact (0,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(1347089039/1562500000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(95799283/100000000)⟩,
   ⟨areaIndex (2,3,4),false,(54831/100000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,9),false,(346725160087/500000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(440267532403/500000000000)⟩, ⟨areaIndex (0,1,9),false,(345082484767/500000000000)⟩, ⟨areaIndex (0,1,3),false,(407671031323/500000000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(454853/3125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(59732467597/500000000000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(45169/100000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (1347089039/1562500000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (95799283/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (54831/100000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (454853/3125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (59732467597/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (45169/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 7 2 3 5 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 2 5 0 3 4 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 7 9 0 1 3 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,1,3,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,3,5,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (1,3,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def terms15 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation19 : Relation := .fan (0,1,9) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (0,2,9) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (2,4,8) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (2,5,9) 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .fan (2,8,9) 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .fan (3,5,7) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨9,2,3,4,8⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 0 4 2 3 5 9

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 2 5 0 3 7 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 7 8 1 2 3 5

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 7 9 0 2 3 5

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 7 9 2 3 4 5

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (1,3,7,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (2,3,5,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (2,3,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (2,4,5,7)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (2,5,7,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def terms43 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation45 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (4,5,7) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   clause15_holds S hbox hs,
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   clause43_holds S hbox hs,
   clause44_holds S hs,
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 32, 26],⟨areaIndex (3,5,7),false,(771993/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 29, 27],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 27, 17],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 3,[32, 27, 31, 28, 0],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[37, 24, 34, 26, 7],⟨areaIndex (3,5,9),true,(33371/250000)⟩⟩, .regular ⟨.polynomial 5,[59, 34, 52, 46, 9],⟨areaIndex (0,2,5),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 6,[47, 25, 44, 2, 8],⟨areaIndex (1,5,7),true,(103311/1000000)⟩⟩, .regular ⟨.polynomial 7,[45, 19, 0, 25, 6],⟨areaIndex (1,5,8),true,(96049/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[37, 20, 4, 23, 6],⟨areaIndex (2,5,8),true,(106857/1000000)⟩⟩, .regular ⟨.polynomial 9,[42, 52, 4, 60, 39, 54, 9],⟨areaIndex (0,3,7),true,(99293/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[59, 1, 31, 4, 56, 43, 11],⟨areaIndex (0,3,8),true,(2463/25000)⟩⟩, .regular ⟨.polynomial 11,[49, 54, 59, 46, 65, 28, 22],⟨areaIndex (5,7,9),true,(12159/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(12159/100000)⟩, ⟨areaIndex (0,3,8),true,(2463/25000)⟩, ⟨areaIndex (0,3,7),true,(99293/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(106857/1000000)⟩, ⟨areaIndex (1,5,8),true,(96049/1000000)⟩, ⟨areaIndex (1,5,7),true,(103311/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(25661/250000)⟩, ⟨areaIndex (3,5,9),true,(33371/250000)⟩, ⟨areaIndex (2,5,7),true,(105223/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (4,5,7),false,(695577/1000000)⟩, ⟨areaIndex (3,5,7),false,(771993/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[65, 2, 49],⟨areaIndex (0,1,3),true,(285293/1000000)⟩⟩, .regular ⟨.polynomial 13,[2, 57, 31],⟨areaIndex (0,3,5),true,(7113/25000)⟩⟩,
   .regular ⟨.polynomial 14,[19, 6, 32],⟨areaIndex (1,3,8),false,(400561/500000)⟩⟩, .regular ⟨.polynomial 15,[44],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 16,[63],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 17,[39],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 18,[47],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[30, 56, 9, 72, 69, 59, 49],⟨areaIndex (2,7,9),true,(22843/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[30, 55, 63, 73, 69, 59, 40],⟨areaIndex (3,4,7),true,(103647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[28, 1, 64, 72, 67, 48, 34],⟨areaIndex (4,7,8),true,(14743/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[28, 37, 66, 68, 12, 1, 41],⟨areaIndex (3,7,8),true,(60677/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, false⟩,[29, 38, 67, 69, 66, 37, 11],⟨areaIndex (7,8,9),true,(48213/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(48213/500000)⟩, ⟨areaIndex (3,7,8),true,(60677/500000)⟩, ⟨areaIndex (4,7,8),true,(14743/125000)⟩,
   ⟨areaIndex (3,4,7),true,(103647/1000000)⟩, ⟨areaIndex (2,7,9),true,(22843/200000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩,
   ⟨areaIndex (1,3,8),false,(400561/500000)⟩, ⟨areaIndex (0,3,5),true,(7113/25000)⟩, ⟨areaIndex (0,1,3),true,(285293/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[9, 1, 60, 61, 64, 54, 47],⟨areaIndex (2,7,9),true,(3581/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[7, 43, 16, 56, 80, 12, 79],⟨areaIndex (0,1,8),true,(57827/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[8, 44, 17, 57, 68, 31],⟨areaIndex (1,3,8),false,(762451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[9, 45, 18, 58, 9],⟨areaIndex (2,3,8),false,(707143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[10, 46, 19, 59, 62, 29],⟨areaIndex (2,4,8),false,(673371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[1, 6, 53, 61, 84, 16, 3],⟨areaIndex (0,1,7),true,(30317/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[2, 7, 54, 62, 71, 68, 22],⟨areaIndex (1,5,7),true,(172441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[3, 8, 55, 63, 64, 22],⟨areaIndex (2,5,7),true,(26331/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[33, 48, 0, 60, 14, 54],⟨areaIndex (3,5,7),false,(345923/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[34, 49, 1, 61, 63, 53, 28],⟨areaIndex (3,7,9),true,(9727/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[35, 50, 2, 62, 35],⟨areaIndex (4,5,7),false,(683253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[6, 13, 59, 63, 64, 26],⟨areaIndex (2,5,7),true,(110607/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(110607/1000000)⟩, ⟨areaIndex (4,5,7),false,(683253/1000000)⟩, ⟨areaIndex (3,7,9),true,(9727/100000)⟩,
   ⟨areaIndex (3,5,7),false,(345923/500000)⟩, ⟨areaIndex (2,5,7),true,(26331/250000)⟩, ⟨areaIndex (1,5,7),true,(172441/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(30317/250000)⟩, ⟨areaIndex (2,4,8),false,(673371/1000000)⟩, ⟨areaIndex (2,3,8),false,(707143/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(762451/1000000)⟩, ⟨areaIndex (0,1,8),true,(57827/500000)⟩, ⟨areaIndex (2,7,9),true,(3581/31250)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 48, 13, 54, 74, 5],⟨areaIndex (1,5,8),true,(116469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[2, 49, 15, 52, 66, 1],⟨areaIndex (2,5,8),true,(109517/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[8, 81, 73],⟨areaIndex (0,1,9),true,(76817/250000)⟩⟩, .regular ⟨.polynomial 20,[90, 82, 14],⟨areaIndex (0,2,9),true,(18787/62500)⟩⟩,
   .regular ⟨.polynomial 1,[41, 68, 4],⟨areaIndex (4,5,7),false,(67797/100000)⟩⟩, .regular ⟨.polynomial 21,[69, 65, 19],⟨areaIndex (2,4,8),true,(37993/125000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 17, 30],⟨areaIndex (2,5,9),true,(346789/1000000)⟩⟩, .regular ⟨.polynomial 23,[67, 18, 19],⟨areaIndex (2,8,9),true,(152009/500000)⟩⟩,
   .regular ⟨.polynomial 24,[62, 21, 56],⟨areaIndex (3,5,7),true,(153677/500000)⟩⟩, .regular ⟨.polynomial 25,[100, 78, 28, 87, 54],⟨areaIndex (1,2,5),true,(20553/200000)⟩⟩,
   .regular ⟨.polynomial 26,[80, 3, 76, 75, 28],⟨areaIndex (2,4,9),true,(58219/500000)⟩⟩, .regular ⟨.polynomial 3,[76, 71, 75, 9, 18],⟨areaIndex (2,5,7),true,(55487/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(55487/500000)⟩, ⟨areaIndex (2,4,9),true,(58219/500000)⟩, ⟨areaIndex (1,2,5),true,(20553/200000)⟩,
   ⟨areaIndex (3,5,7),true,(153677/500000)⟩, ⟨areaIndex (2,8,9),true,(152009/500000)⟩, ⟨areaIndex (2,5,9),true,(346789/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(37993/125000)⟩, ⟨areaIndex (4,5,7),false,(67797/100000)⟩, ⟨areaIndex (0,2,9),true,(18787/62500)⟩,
   ⟨areaIndex (0,1,9),true,(76817/250000)⟩, ⟨areaIndex (2,5,8),true,(109517/1000000)⟩, ⟨areaIndex (1,5,8),true,(116469/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 27,[90, 3, 85, 81, 53],⟨areaIndex (2,3,7),true,(1881/20000)⟩⟩, .regular ⟨.polynomial 4,[82, 69, 79, 71, 30],⟨areaIndex (3,5,9),true,(119593/500000)⟩⟩,
   .regular ⟨.polynomial 28,[102, 70, 99, 3, 31],⟨areaIndex (0,4,9),true,(11421/62500)⟩⟩, .regular ⟨.polynomial 29,[80, 71, 4, 73, 32],⟨areaIndex (4,5,9),true,(246309/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 72, 5, 73, 33],⟨areaIndex (4,8,9),true,(127763/1000000)⟩⟩, .regular ⟨.polynomial 8,[82, 65, 5, 68, 12],⟨areaIndex (2,5,8),true,(110421/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[14, 74, 3, 84, 38],⟨areaIndex (0,3,9),true,(146893/1000000)⟩⟩, .regular ⟨.polynomial 32,[85, 2, 11, 75, 39],⟨areaIndex (3,8,9),true,(131227/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[6, 108, 13, 105, 86, 103, 38],⟨areaIndex (0,4,9),true,(967/5000)⟩⟩, .regular ⟨.polynomial 10,[106, 3, 78, 40, 103, 90, 58],⟨areaIndex (0,3,8),true,(117607/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[24, 41, 101, 91, 3, 10, 58],⟨areaIndex (0,3,7),true,(1957/15625)⟩⟩, .regular ⟨.polynomial 35,[101, 71, 97, 83, 13, 36, 41],⟨areaIndex (1,7,8),true,(18889/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(18889/200000)⟩, ⟨areaIndex (0,3,7),true,(1957/15625)⟩, ⟨areaIndex (0,3,8),true,(117607/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(967/5000)⟩, ⟨areaIndex (3,8,9),true,(131227/1000000)⟩, ⟨areaIndex (0,3,9),true,(146893/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(110421/1000000)⟩, ⟨areaIndex (4,8,9),true,(127763/1000000)⟩, ⟨areaIndex (4,5,9),true,(246309/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(11421/62500)⟩, ⟨areaIndex (3,5,9),true,(119593/500000)⟩, ⟨areaIndex (2,3,7),true,(1881/20000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[93, 103, 46, 35, 43, 26, 69],⟨areaIndex (5,7,9),true,(70573/500000)⟩⟩, .regular ⟨.polynomial 37,[95, 0, 83, 36, 90, 27, 43],⟨areaIndex (4,7,9),true,(20921/200000)⟩⟩,
   .regular ⟨.polynomial 12,[32, 3, 99],⟨areaIndex (0,1,3),true,(84879/250000)⟩⟩, .regular ⟨.polynomial 13,[5, 107, 81],⟨areaIndex (0,3,5),true,(303607/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[101, 4, 41],⟨areaIndex (1,3,8),true,(308799/1000000)⟩⟩, .regular ⟨.polynomial 39,[47, 11, 83],⟨areaIndex (2,3,8),false,(703579/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[17, 90, 43],⟨areaIndex (2,3,8),true,(77101/250000)⟩⟩, .regular ⟨.polynomial 41,[68, 95, 19],⟨areaIndex (4,5,7),false,(677603/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[20, 43, 7],⟨areaIndex (2,5,9),true,(45839/125000)⟩⟩, .regular ⟨.polynomial 43,[17],⟨areaIndex (2,5,9),false,(753691/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[1],⟨areaIndex (4,5,9),false,(79161/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[82, 108, 12, 41, 31, 111, 101],⟨areaIndex (2,7,9),true,(58339/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(58339/500000)⟩, ⟨areaIndex (4,5,9),false,(79161/125000)⟩, ⟨areaIndex (2,5,9),false,(753691/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(45839/125000)⟩, ⟨areaIndex (4,5,7),false,(677603/1000000)⟩, ⟨areaIndex (2,3,8),true,(77101/250000)⟩,
   ⟨areaIndex (2,3,8),false,(703579/1000000)⟩, ⟨areaIndex (1,3,8),true,(308799/1000000)⟩, ⟨areaIndex (0,3,5),true,(303607/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(84879/250000)⟩, ⟨areaIndex (4,7,9),true,(20921/200000)⟩, ⟨areaIndex (5,7,9),true,(70573/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[82, 107, 115, 42, 14, 7, 16],⟨areaIndex (3,7,8),true,(145763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[80, 1, 116, 124, 9, 106, 23],⟨areaIndex (3,5,7),true,(311021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[81, 2, 117, 125, 121, 103, 22],⟨areaIndex (4,5,7),true,(6237/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[82, 3, 118, 126, 121, 33, 22],⟨areaIndex (4,7,8),true,(1968/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, false⟩,[82, 91, 120, 122, 119, 14, 15],⟨areaIndex (7,8,9),true,(100161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[82, 3, 46, 114, 119, 110],⟨areaIndex (2,3,7),true,(47197/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[51, 5, 18, 115, 118, 108, 34],⟨areaIndex (2,7,9),true,(59369/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[61, 97, 25, 12, 134, 16, 133],⟨areaIndex (0,1,8),true,(123011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[62, 98, 26, 13, 114, 81],⟨areaIndex (2,4,8),false,(669441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[15, 8, 105, 3, 35, 119, 44],⟨areaIndex (1,5,7),true,(182753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[83, 7, 34, 110, 64, 104],⟨areaIndex (3,5,7),false,(685437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[84, 8, 35, 111, 113, 103, 33],⟨areaIndex (3,7,9),true,(108421/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(108421/1000000)⟩, ⟨areaIndex (3,5,7),false,(685437/1000000)⟩, ⟨areaIndex (1,5,7),true,(182753/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(669441/1000000)⟩, ⟨areaIndex (0,1,8),true,(123011/1000000)⟩, ⟨areaIndex (2,7,9),true,(59369/500000)⟩,
   ⟨areaIndex (2,3,7),true,(47197/500000)⟩, ⟨areaIndex (7,8,9),true,(100161/1000000)⟩, ⟨areaIndex (4,7,8),true,(1968/15625)⟩,
   ⟨areaIndex (4,5,7),true,(6237/20000)⟩, ⟨areaIndex (3,5,7),true,(311021/1000000)⟩, ⟨areaIndex (3,7,8),true,(145763/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[85, 99, 30, 42, 68, 14],⟨areaIndex (2,8,9),false,(618107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[86, 100, 31, 43, 115, 105, 35],⟨areaIndex (3,8,9),true,(717/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[5, 10, 110, 114, 115, 32],⟨areaIndex (2,5,7),true,(111751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[2, 10, 8, 111, 142, 7, 48],⟨areaIndex (0,1,7),true,(131003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[5, 100, 15, 106, 25, 142, 0],⟨areaIndex (0,1,8),true,(131603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[21, 101, 13, 104, 118, 2],⟨areaIndex (2,5,8),true,(27647/250000)⟩⟩,
   .regular ⟨.polynomial 44,[30, 102],⟨areaIndex (1,3,5),true,(138859/200000)⟩⟩, .regular ⟨.polynomial 20,[142, 134, 12],⟨areaIndex (0,2,9),true,(152369/500000)⟩⟩,
   .regular ⟨.polynomial 1,[93, 120, 5],⟨areaIndex (4,5,7),false,(338413/500000)⟩⟩, .regular ⟨.polynomial 21,[121, 117, 17],⟨areaIndex (2,4,8),true,(19497/62500)⟩⟩,
   .regular ⟨.polynomial 22,[7, 15, 33],⟨areaIndex (2,5,9),true,(74327/200000)⟩⟩, .regular ⟨.polynomial 24,[113, 22, 107],⟨areaIndex (3,5,7),true,(331763/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(331763/1000000)⟩, ⟨areaIndex (2,5,9),true,(74327/200000)⟩, ⟨areaIndex (2,4,8),true,(19497/62500)⟩,
   ⟨areaIndex (4,5,7),false,(338413/500000)⟩, ⟨areaIndex (0,2,9),true,(152369/500000)⟩, ⟨areaIndex (1,3,5),true,(138859/200000)⟩,
   ⟨areaIndex (2,5,8),true,(27647/250000)⟩, ⟨areaIndex (0,1,8),true,(131603/1000000)⟩, ⟨areaIndex (0,1,7),true,(131003/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(111751/1000000)⟩, ⟨areaIndex (3,8,9),true,(717/5000)⟩, ⟨areaIndex (2,8,9),false,(618107/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 45,[50, 126, 136, 129, 26],⟨areaIndex (1,2,3),true,(19663/200000)⟩⟩, .regular ⟨.polynomial 46,[51, 50, 137, 126, 27],⟨areaIndex (1,2,4),true,(10151/100000)⟩⟩,
   .regular ⟨.polynomial 26,[132, 3, 128, 127, 80],⟨areaIndex (2,4,9),true,(59841/500000)⟩⟩, .regular ⟨.polynomial 3,[128, 123, 127, 9, 18],⟨areaIndex (2,5,7),true,(55887/500000)⟩⟩,
   .regular ⟨.polynomial 27,[3, 4, 137, 133, 105],⟨areaIndex (2,3,7),true,(98123/1000000)⟩⟩, .regular ⟨.polynomial 29,[130, 121, 2, 123, 30],⟨areaIndex (2,3,4),true,(119491/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[131, 122, 3, 124, 83],⟨areaIndex (4,5,9),true,(49459/200000)⟩⟩, .regular ⟨.polynomial 8,[132, 115, 3, 118, 10],⟨areaIndex (2,5,8),true,(55359/500000)⟩⟩,
   .regular ⟨.polynomial 31,[12, 124, 47, 134, 88],⟨areaIndex (0,3,9),true,(75697/500000)⟩⟩, .regular ⟨.polynomial 33,[55, 157, 10, 154, 135, 152, 87],⟨areaIndex (0,4,9),true,(3073/15625)⟩⟩,
   .regular ⟨.polynomial 10,[155, 2, 127, 89, 152, 139, 107],⟨areaIndex (0,3,8),true,(7353/62500)⟩⟩, .regular ⟨.polynomial 34,[23, 90, 150, 140, 2, 7, 37],⟨areaIndex (0,3,7),true,(148221/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(148221/1000000)⟩, ⟨areaIndex (0,3,8),true,(7353/62500)⟩, ⟨areaIndex (0,4,9),true,(3073/15625)⟩,
   ⟨areaIndex (0,3,9),true,(75697/500000)⟩, ⟨areaIndex (2,5,8),true,(55359/500000)⟩, ⟨areaIndex (4,5,9),true,(49459/200000)⟩,
   ⟨areaIndex (2,3,4),true,(119491/1000000)⟩, ⟨areaIndex (2,3,7),true,(98123/1000000)⟩, ⟨areaIndex (2,5,7),true,(55887/500000)⟩,
   ⟨areaIndex (2,4,9),true,(59841/500000)⟩, ⟨areaIndex (1,2,4),true,(10151/100000)⟩, ⟨areaIndex (1,2,3),true,(19663/200000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 35,[11, 120, 17, 132, 62, 35, 90],⟨areaIndex (1,7,8),true,(48893/500000)⟩⟩, .regular ⟨.polynomial 36,[142, 152, 45, 30, 92, 25, 118],⟨areaIndex (5,7,9),true,(9287/62500)⟩⟩,
   .regular ⟨.polynomial 37,[8, 0, 132, 31, 139, 26, 92],⟨areaIndex (4,7,9),true,(11471/100000)⟩⟩, .regular ⟨.polynomial 12,[23, 3, 148],⟨areaIndex (0,1,3),true,(5816/15625)⟩⟩,
   .regular ⟨.polynomial 13,[5, 156, 130],⟨areaIndex (0,3,5),true,(9489/31250)⟩⟩, .regular ⟨.polynomial 38,[150, 4, 40],⟨areaIndex (1,3,8),true,(336549/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[96, 10, 132],⟨areaIndex (2,3,8),false,(351641/500000)⟩⟩, .regular ⟨.polynomial 40,[14, 139, 42],⟨areaIndex (2,3,8),true,(168443/500000)⟩⟩,
   .regular ⟨.polynomial 42,[16, 37, 6],⟨areaIndex (2,5,9),true,(11847/31250)⟩⟩, .regular ⟨.polynomial 15,[18],⟨areaIndex (2,4,5),false,(440159/500000)⟩⟩,
   .regular ⟨.polynomial 43,[15],⟨areaIndex (2,5,9),false,(150541/200000)⟩⟩, .regular ⟨.polynomial 43,[2],⟨areaIndex (4,5,9),false,(19403/31250)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(19403/31250)⟩, ⟨areaIndex (2,5,9),false,(150541/200000)⟩, ⟨areaIndex (2,4,5),false,(440159/500000)⟩,
   ⟨areaIndex (2,5,9),true,(11847/31250)⟩, ⟨areaIndex (2,3,8),true,(168443/500000)⟩, ⟨areaIndex (2,3,8),false,(351641/500000)⟩,
   ⟨areaIndex (1,3,8),true,(336549/1000000)⟩, ⟨areaIndex (0,3,5),true,(9489/31250)⟩, ⟨areaIndex (0,1,3),true,(5816/15625)⟩,
   ⟨areaIndex (4,7,9),true,(11471/100000)⟩, ⟨areaIndex (5,7,9),true,(9287/62500)⟩, ⟨areaIndex (1,7,8),true,(48893/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[130, 155, 163, 32, 13, 6, 34],⟨areaIndex (3,7,8),true,(152033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[130, 20, 13, 172, 167, 27, 142],⟨areaIndex (4,7,8),true,(2029/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[129, 43, 165, 173, 169, 151, 19],⟨areaIndex (4,5,7),true,(39079/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, false⟩,[129, 138, 167, 169, 166, 12, 13],⟨areaIndex (7,8,9),true,(20453/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[129, 28, 42, 161, 164, 154, 7],⟨areaIndex (2,7,9),true,(119871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[107, 143, 21, 9, 28, 130],⟨areaIndex (1,3,8),false,(757691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[108, 144, 22, 10, 24, 8],⟨areaIndex (2,4,8),false,(668007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[12, 6, 151, 26, 182, 15, 38],⟨areaIndex (0,1,7),true,(135309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 5, 28, 156, 110, 150],⟨areaIndex (3,5,7),false,(171053/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 6, 29, 157, 159, 149, 79],⟨areaIndex (3,7,9),true,(108443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[12, 7, 30, 158, 12],⟨areaIndex (4,5,7),false,(84443/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[13, 146, 27, 37, 161, 151, 81],⟨areaIndex (3,8,9),true,(72401/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(72401/500000)⟩, ⟨areaIndex (4,5,7),false,(84443/125000)⟩, ⟨areaIndex (3,7,9),true,(108443/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(171053/250000)⟩, ⟨areaIndex (0,1,7),true,(135309/1000000)⟩, ⟨areaIndex (2,4,8),false,(668007/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(757691/1000000)⟩, ⟨areaIndex (2,7,9),true,(119871/1000000)⟩, ⟨areaIndex (7,8,9),true,(20453/200000)⟩,
   ⟨areaIndex (4,5,7),true,(39079/125000)⟩, ⟨areaIndex (4,7,8),true,(2029/15625)⟩, ⟨areaIndex (3,7,8),true,(152033/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[5, 10, 156, 160, 161, 28],⟨areaIndex (2,5,7),true,(3501/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 145, 12, 151, 21, 187, 5],⟨areaIndex (0,1,8),true,(136703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[3, 146, 12, 149, 163, 1],⟨areaIndex (2,5,8),true,(110963/1000000)⟩⟩, .regular ⟨.polynomial 44,[26, 147],⟨areaIndex (1,3,5),true,(174409/250000)⟩⟩,
   .regular ⟨.polynomial 20,[187, 179, 11],⟨areaIndex (0,2,9),true,(305871/1000000)⟩⟩, .regular ⟨.polynomial 1,[19, 165, 4],⟨areaIndex (4,5,7),false,(337643/500000)⟩⟩,
   .regular ⟨.polynomial 21,[166, 162, 16],⟨areaIndex (2,4,8),true,(19741/62500)⟩⟩, .regular ⟨.polynomial 22,[6, 14, 29],⟨areaIndex (2,5,9),true,(76099/200000)⟩⟩,
   .regular ⟨.polynomial 23,[164, 15, 16],⟨areaIndex (2,8,9),true,(4924/15625)⟩⟩, .regular ⟨.polynomial 24,[159, 20, 153],⟨areaIndex (3,5,7),true,(338033/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[157, 20, 154],⟨areaIndex (4,5,7),true,(19741/62500)⟩⟩, .regular ⟨.polynomial 48,[198, 172, 126, 45, 151],⟨areaIndex (1,2,5),true,(105337/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(105337/1000000)⟩, ⟨areaIndex (4,5,7),true,(19741/62500)⟩, ⟨areaIndex (3,5,7),true,(338033/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(4924/15625)⟩, ⟨areaIndex (2,5,9),true,(76099/200000)⟩, ⟨areaIndex (2,4,8),true,(19741/62500)⟩,
   ⟨areaIndex (4,5,7),false,(337643/500000)⟩, ⟨areaIndex (0,2,9),true,(305871/1000000)⟩, ⟨areaIndex (1,3,5),true,(174409/250000)⟩,
   ⟨areaIndex (2,5,8),true,(110963/1000000)⟩, ⟨areaIndex (0,1,8),true,(136703/1000000)⟩, ⟨areaIndex (2,5,7),true,(3501/31250)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 45,[0, 174, 184, 177, 25],⟨areaIndex (1,2,3),true,(98761/1000000)⟩⟩, .regular ⟨.polynomial 46,[1, 46, 185, 174, 26],⟨areaIndex (1,2,4),true,(20499/200000)⟩⟩,
   .regular ⟨.polynomial 26,[44, 6, 176, 175, 128],⟨areaIndex (2,4,9),true,(121287/1000000)⟩⟩, .regular ⟨.polynomial 3,[176, 171, 175, 12, 20],⟨areaIndex (2,5,7),true,(112067/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[3, 6, 185, 181, 153],⟨areaIndex (2,3,7),true,(49449/500000)⟩⟩, .regular ⟨.polynomial 29,[178, 169, 2, 171, 29],⟨areaIndex (2,3,4),true,(30529/250000)⟩⟩,
   .regular ⟨.polynomial 29,[179, 170, 3, 172, 131],⟨areaIndex (4,5,9),true,(247783/1000000)⟩⟩, .regular ⟨.polynomial 8,[180, 163, 3, 166, 13],⟨areaIndex (2,5,8),true,(111011/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 172, 46, 182, 136],⟨areaIndex (0,3,9),true,(152733/1000000)⟩⟩, .regular ⟨.polynomial 33,[103, 205, 13, 202, 183, 200, 135],⟨areaIndex (0,4,9),true,(197839/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[203, 2, 175, 137, 200, 187, 36],⟨areaIndex (0,3,8),true,(3683/31250)⟩⟩, .regular ⟨.polynomial 34,[25, 138, 198, 188, 2, 7, 36],⟨areaIndex (0,3,7),true,(74341/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(74341/500000)⟩, ⟨areaIndex (0,3,8),true,(3683/31250)⟩, ⟨areaIndex (0,4,9),true,(197839/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(152733/1000000)⟩, ⟨areaIndex (2,5,8),true,(111011/1000000)⟩, ⟨areaIndex (4,5,9),true,(247783/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(30529/250000)⟩, ⟨areaIndex (2,3,7),true,(49449/500000)⟩, ⟨areaIndex (2,5,7),true,(112067/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(121287/1000000)⟩, ⟨areaIndex (1,2,4),true,(20499/200000)⟩, ⟨areaIndex (1,2,3),true,(98761/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 35,[11, 168, 20, 180, 12, 35, 138],⟨areaIndex (1,7,8),true,(24829/250000)⟩⟩, .regular ⟨.polynomial 36,[190, 200, 44, 32, 140, 27, 166],⟨areaIndex (5,7,9),true,(29799/200000)⟩⟩,
   .regular ⟨.polynomial 37,[8, 0, 180, 33, 187, 28, 140],⟨areaIndex (4,7,9),true,(115327/1000000)⟩⟩, .regular ⟨.polynomial 12,[31, 3, 196],⟨areaIndex (0,1,3),true,(376991/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[5, 204, 178],⟨areaIndex (0,3,5),true,(18991/62500)⟩⟩, .regular ⟨.polynomial 38,[198, 4, 40],⟨areaIndex (1,3,8),true,(344349/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[144, 10, 180],⟨areaIndex (2,3,8),false,(702989/1000000)⟩⟩, .regular ⟨.polynomial 40,[14, 187, 42],⟨areaIndex (2,3,8),true,(343931/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[16, 39, 6],⟨areaIndex (2,5,9),true,(380933/1000000)⟩⟩, .regular ⟨.polynomial 43,[14],⟨areaIndex (2,5,9),false,(752217/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[1],⟨areaIndex (4,5,9),false,(619067/1000000)⟩⟩, .regular ⟨.polynomial 18,[17],⟨areaIndex (2,4,5),false,(219471/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(219471/250000)⟩, ⟨areaIndex (4,5,9),false,(619067/1000000)⟩, ⟨areaIndex (2,5,9),false,(752217/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(380933/1000000)⟩, ⟨areaIndex (2,3,8),true,(343931/1000000)⟩, ⟨areaIndex (2,3,8),false,(702989/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(344349/1000000)⟩, ⟨areaIndex (0,3,5),true,(18991/62500)⟩, ⟨areaIndex (0,1,3),true,(376991/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(115327/1000000)⟩, ⟨areaIndex (5,7,9),true,(29799/200000)⟩, ⟨areaIndex (1,7,8),true,(24829/250000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[178, 203, 211, 40, 13, 6, 36],⟨areaIndex (3,7,8),true,(76829/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[178, 20, 13, 220, 215, 30, 190],⟨areaIndex (4,7,8),true,(13063/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, false⟩,[176, 185, 214, 216, 213, 11, 12],⟨areaIndex (7,8,9),true,(102387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[45, 2, 14, 208, 211, 201, 30],⟨areaIndex (2,7,9),true,(24053/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[154, 190, 20, 8, 27, 177],⟨areaIndex (1,3,8),false,(378663/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[155, 191, 21, 9, 23, 5],⟨areaIndex (2,4,8),false,(166369/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[11, 5, 198, 25, 229, 14, 40],⟨areaIndex (0,1,7),true,(68359/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[7, 32, 27, 203, 157, 197],⟨areaIndex (3,5,7),false,(34163/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[8, 33, 28, 204, 206, 196, 126],⟨areaIndex (3,7,9),true,(54243/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[9, 34, 29, 205, 9],⟨areaIndex (4,5,7),false,(672817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[10, 193, 26, 39, 208, 198, 128],⟨areaIndex (3,8,9),true,(36399/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[5, 9, 203, 207, 208, 27],⟨areaIndex (2,5,7),true,(112499/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(112499/1000000)⟩, ⟨areaIndex (3,8,9),true,(36399/250000)⟩, ⟨areaIndex (4,5,7),false,(672817/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(54243/500000)⟩, ⟨areaIndex (3,5,7),false,(34163/50000)⟩, ⟨areaIndex (0,1,7),true,(68359/500000)⟩,
   ⟨areaIndex (2,4,8),false,(166369/250000)⟩, ⟨areaIndex (1,3,8),false,(378663/500000)⟩, ⟨areaIndex (2,7,9),true,(24053/200000)⟩,
   ⟨areaIndex (7,8,9),true,(102387/1000000)⟩, ⟨areaIndex (4,7,8),true,(13063/100000)⟩, ⟨areaIndex (3,7,8),true,(76829/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 192, 11, 198, 20, 234, 5],⟨areaIndex (0,1,8),true,(27521/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[3, 193, 11, 196, 210, 1],⟨areaIndex (2,5,8),true,(55739/500000)⟩⟩,
   .regular ⟨.polynomial 44,[25, 194],⟨areaIndex (1,3,5),true,(349583/500000)⟩⟩, .regular ⟨.polynomial 20,[234, 226, 11],⟨areaIndex (0,2,9),true,(61253/200000)⟩⟩,
   .regular ⟨.polynomial 1,[16, 212, 4],⟨areaIndex (4,5,7),false,(134477/200000)⟩⟩, .regular ⟨.polynomial 21,[213, 209, 15],⟨areaIndex (2,4,8),true,(31663/100000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 14, 28],⟨areaIndex (2,5,9),true,(381759/1000000)⟩⟩, .regular ⟨.polynomial 23,[211, 15, 16],⟨areaIndex (2,8,9),true,(78913/250000)⟩⟩,
   .regular ⟨.polynomial 24,[206, 19, 200],⟨areaIndex (3,5,7),true,(169829/500000)⟩⟩, .regular ⟨.polynomial 47,[204, 19, 201],⟨areaIndex (4,5,7),true,(31663/100000)⟩⟩,
   .regular ⟨.polynomial 48,[245, 219, 173, 44, 198],⟨areaIndex (1,2,5),true,(105649/1000000)⟩⟩, .regular ⟨.polynomial 45,[0, 221, 231, 224, 25],⟨areaIndex (1,2,3),true,(6179/62500)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(6179/62500)⟩, ⟨areaIndex (1,2,5),true,(105649/1000000)⟩, ⟨areaIndex (4,5,7),true,(31663/100000)⟩,
   ⟨areaIndex (3,5,7),true,(169829/500000)⟩, ⟨areaIndex (2,8,9),true,(78913/250000)⟩, ⟨areaIndex (2,5,9),true,(381759/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(31663/100000)⟩, ⟨areaIndex (4,5,7),false,(134477/200000)⟩, ⟨areaIndex (0,2,9),true,(61253/200000)⟩,
   ⟨areaIndex (1,3,5),true,(349583/500000)⟩, ⟨areaIndex (2,5,8),true,(55739/500000)⟩, ⟨areaIndex (0,1,8),true,(27521/200000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 46,[1, 45, 232, 221, 26],⟨areaIndex (1,2,4),true,(102837/1000000)⟩⟩, .regular ⟨.polynomial 26,[43, 6, 223, 222, 175],⟨areaIndex (2,4,9),true,(61279/500000)⟩⟩,
   .regular ⟨.polynomial 3,[223, 218, 222, 12, 20],⟨areaIndex (2,5,7),true,(22513/200000)⟩⟩, .regular ⟨.polynomial 27,[3, 6, 232, 228, 200],⟨areaIndex (2,3,7),true,(12387/125000)⟩⟩,
   .regular ⟨.polynomial 29,[225, 216, 2, 218, 29],⟨areaIndex (2,3,4),true,(30667/250000)⟩⟩, .regular ⟨.polynomial 29,[226, 217, 3, 219, 178],⟨areaIndex (4,5,9),true,(248169/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[227, 210, 3, 213, 13],⟨areaIndex (2,5,8),true,(55779/500000)⟩⟩, .regular ⟨.polynomial 31,[15, 219, 45, 229, 183],⟨areaIndex (0,3,9),true,(19151/125000)⟩⟩,
   .regular ⟨.polynomial 33,[150, 252, 13, 249, 230, 247, 182],⟨areaIndex (0,4,9),true,(99003/500000)⟩⟩, .regular ⟨.polynomial 10,[250, 2, 222, 184, 247, 234, 33],⟨areaIndex (0,3,8),true,(118257/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[25, 185, 245, 235, 2, 7, 36],⟨areaIndex (0,3,7),true,(74483/500000)⟩⟩, .regular ⟨.polynomial 35,[11, 215, 20, 227, 12, 34, 185],⟨areaIndex (1,7,8),true,(3989/40000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(3989/40000)⟩, ⟨areaIndex (0,3,7),true,(74483/500000)⟩, ⟨areaIndex (0,3,8),true,(118257/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(99003/500000)⟩, ⟨areaIndex (0,3,9),true,(19151/125000)⟩, ⟨areaIndex (2,5,8),true,(55779/500000)⟩,
   ⟨areaIndex (4,5,9),true,(248169/1000000)⟩, ⟨areaIndex (2,3,4),true,(30667/250000)⟩, ⟨areaIndex (2,3,7),true,(12387/125000)⟩,
   ⟨areaIndex (2,5,7),true,(22513/200000)⟩, ⟨areaIndex (2,4,9),true,(61279/500000)⟩, ⟨areaIndex (1,2,4),true,(102837/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 36,[237, 247, 43, 32, 187, 27, 213],⟨areaIndex (5,7,9),true,(149173/1000000)⟩⟩, .regular ⟨.polynomial 37,[8, 0, 227, 33, 234, 28, 187],⟨areaIndex (4,7,9),true,(23103/200000)⟩⟩,
   .regular ⟨.polynomial 12,[31, 3, 243],⟨areaIndex (0,1,3),true,(94671/250000)⟩⟩, .regular ⟨.polynomial 13,[5, 251, 225],⟨areaIndex (0,3,5),true,(304257/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[245, 4, 39],⟨areaIndex (1,3,8),true,(346383/1000000)⟩⟩, .regular ⟨.polynomial 39,[191, 10, 227],⟨areaIndex (2,3,8),false,(351221/500000)⟩⟩,
   .regular ⟨.polynomial 40,[14, 234, 41],⟨areaIndex (2,3,8),true,(172877/500000)⟩⟩, .regular ⟨.polynomial 42,[16, 39, 6],⟨areaIndex (2,5,9),true,(382003/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[14],⟨areaIndex (2,5,9),false,(751831/1000000)⟩⟩, .regular ⟨.polynomial 43,[1],⟨areaIndex (4,5,9),false,(617997/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[17],⟨areaIndex (2,4,5),false,(219333/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[225, 250, 258, 40, 13, 6, 36],⟨areaIndex (3,7,8),true,(38603/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(38603/250000)⟩, ⟨areaIndex (2,4,5),false,(219333/250000)⟩, ⟨areaIndex (4,5,9),false,(617997/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(751831/1000000)⟩, ⟨areaIndex (2,5,9),true,(382003/1000000)⟩, ⟨areaIndex (2,3,8),true,(172877/500000)⟩,
   ⟨areaIndex (2,3,8),false,(351221/500000)⟩, ⟨areaIndex (1,3,8),true,(346383/1000000)⟩, ⟨areaIndex (0,3,5),true,(304257/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(94671/250000)⟩, ⟨areaIndex (4,7,9),true,(23103/200000)⟩, ⟨areaIndex (5,7,9),true,(149173/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[225, 20, 13, 267, 262, 30, 237],⟨areaIndex (4,7,8),true,(8177/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, false⟩,[223, 232, 261, 263, 260, 11, 12],⟨areaIndex (7,8,9),true,(102431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[45, 2, 14, 255, 258, 248, 30],⟨areaIndex (2,7,9),true,(120341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[201, 237, 20, 8, 27, 224],⟨areaIndex (1,3,8),false,(378359/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[202, 238, 21, 9, 23, 5],⟨areaIndex (2,4,8),false,(332189/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[11, 5, 245, 25, 276, 14, 40],⟨areaIndex (0,1,7),true,(27423/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[7, 32, 27, 250, 204, 244],⟨areaIndex (3,5,7),false,(85319/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[8, 33, 28, 251, 253, 243, 173],⟨areaIndex (3,7,9),true,(6781/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[9, 34, 29, 252, 9],⟨areaIndex (4,5,7),false,(671767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[10, 240, 26, 39, 255, 245, 175],⟨areaIndex (3,8,9),true,(72879/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[5, 9, 250, 254, 255, 27],⟨areaIndex (2,5,7),true,(56381/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 239, 11, 245, 20, 281, 5],⟨areaIndex (0,1,8),true,(8621/62500)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(8621/62500)⟩, ⟨areaIndex (2,5,7),true,(56381/500000)⟩, ⟨areaIndex (3,8,9),true,(72879/500000)⟩,
   ⟨areaIndex (4,5,7),false,(671767/1000000)⟩, ⟨areaIndex (3,7,9),true,(6781/62500)⟩, ⟨areaIndex (3,5,7),false,(85319/125000)⟩,
   ⟨areaIndex (0,1,7),true,(27423/200000)⟩, ⟨areaIndex (2,4,8),false,(332189/500000)⟩, ⟨areaIndex (1,3,8),false,(378359/500000)⟩,
   ⟨areaIndex (2,7,9),true,(120341/1000000)⟩, ⟨areaIndex (7,8,9),true,(102431/1000000)⟩, ⟨areaIndex (4,7,8),true,(8177/62500)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[3, 240, 11, 243, 257, 1],⟨areaIndex (2,5,8),true,(13961/125000)⟩⟩, .regular ⟨.polynomial 44,[25, 241],⟨areaIndex (1,3,5),true,(27983/40000)⟩⟩,
   .regular ⟨.polynomial 20,[281, 273, 11],⟨areaIndex (0,2,9),true,(306341/1000000)⟩⟩, .regular ⟨.polynomial 1,[16, 259, 4],⟨areaIndex (4,5,7),false,(67157/100000)⟩⟩,
   .regular ⟨.polynomial 21,[260, 256, 15],⟨areaIndex (2,4,8),true,(9901/31250)⟩⟩, .regular ⟨.polynomial 22,[6, 14, 28],⟨areaIndex (2,5,9),true,(95569/250000)⟩⟩,
   .regular ⟨.polynomial 23,[258, 15, 16],⟨areaIndex (2,8,9),true,(78943/250000)⟩⟩, .regular ⟨.polynomial 24,[253, 19, 247],⟨areaIndex (3,5,7),true,(85103/250000)⟩⟩,
   .regular ⟨.polynomial 47,[251, 19, 248],⟨areaIndex (4,5,7),true,(9901/31250)⟩⟩, .regular ⟨.polynomial 48,[292, 266, 220, 44, 245],⟨areaIndex (1,2,5),true,(105757/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[0, 268, 278, 271, 25],⟨areaIndex (1,2,3),true,(6183/62500)⟩⟩, .regular ⟨.polynomial 46,[1, 45, 279, 268, 26],⟨areaIndex (1,2,4),true,(51543/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(51543/500000)⟩, ⟨areaIndex (1,2,3),true,(6183/62500)⟩, ⟨areaIndex (1,2,5),true,(105757/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(9901/31250)⟩, ⟨areaIndex (3,5,7),true,(85103/250000)⟩, ⟨areaIndex (2,8,9),true,(78943/250000)⟩,
   ⟨areaIndex (2,5,9),true,(95569/250000)⟩, ⟨areaIndex (2,4,8),true,(9901/31250)⟩, ⟨areaIndex (4,5,7),false,(67157/100000)⟩,
   ⟨areaIndex (0,2,9),true,(306341/1000000)⟩, ⟨areaIndex (1,3,5),true,(27983/40000)⟩, ⟨areaIndex (2,5,8),true,(13961/125000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 26,[43, 6, 270, 269, 222],⟨areaIndex (2,4,9),true,(122861/1000000)⟩⟩, .regular ⟨.polynomial 3,[270, 265, 269, 12, 20],⟨areaIndex (2,5,7),true,(5639/50000)⟩⟩,
   .regular ⟨.polynomial 27,[3, 6, 279, 275, 247],⟨areaIndex (2,3,7),true,(99193/1000000)⟩⟩, .regular ⟨.polynomial 29,[272, 263, 2, 265, 29],⟨areaIndex (2,3,4),true,(61463/500000)⟩⟩,
   .regular ⟨.polynomial 29,[273, 264, 3, 266, 225],⟨areaIndex (4,5,9),true,(248261/1000000)⟩⟩, .regular ⟨.polynomial 8,[274, 257, 3, 260, 13],⟨areaIndex (2,5,8),true,(27931/250000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 266, 45, 276, 230],⟨areaIndex (0,3,9),true,(153281/1000000)⟩⟩, .regular ⟨.polynomial 33,[197, 299, 13, 296, 277, 294, 229],⟨areaIndex (0,4,9),true,(99037/500000)⟩⟩,
   .regular ⟨.polynomial 10,[297, 2, 269, 231, 294, 281, 33],⟨areaIndex (0,3,8),true,(59177/500000)⟩⟩, .regular ⟨.polynomial 34,[25, 232, 292, 282, 2, 7, 36],⟨areaIndex (0,3,7),true,(149101/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[11, 262, 20, 274, 12, 34, 232],⟨areaIndex (1,7,8),true,(99879/1000000)⟩⟩, .regular ⟨.polynomial 36,[284, 294, 43, 32, 234, 27, 260],⟨areaIndex (5,7,9),true,(74629/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(74629/500000)⟩, ⟨areaIndex (1,7,8),true,(99879/1000000)⟩, ⟨areaIndex (0,3,7),true,(149101/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(59177/500000)⟩, ⟨areaIndex (0,4,9),true,(99037/500000)⟩, ⟨areaIndex (0,3,9),true,(153281/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(27931/250000)⟩, ⟨areaIndex (4,5,9),true,(248261/1000000)⟩, ⟨areaIndex (2,3,4),true,(61463/500000)⟩,
   ⟨areaIndex (2,3,7),true,(99193/1000000)⟩, ⟨areaIndex (2,5,7),true,(5639/50000)⟩, ⟨areaIndex (2,4,9),true,(122861/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 37,[8, 0, 274, 33, 281, 28, 234],⟨areaIndex (4,7,9),true,(23117/200000)⟩⟩, .regular ⟨.polynomial 12,[31, 3, 290],⟨areaIndex (0,1,3),true,(23701/62500)⟩⟩,
   .regular ⟨.polynomial 13,[5, 298, 272],⟨areaIndex (0,3,5),true,(152177/500000)⟩⟩, .regular ⟨.polynomial 38,[292, 4, 39],⟨areaIndex (1,3,8),true,(347291/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[238, 10, 274],⟨areaIndex (2,3,8),false,(175569/250000)⟩⟩, .regular ⟨.polynomial 40,[14, 281, 41],⟨areaIndex (2,3,8),true,(69321/200000)⟩⟩,
   .regular ⟨.polynomial 42,[16, 39, 6],⟨areaIndex (2,5,9),true,(382379/1000000)⟩⟩, .regular ⟨.polynomial 43,[14],⟨areaIndex (2,5,9),false,(751739/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[1],⟨areaIndex (4,5,9),false,(617621/1000000)⟩⟩, .regular ⟨.polynomial 18,[17],⟨areaIndex (2,4,5),false,(438537/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[272, 297, 305, 40, 13, 6, 36],⟨areaIndex (3,7,8),true,(154647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[272, 20, 13, 314, 309, 30, 284],⟨areaIndex (4,7,8),true,(130901/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(130901/1000000)⟩, ⟨areaIndex (3,7,8),true,(154647/1000000)⟩, ⟨areaIndex (2,4,5),false,(438537/500000)⟩,
   ⟨areaIndex (4,5,9),false,(617621/1000000)⟩, ⟨areaIndex (2,5,9),false,(751739/1000000)⟩, ⟨areaIndex (2,5,9),true,(382379/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(69321/200000)⟩, ⟨areaIndex (2,3,8),false,(175569/250000)⟩, ⟨areaIndex (1,3,8),true,(347291/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(152177/500000)⟩, ⟨areaIndex (0,1,3),true,(23701/62500)⟩, ⟨areaIndex (4,7,9),true,(23117/200000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,7,9, false⟩,[270, 279, 308, 310, 307, 11, 12],⟨areaIndex (7,8,9),true,(2049/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[45, 2, 14, 302, 305, 295, 30],⟨areaIndex (2,7,9),true,(60189/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[248, 284, 20, 8, 27, 271],⟨areaIndex (1,3,8),false,(75653/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[249, 285, 21, 9, 23, 5],⟨areaIndex (2,4,8),false,(663963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[11, 5, 292, 25, 323, 14, 40],⟨areaIndex (0,1,7),true,(137249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[7, 32, 27, 297, 251, 291],⟨areaIndex (3,5,7),false,(682241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[8, 33, 28, 298, 300, 290, 220],⟨areaIndex (3,7,9),true,(217/2000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[9, 34, 29, 299, 9],⟨areaIndex (4,5,7),false,(335647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[10, 287, 26, 39, 302, 292, 222],⟨areaIndex (3,8,9),true,(145807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[5, 9, 297, 301, 302, 27],⟨areaIndex (2,5,7),true,(14107/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 286, 11, 292, 20, 328, 5],⟨areaIndex (0,1,8),true,(138047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[3, 287, 11, 290, 304, 1],⟨areaIndex (2,5,8),true,(5589/50000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(5589/50000)⟩, ⟨areaIndex (0,1,8),true,(138047/1000000)⟩, ⟨areaIndex (2,5,7),true,(14107/125000)⟩,
   ⟨areaIndex (3,8,9),true,(145807/1000000)⟩, ⟨areaIndex (4,5,7),false,(335647/500000)⟩, ⟨areaIndex (3,7,9),true,(217/2000)⟩,
   ⟨areaIndex (3,5,7),false,(682241/1000000)⟩, ⟨areaIndex (0,1,7),true,(137249/1000000)⟩, ⟨areaIndex (2,4,8),false,(663963/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(75653/100000)⟩, ⟨areaIndex (2,7,9),true,(60189/500000)⟩, ⟨areaIndex (7,8,9),true,(2049/20000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 44,[25, 288],⟨areaIndex (1,3,5),true,(699729/1000000)⟩⟩, .regular ⟨.polynomial 20,[328, 320, 11],⟨areaIndex (0,2,9),true,(153189/500000)⟩⟩,
   .regular ⟨.polynomial 1,[16, 306, 4],⟨areaIndex (4,5,7),false,(335609/500000)⟩⟩, .regular ⟨.polynomial 21,[307, 303, 15],⟨areaIndex (2,4,8),true,(316901/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 14, 28],⟨areaIndex (2,5,9),true,(95623/250000)⟩⟩, .regular ⟨.polynomial 23,[305, 15, 16],⟨areaIndex (2,8,9),true,(78957/250000)⟩⟩,
   .regular ⟨.polynomial 24,[300, 19, 294],⟨areaIndex (3,5,7),true,(340647/1000000)⟩⟩, .regular ⟨.polynomial 47,[298, 19, 295],⟨areaIndex (4,5,7),true,(316901/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[339, 313, 267, 44, 292],⟨areaIndex (1,2,5),true,(26459/250000)⟩⟩, .regular ⟨.polynomial 45,[0, 315, 325, 318, 25],⟨areaIndex (1,2,3),true,(1979/20000)⟩⟩,
   .regular ⟨.polynomial 46,[1, 45, 326, 315, 26],⟨areaIndex (1,2,4),true,(51577/500000)⟩⟩, .regular ⟨.polynomial 26,[43, 6, 317, 316, 269],⟨areaIndex (2,4,9),true,(122999/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(122999/1000000)⟩, ⟨areaIndex (1,2,4),true,(51577/500000)⟩, ⟨areaIndex (1,2,3),true,(1979/20000)⟩,
   ⟨areaIndex (1,2,5),true,(26459/250000)⟩, ⟨areaIndex (4,5,7),true,(316901/1000000)⟩, ⟨areaIndex (3,5,7),true,(340647/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(78957/250000)⟩, ⟨areaIndex (2,5,9),true,(95623/250000)⟩, ⟨areaIndex (2,4,8),true,(316901/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(335609/500000)⟩, ⟨areaIndex (0,2,9),true,(153189/500000)⟩, ⟨areaIndex (1,3,5),true,(699729/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 3,[317, 312, 316, 12, 20],⟨areaIndex (2,5,7),true,(3527/31250)⟩⟩, .regular ⟨.polynomial 27,[3, 6, 326, 322, 294],⟨areaIndex (2,3,7),true,(12403/125000)⟩⟩,
   .regular ⟨.polynomial 29,[319, 310, 2, 312, 29],⟨areaIndex (2,3,4),true,(123021/1000000)⟩⟩, .regular ⟨.polynomial 29,[320, 311, 3, 313, 272],⟨areaIndex (4,5,9),true,(248303/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[321, 304, 3, 307, 13],⟨areaIndex (2,5,8),true,(55897/500000)⟩⟩, .regular ⟨.polynomial 31,[15, 313, 45, 323, 277],⟨areaIndex (0,3,9),true,(153313/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[244, 346, 13, 343, 324, 341, 276],⟨areaIndex (0,4,9),true,(99051/500000)⟩⟩, .regular ⟨.polynomial 10,[344, 2, 316, 278, 341, 328, 33],⟨areaIndex (0,3,8),true,(59199/500000)⟩⟩,
   .regular ⟨.polynomial 34,[25, 279, 339, 329, 2, 7, 36],⟨areaIndex (0,3,7),true,(149143/1000000)⟩⟩, .regular ⟨.polynomial 35,[11, 309, 20, 321, 12, 34, 279],⟨areaIndex (1,7,8),true,(49969/500000)⟩⟩,
   .regular ⟨.polynomial 36,[331, 341, 43, 32, 281, 27, 307],⟨areaIndex (5,7,9),true,(29857/200000)⟩⟩, .regular ⟨.polynomial 37,[8, 0, 321, 33, 328, 28, 281],⟨areaIndex (4,7,9),true,(115611/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(115611/1000000)⟩, ⟨areaIndex (5,7,9),true,(29857/200000)⟩, ⟨areaIndex (1,7,8),true,(49969/500000)⟩,
   ⟨areaIndex (0,3,7),true,(149143/1000000)⟩, ⟨areaIndex (0,3,8),true,(59199/500000)⟩, ⟨areaIndex (0,4,9),true,(99051/500000)⟩,
   ⟨areaIndex (0,3,9),true,(153313/1000000)⟩, ⟨areaIndex (2,5,8),true,(55897/500000)⟩, ⟨areaIndex (4,5,9),true,(248303/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(123021/1000000)⟩, ⟨areaIndex (2,3,7),true,(12403/125000)⟩, ⟨areaIndex (2,5,7),true,(3527/31250)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 12,[31, 3, 337],⟨areaIndex (0,1,3),true,(5928/15625)⟩⟩, .regular ⟨.polynomial 13,[5, 345, 319],⟨areaIndex (0,3,5),true,(152199/500000)⟩⟩,
   .regular ⟨.polynomial 38,[339, 4, 39],⟨areaIndex (1,3,8),true,(69517/200000)⟩⟩, .regular ⟨.polynomial 39,[285, 10, 321],⟨areaIndex (2,3,8),false,(351103/500000)⟩⟩,
   .regular ⟨.polynomial 40,[14, 328, 41],⟨areaIndex (2,3,8),true,(346871/1000000)⟩⟩, .regular ⟨.polynomial 42,[16, 39, 6],⟨areaIndex (2,5,9),true,(382527/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[14],⟨areaIndex (2,5,9),false,(751697/1000000)⟩⟩, .regular ⟨.polynomial 43,[1],⟨areaIndex (4,5,9),false,(617473/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[17],⟨areaIndex (2,4,5),false,(876979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[319, 344, 352, 40, 13, 6, 36],⟨areaIndex (3,7,8),true,(154731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[319, 20, 13, 361, 356, 30, 331],⟨areaIndex (4,7,8),true,(130923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, false⟩,[317, 326, 355, 357, 354, 11, 12],⟨areaIndex (7,8,9),true,(12807/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(12807/125000)⟩, ⟨areaIndex (4,7,8),true,(130923/1000000)⟩, ⟨areaIndex (3,7,8),true,(154731/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(876979/1000000)⟩, ⟨areaIndex (4,5,9),false,(617473/1000000)⟩, ⟨areaIndex (2,5,9),false,(751697/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(382527/1000000)⟩, ⟨areaIndex (2,3,8),true,(346871/1000000)⟩, ⟨areaIndex (2,3,8),false,(351103/500000)⟩,
   ⟨areaIndex (1,3,8),true,(69517/200000)⟩, ⟨areaIndex (0,3,5),true,(152199/500000)⟩, ⟨areaIndex (0,1,3),true,(5928/15625)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[45, 2, 14, 349, 352, 342, 30],⟨areaIndex (2,7,9),true,(15049/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[295, 331, 20, 8, 27, 318],⟨areaIndex (1,3,8),false,(189113/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[296, 332, 21, 9, 23, 5],⟨areaIndex (2,4,8),false,(663801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[11, 5, 339, 25, 370, 14, 40],⟨areaIndex (0,1,7),true,(68647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[7, 32, 27, 344, 298, 338],⟨areaIndex (3,5,7),false,(682121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[8, 33, 28, 345, 347, 337, 267],⟨areaIndex (3,7,9),true,(54251/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[9, 34, 29, 346, 9],⟨areaIndex (4,5,7),false,(134223/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[10, 334, 26, 39, 349, 339, 269],⟨areaIndex (3,8,9),true,(5833/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[5, 9, 344, 348, 349, 27],⟨areaIndex (2,5,7),true,(112893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 333, 11, 339, 20, 375, 5],⟨areaIndex (0,1,8),true,(27617/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[3, 334, 11, 337, 351, 1],⟨areaIndex (2,5,8),true,(22363/200000)⟩⟩, .regular ⟨.polynomial 44,[25, 335],⟨areaIndex (1,3,5),true,(174947/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(174947/250000)⟩, ⟨areaIndex (2,5,8),true,(22363/200000)⟩, ⟨areaIndex (0,1,8),true,(27617/200000)⟩,
   ⟨areaIndex (2,5,7),true,(112893/1000000)⟩, ⟨areaIndex (3,8,9),true,(5833/40000)⟩, ⟨areaIndex (4,5,7),false,(134223/200000)⟩,
   ⟨areaIndex (3,7,9),true,(54251/500000)⟩, ⟨areaIndex (3,5,7),false,(682121/1000000)⟩, ⟨areaIndex (0,1,7),true,(68647/500000)⟩,
   ⟨areaIndex (2,4,8),false,(663801/1000000)⟩, ⟨areaIndex (1,3,8),false,(189113/250000)⟩, ⟨areaIndex (2,7,9),true,(15049/125000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 20,[375, 367, 11],⟨areaIndex (0,2,9),true,(38299/125000)⟩⟩, .regular ⟨.polynomial 1,[16, 353, 4],⟨areaIndex (4,5,7),false,(335543/500000)⟩⟩,
   .regular ⟨.polynomial 21,[354, 350, 15],⟨areaIndex (2,4,8),true,(316923/1000000)⟩⟩, .regular ⟨.polynomial 22,[6, 14, 28],⟨areaIndex (2,5,9),true,(38257/100000)⟩⟩,
   .regular ⟨.polynomial 23,[352, 15, 16],⟨areaIndex (2,8,9),true,(39481/125000)⟩⟩, .regular ⟨.polynomial 24,[347, 19, 341],⟨areaIndex (3,5,7),true,(340731/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[345, 19, 342],⟨areaIndex (4,5,7),true,(316923/1000000)⟩⟩, .regular ⟨.polynomial 48,[386, 360, 314, 44, 339],⟨areaIndex (1,2,5),true,(105857/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[0, 362, 372, 365, 25],⟨areaIndex (1,2,3),true,(49479/500000)⟩⟩, .regular ⟨.polynomial 46,[1, 45, 373, 362, 26],⟨areaIndex (1,2,4),true,(51591/500000)⟩⟩,
   .regular ⟨.polynomial 26,[43, 6, 364, 363, 316],⟨areaIndex (2,4,9),true,(123049/1000000)⟩⟩, .regular ⟨.polynomial 3,[364, 359, 363, 12, 20],⟨areaIndex (2,5,7),true,(1764/15625)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(1764/15625)⟩, ⟨areaIndex (2,4,9),true,(123049/1000000)⟩, ⟨areaIndex (1,2,4),true,(51591/500000)⟩,
   ⟨areaIndex (1,2,3),true,(49479/500000)⟩, ⟨areaIndex (1,2,5),true,(105857/1000000)⟩, ⟨areaIndex (4,5,7),true,(316923/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(340731/1000000)⟩, ⟨areaIndex (2,8,9),true,(39481/125000)⟩, ⟨areaIndex (2,5,9),true,(38257/100000)⟩,
   ⟨areaIndex (2,4,8),true,(316923/1000000)⟩, ⟨areaIndex (4,5,7),false,(335543/500000)⟩, ⟨areaIndex (0,2,9),true,(38299/125000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 27,[3, 6, 373, 369, 341],⟨areaIndex (2,3,7),true,(19847/200000)⟩⟩, .regular ⟨.polynomial 29,[366, 357, 2, 359, 29],⟨areaIndex (2,3,4),true,(61529/500000)⟩⟩,
   .regular ⟨.polynomial 29,[367, 358, 3, 360, 319],⟨areaIndex (4,5,9),true,(124159/500000)⟩⟩, .regular ⟨.polynomial 8,[368, 351, 3, 354, 13],⟨areaIndex (2,5,8),true,(5591/50000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 360, 45, 370, 324],⟨areaIndex (0,3,9),true,(76663/500000)⟩⟩, .regular ⟨.polynomial 33,[291, 393, 13, 390, 371, 388, 323],⟨areaIndex (0,4,9),true,(198113/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[391, 2, 363, 325, 388, 375, 33],⟨areaIndex (0,3,8),true,(23683/200000)⟩⟩, .regular ⟨.polynomial 34,[25, 326, 386, 376, 2, 7, 36],⟨areaIndex (0,3,7),true,(149161/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[11, 356, 20, 368, 12, 34, 326],⟨areaIndex (1,7,8),true,(49979/500000)⟩⟩, .regular ⟨.polynomial 36,[378, 388, 43, 32, 328, 27, 354],⟨areaIndex (5,7,9),true,(9331/62500)⟩⟩,
   .regular ⟨.polynomial 12,[30, 2, 383],⟨areaIndex (0,1,3),true,(75891/200000)⟩⟩, .regular ⟨.polynomial 38,[384, 2, 37],⟨areaIndex (1,3,8),true,(347689/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(347689/1000000)⟩, ⟨areaIndex (0,1,3),true,(75891/200000)⟩, ⟨areaIndex (5,7,9),true,(9331/62500)⟩,
   ⟨areaIndex (1,7,8),true,(49979/500000)⟩, ⟨areaIndex (0,3,7),true,(149161/1000000)⟩, ⟨areaIndex (0,3,8),true,(23683/200000)⟩,
   ⟨areaIndex (0,4,9),true,(198113/1000000)⟩, ⟨areaIndex (0,3,9),true,(76663/500000)⟩, ⟨areaIndex (2,5,8),true,(5591/50000)⟩,
   ⟨areaIndex (4,5,9),true,(124159/500000)⟩, ⟨areaIndex (2,3,4),true,(61529/500000)⟩, ⟨areaIndex (2,3,7),true,(19847/200000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 39,[330, 8, 366],⟨areaIndex (2,3,8),false,(35109/50000)⟩⟩, .regular ⟨.polynomial 40,[12, 373, 39],⟨areaIndex (2,3,8),true,(173483/500000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 37, 4],⟨areaIndex (2,5,9),true,(47823/125000)⟩⟩, .regular ⟨.polynomial 43,[12],⟨areaIndex (2,5,9),false,(375841/500000)⟩⟩,
   .regular ⟨.polynomial 43,[1],⟨areaIndex (4,5,9),false,(77177/125000)⟩⟩, .regular ⟨.polynomial 18,[15],⟨areaIndex (2,4,5),false,(438471/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[364, 389, 397, 38, 11, 6, 34],⟨areaIndex (3,7,8),true,(77381/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[364, 18, 11, 406, 401, 28, 376],⟨areaIndex (4,7,8),true,(32733/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[42, 1, 11, 393, 396, 386, 27],⟨areaIndex (2,7,9),true,(120397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[339, 375, 17, 7, 19, 3],⟨areaIndex (2,4,8),false,(663739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[9, 3, 382, 21, 413, 11, 36],⟨areaIndex (0,1,7),true,(137311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[5, 28, 23, 387, 341, 381],⟨areaIndex (3,5,7),false,(27283/40000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(27283/40000)⟩, ⟨areaIndex (0,1,7),true,(137311/1000000)⟩, ⟨areaIndex (2,4,8),false,(663739/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(120397/1000000)⟩, ⟨areaIndex (4,7,8),true,(32733/250000)⟩, ⟨areaIndex (3,7,8),true,(77381/500000)⟩,
   ⟨areaIndex (2,4,5),false,(438471/500000)⟩, ⟨areaIndex (4,5,9),false,(77177/125000)⟩, ⟨areaIndex (2,5,9),false,(375841/500000)⟩,
   ⟨areaIndex (2,5,9),true,(47823/125000)⟩, ⟨areaIndex (2,3,8),true,(173483/500000)⟩, ⟨areaIndex (2,3,8),false,(35109/50000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[6, 29, 24, 388, 390, 380, 310],⟨areaIndex (3,7,9),true,(108503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[7, 30, 25, 389, 7],⟨areaIndex (4,5,7),false,(335523/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[8, 377, 22, 35, 392, 382, 312],⟨areaIndex (3,8,9),true,(14583/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[5, 7, 387, 391, 392, 23],⟨areaIndex (2,5,7),true,(112907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 376, 9, 382, 17, 418, 5],⟨areaIndex (0,1,8),true,(138099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[3, 377, 9, 380, 394, 1],⟨areaIndex (2,5,8),true,(27957/250000)⟩⟩,
   .regular ⟨.polynomial 44,[21, 378],⟨areaIndex (1,3,5),true,(21869/31250)⟩⟩, .regular ⟨.polynomial 20,[418, 410, 10],⟨areaIndex (0,2,9),true,(306397/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[14, 396, 4],⟨areaIndex (4,5,7),false,(134207/200000)⟩⟩, .regular ⟨.polynomial 21,[397, 393, 13],⟨areaIndex (2,4,8),true,(79233/250000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 13, 24],⟨areaIndex (2,5,9),true,(1913/5000)⟩⟩, .regular ⟨.polynomial 24,[389, 16, 383],⟨areaIndex (3,5,7),true,(170381/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(170381/500000)⟩, ⟨areaIndex (2,5,9),true,(1913/5000)⟩, ⟨areaIndex (2,4,8),true,(79233/250000)⟩,
   ⟨areaIndex (4,5,7),false,(134207/200000)⟩, ⟨areaIndex (0,2,9),true,(306397/1000000)⟩, ⟨areaIndex (1,3,5),true,(21869/31250)⟩,
   ⟨areaIndex (2,5,8),true,(27957/250000)⟩, ⟨areaIndex (0,1,8),true,(138099/1000000)⟩, ⟨areaIndex (2,5,7),true,(112907/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(14583/100000)⟩, ⟨areaIndex (4,5,7),false,(335523/500000)⟩, ⟨areaIndex (3,7,9),true,(108503/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 48,[427, 401, 355, 38, 380],⟨areaIndex (1,2,5),true,(52933/500000)⟩⟩, .regular ⟨.polynomial 45,[0, 403, 413, 406, 21],⟨areaIndex (1,2,3),true,(98961/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[1, 39, 414, 403, 22],⟨areaIndex (1,2,4),true,(103193/1000000)⟩⟩, .regular ⟨.polynomial 26,[37, 4, 405, 404, 357],⟨areaIndex (2,4,9),true,(123069/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[405, 400, 404, 10, 18],⟨areaIndex (2,5,7),true,(28227/250000)⟩⟩, .regular ⟨.polynomial 27,[3, 5, 414, 410, 382],⟨areaIndex (2,3,7),true,(99239/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[407, 398, 2, 400, 25],⟨areaIndex (2,3,4),true,(123073/1000000)⟩⟩, .regular ⟨.polynomial 29,[408, 399, 3, 401, 360],⟨areaIndex (4,5,9),true,(62081/250000)⟩⟩,
   .regular ⟨.polynomial 8,[409, 392, 3, 395, 11],⟨areaIndex (2,5,8),true,(11183/100000)⟩⟩, .regular ⟨.polynomial 31,[13, 401, 39, 411, 365],⟨areaIndex (0,3,9),true,(153331/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[431, 1, 403, 365, 428, 415, 28],⟨areaIndex (0,3,8),true,(118421/1000000)⟩⟩, .regular ⟨.polynomial 34,[22, 366, 426, 416, 1, 6, 31],⟨areaIndex (0,3,7),true,(149167/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(149167/1000000)⟩, ⟨areaIndex (0,3,8),true,(118421/1000000)⟩, ⟨areaIndex (0,3,9),true,(153331/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(11183/100000)⟩, ⟨areaIndex (4,5,9),true,(62081/250000)⟩, ⟨areaIndex (2,3,4),true,(123073/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(99239/1000000)⟩, ⟨areaIndex (2,5,7),true,(28227/250000)⟩, ⟨areaIndex (2,4,9),true,(123069/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(103193/1000000)⟩, ⟨areaIndex (1,2,3),true,(98961/1000000)⟩, ⟨areaIndex (1,2,5),true,(52933/500000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 35,[10, 396, 17, 408, 11, 29, 366],⟨areaIndex (1,7,8),true,(49983/500000)⟩⟩, .regular ⟨.polynomial 12,[26, 1, 422],⟨areaIndex (0,1,3),true,(189739/500000)⟩⟩,
   .regular ⟨.polynomial 38,[423, 1, 31],⟨areaIndex (1,3,8),true,(21733/62500)⟩⟩, .regular ⟨.polynomial 39,[369, 6, 405],⟨areaIndex (2,3,8),false,(70217/100000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 412, 33],⟨areaIndex (2,3,8),true,(347001/1000000)⟩⟩, .regular ⟨.polynomial 43,[9],⟨areaIndex (2,5,9),false,(187919/250000)⟩⟩,
   .regular ⟨.polynomial 18,[11],⟨areaIndex (2,4,5),false,(876927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[401, 426, 434, 32, 8, 4, 28],⟨areaIndex (3,7,8),true,(154773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[401, 14, 8, 443, 438, 22, 413],⟨areaIndex (4,7,8),true,(26187/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[375, 411, 12, 4, 14, 2],⟨areaIndex (2,4,8),false,(331857/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[6, 2, 418, 16, 449, 8, 29],⟨areaIndex (0,1,7),true,(34329/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[4, 410, 14, 25, 425, 415, 345],⟨areaIndex (3,8,9),true,(145833/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(145833/1000000)⟩, ⟨areaIndex (0,1,7),true,(34329/250000)⟩, ⟨areaIndex (2,4,8),false,(331857/500000)⟩,
   ⟨areaIndex (4,7,8),true,(26187/200000)⟩, ⟨areaIndex (3,7,8),true,(154773/1000000)⟩, ⟨areaIndex (2,4,5),false,(876927/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(187919/250000)⟩, ⟨areaIndex (2,3,8),true,(347001/1000000)⟩, ⟨areaIndex (2,3,8),false,(70217/100000)⟩,
   ⟨areaIndex (1,3,8),true,(21733/62500)⟩, ⟨areaIndex (0,1,3),true,(189739/500000)⟩, ⟨areaIndex (1,7,8),true,(49983/500000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[2, 3, 420, 424, 425, 15],⟨areaIndex (2,5,7),true,(112913/1000000)⟩⟩, .regular ⟨.polynomial 44,[12, 409],⟨areaIndex (1,3,5),true,(87477/125000)⟩⟩,
   .regular ⟨.polynomial 1,[7, 426, 1],⟨areaIndex (4,5,7),false,(335507/500000)⟩⟩, .regular ⟨.polynomial 21,[427, 423, 6],⟨areaIndex (2,4,8),true,(63387/200000)⟩⟩,
   .regular ⟨.polynomial 24,[418, 8, 412],⟨areaIndex (3,5,7),true,(340773/1000000)⟩⟩, .regular ⟨.polynomial 48,[456, 430, 384, 26, 409],⟨areaIndex (1,2,5),true,(10587/100000)⟩⟩,
   .regular ⟨.polynomial 45,[0, 432, 442, 435, 12],⟨areaIndex (1,2,3),true,(49481/500000)⟩⟩, .regular ⟨.polynomial 27,[0, 2, 440, 436, 408],⟨areaIndex (2,3,7),true,(99241/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[433, 416, 7, 419, 5],⟨areaIndex (2,5,8),true,(22367/200000)⟩⟩, .regular ⟨.polynomial 10,[454, 0, 426, 388, 451, 438, 14],⟨areaIndex (0,3,8),true,(14803/125000)⟩⟩,
   .regular ⟨.polynomial 35,[3, 418, 8, 430, 4, 14, 388],⟨areaIndex (1,7,8),true,(99969/1000000)⟩⟩, .regular ⟨.polynomial 13,[1, 451, 425],⟨areaIndex (0,3,5),true,(38053/125000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(38053/125000)⟩, ⟨areaIndex (1,7,8),true,(99969/1000000)⟩, ⟨areaIndex (0,3,8),true,(14803/125000)⟩,
   ⟨areaIndex (2,5,8),true,(22367/200000)⟩, ⟨areaIndex (2,3,7),true,(99241/1000000)⟩, ⟨areaIndex (1,2,3),true,(49481/500000)⟩,
   ⟨areaIndex (1,2,5),true,(10587/100000)⟩, ⟨areaIndex (3,5,7),true,(340773/1000000)⟩, ⟨areaIndex (2,4,8),true,(63387/200000)⟩,
   ⟨areaIndex (4,5,7),false,(335507/500000)⟩, ⟨areaIndex (1,3,5),true,(87477/125000)⟩, ⟨areaIndex (2,5,7),true,(112913/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 38,[445, 1, 16],⟨areaIndex (1,3,8),true,(173871/500000)⟩⟩, .regular ⟨.polynomial 39,[391, 4, 427],⟨areaIndex (2,3,8),false,(140433/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[420, 445, 453, 15, 4, 1, 14],⟨areaIndex (3,7,8),true,(77389/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[1, 0, 435, 7, 394, 3, 455],⟨areaIndex (0,5,7),true,(81001/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(81001/500000)⟩, ⟨areaIndex (3,7,8),true,(77389/500000)⟩, ⟨areaIndex (2,3,8),false,(140433/200000)⟩,
   ⟨areaIndex (1,3,8),true,(173871/500000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(81001/500000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(63387/200000)⟩]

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
  have hsub : exported.all (state34.contains) = true := by decide +kernel
  intro e he
  exact hb35 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppppppStage0
