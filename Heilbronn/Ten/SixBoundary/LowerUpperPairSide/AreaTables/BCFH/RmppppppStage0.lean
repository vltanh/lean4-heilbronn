module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpppppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppppppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(58979/100000)), ((21139/200000),(568027/1000000)), ((53991/100000),(881577/1000000)), ((482913/1000000),(907/1000)), ((53991/100000),(881577/1000000)), ((530073/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((4539/20000),(45523/62500)), ((119863/1000000),(325041/500000)), ((23107/125000),(665541/1000000)), ((409909/1000000),(889809/1000000)), ((71/100),(1)), ((119863/1000000),(681291/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(82792582381/100000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(94978837/100000000)⟩,
   ⟨areaIndex (2,3,4),false,(46009/100000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,9),false,(670455177077/1000000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(86943504017/100000000000)⟩, ⟨areaIndex (0,1,9),false,(641765038527/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(1505911309/2000000000)⟩, ⟨areaIndex (0,1,3),false,(76997384467/100000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(17207417619/100000000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(2951663/20000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(13056495983/100000000000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(53991/100000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (82792582381/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (94978837/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (46009/100000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (670455177077/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (86943504017/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (641765038527/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (1505911309/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (76997384467/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (17207417619/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (2951663/20000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (13056495983/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (53991/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,1,2,4,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 7 2 3 5 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 7 2 4 5 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 7 2 4 5 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 8 2 3 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 5 0 3 4 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 7 1 3 5 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 7 1 4 5 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 3 5 1 2 4 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 8 2 3 4 5

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 7 9 0 1 4 5

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,1,4,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,3,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,4,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,3,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,4,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,4,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,5,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (3,5,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (4,5,7,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def terms28 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-1),[(1,2,8),(2,5,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms30 : SignedPoly := [((1),[(1,2,8),(1,4,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,4)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms31 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms32 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms33 : SignedPoly := [((-1),[(2,4,8),(2,8,9)]), ((-1023/1000),[(2,4,8)]), ((1023/1000),[(4,8,9)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 3) (d := 9) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation39 : Relation := .fan (0,2,3) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,2,9) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,3,5) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,4,5) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (1,4,8) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,5,9) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (4,5,7) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨2,0,1,5,8⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨5,0,2,4,7⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨7,1,2,4,8⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 1 7 2 3 4 5

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 2 5 0 3 4 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 2 5 0 3 7 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 3 9 1 4 5 8

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 7 9 0 2 3 5

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (1,2,7,8)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (1,3,7,8)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (1,5,7,9)

def clause59 : Clause := [(relation59.index facts true).getD []]

def terms60 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause60 : Clause := [(terms60.index facts).getD []]

theorem clause60_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause60).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms60 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms60,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation61 : Relation := .fan (1,3,8) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (3,5,7) 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨5,0,2,3,7⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨7,1,2,5,8⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨8,1,2,4,5⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 0 3 2 5 7 8

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 1 7 2 3 5 8

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 1 7 2 3 5 9

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 2 5 0 3 7 8

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 4 8 1 3 5 9

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (0,1,3,7)

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (0,2,7,8)

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .affine (2,5,7,8)

def clause74 : Clause := [(relation74.index facts true).getD []]

def terms75 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause75 : Clause := [(terms75.index facts).getD []]

theorem clause75_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause75).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms75 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms75,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation76 : Relation := .fan (0,1,3) 7

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .fan (0,2,8) 7

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .fan (1,3,5) 8

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .plucker ⟨2,0,5,7,8⟩

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .plucker ⟨2,5,7,8,9⟩

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .plucker ⟨7,1,2,3,8⟩

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .six 2 3 1 4 5 9

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .six 2 5 0 1 3 7

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .six 2 5 0 3 4 9

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .six 2 5 0 4 7 9

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .fan (0,2,4) 7

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨2,1,3,8,9⟩

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .plucker ⟨8,1,3,4,5⟩

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .six 0 4 2 3 5 9

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .six 0 7 2 3 4 5

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .six 0 7 2 3 4 9

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .six 0 8 2 3 5 9

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .six 0 9 1 4 7 8

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .six 1 4 2 3 5 8

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .six 1 7 2 3 4 8

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .six 2 5 0 1 7 9

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .affine (1,2,3,7)

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .affine (1,2,4,7)

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .affine (1,2,5,8)

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .fan (2,3,5) 8

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .plucker ⟨3,1,2,8,9⟩

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause108 : Clause := [(relation108.index facts false).getD []]

def relation109 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause109 : Clause := [(relation109.index facts false).getD []]

def relation110 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause110 : Clause := [(relation110.index facts true).getD []]

def relation111 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause111 : Clause := [(relation111.index facts true).getD []]

def relation112 : Relation := .plucker ⟨7,0,2,3,8⟩

def clause112 : Clause := [(relation112.index facts false).getD []]

def relation113 : Relation := .plucker ⟨7,0,2,3,9⟩

def clause113 : Clause := [(relation113.index facts true).getD []]

def relation114 : Relation := .plucker ⟨7,0,3,5,9⟩

def clause114 : Clause := [(relation114.index facts true).getD []]

def relation115 : Relation := .plucker ⟨7,1,3,4,8⟩

def clause115 : Clause := [(relation115.index facts true).getD []]

def relation116 : Relation := .plucker ⟨7,1,3,5,8⟩

def clause116 : Clause := [(relation116.index facts true).getD []]

def relation117 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause117 : Clause := [(relation117.index facts false).getD []]

def relation118 : Relation := .plucker ⟨7,3,5,8,9⟩

def clause118 : Clause := [(relation118.index facts false).getD []]

def relation119 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause119 : Clause := [(relation119.index facts false).getD []]

def relation120 : Relation := .plucker ⟨8,0,3,4,7⟩

def clause120 : Clause := [(relation120.index facts false).getD []]

def relation121 : Relation := .plucker ⟨8,1,2,3,5⟩

def clause121 : Clause := [(relation121.index facts false).getD []]

def relation122 : Relation := .plucker ⟨8,1,2,3,7⟩

def clause122 : Clause := [(relation122.index facts false).getD []]

def relation123 : Relation := .plucker ⟨8,1,3,4,7⟩

def clause123 : Clause := [(relation123.index facts false).getD []]

def relation124 : Relation := .plucker ⟨8,1,4,5,7⟩

def clause124 : Clause := [(relation124.index facts false).getD []]

def relation125 : Relation := .plucker ⟨8,2,4,5,7⟩

def clause125 : Clause := [(relation125.index facts true).getD []]

def relation126 : Relation := .plucker ⟨8,3,4,5,7⟩

def clause126 : Clause := [(relation126.index facts false).getD []]

def relation127 : Relation := .plucker ⟨8,3,4,7,9⟩

def clause127 : Clause := [(relation127.index facts false).getD []]

def relation128 : Relation := .six 0 7 2 3 4 8

def clause128 : Clause := [(relation128.index facts false).getD []]

def relation129 : Relation := .six 0 7 2 4 8 9

def clause129 : Clause := [(relation129.index facts false).getD []]

def relation130 : Relation := .six 0 9 1 3 7 8

def clause130 : Clause := [(relation130.index facts false).getD []]

def relation131 : Relation := .six 1 3 2 5 7 8

def clause131 : Clause := [(relation131.index facts true).getD []]

def relation132 : Relation := .six 1 5 0 3 7 8

def clause132 : Clause := [(relation132.index facts false).getD []]

def relation133 : Relation := .six 1 7 2 4 8 9

def clause133 : Clause := [(relation133.index facts false).getD []]

def relation134 : Relation := .six 1 7 3 4 8 9

def clause134 : Clause := [(relation134.index facts true).getD []]

def relation135 : Relation := .six 2 3 0 4 8 9

def clause135 : Clause := [(relation135.index facts true).getD []]

def relation136 : Relation := .six 2 3 0 7 8 9

def clause136 : Clause := [(relation136.index facts true).getD []]

def relation137 : Relation := .six 2 3 1 4 5 8

def clause137 : Clause := [(relation137.index facts true).getD []]

def relation138 : Relation := .six 2 3 4 7 8 9

def clause138 : Clause := [(relation138.index facts false).getD []]

def relation139 : Relation := .six 2 5 0 4 8 9

def clause139 : Clause := [(relation139.index facts true).getD []]

def relation140 : Relation := .six 3 4 0 1 7 9

def clause140 : Clause := [(relation140.index facts false).getD []]

def relation141 : Relation := .six 3 7 0 4 8 9

def clause141 : Clause := [(relation141.index facts false).getD []]

def relation142 : Relation := .six 3 8 2 4 7 9

def clause142 : Clause := [(relation142.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130, clause131, clause132, clause133, clause134, clause135, clause136, clause137, clause138, clause139, clause140, clause141, clause142]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   clause28_holds S hbox hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   clause60_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   clause75_holds S hs,
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation124 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation125 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation126 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation127 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation128 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation129 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation130 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation131 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation132 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation133 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation134 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation135 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation136 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation137 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation138 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation139 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation140 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation141 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation142 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 34, 18],⟨areaIndex (1,5,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 27, 19],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[56, 38, 55, 45, 14],⟨areaIndex (1,2,5),true,(24301/250000)⟩⟩, .regular ⟨.polynomial 3,[34, 28, 32, 31, 5],⟨areaIndex (2,4,9),true,(5137/50000)⟩⟩,
   .regular ⟨.polynomial 4,[34, 24, 33, 26, 7],⟨areaIndex (3,5,9),true,(159079/1000000)⟩⟩, .regular ⟨.polynomial 5,[58, 33, 52, 2, 9],⟨areaIndex (0,2,5),true,(51987/500000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 24, 42, 32, 7],⟨areaIndex (1,5,8),true,(22989/100000)⟩⟩, .regular ⟨.polynomial 7,[35, 26, 33, 29, 9],⟨areaIndex (4,5,8),true,(11909/125000)⟩⟩,
   .regular ⟨.polynomial 8,[57, 0, 54, 34, 6],⟨areaIndex (0,5,8),true,(103081/1000000)⟩⟩, .regular ⟨.polynomial 9,[39, 53, 4, 59, 38, 54, 9],⟨areaIndex (0,3,7),true,(3321/31250)⟩⟩,
   .regular ⟨.polynomial 10,[38, 54, 27, 60, 6, 55, 10],⟨areaIndex (0,4,7),true,(4353/40000)⟩⟩, .regular ⟨.polynomial 11,[39, 44, 3, 53, 37, 46, 9],⟨areaIndex (1,5,7),true,(48741/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(48741/250000)⟩, ⟨areaIndex (0,4,7),true,(4353/40000)⟩, ⟨areaIndex (0,3,7),true,(3321/31250)⟩,
   ⟨areaIndex (0,5,8),true,(103081/1000000)⟩, ⟨areaIndex (4,5,8),true,(11909/125000)⟩, ⟨areaIndex (1,5,8),true,(22989/100000)⟩,
   ⟨areaIndex (0,2,5),true,(51987/500000)⟩, ⟨areaIndex (3,5,9),true,(159079/1000000)⟩, ⟨areaIndex (2,4,9),true,(5137/50000)⟩,
   ⟨areaIndex (1,2,5),true,(24301/250000)⟩, ⟨areaIndex (2,4,8),false,(509577/1000000)⟩, ⟨areaIndex (1,5,8),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[43, 5, 34, 53, 42, 46, 13],⟨areaIndex (1,3,8),true,(279949/1000000)⟩⟩, .regular ⟨.polynomial 13,[61, 39, 34, 7, 59, 43, 14],⟨areaIndex (0,3,8),true,(125501/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[52, 38, 33, 56, 1, 41, 13],⟨areaIndex (2,3,7),true,(97361/500000)⟩⟩, .regular ⟨.polynomial 15,[51, 39, 7, 57, 49, 42, 14],⟨areaIndex (2,4,7),true,(48741/250000)⟩⟩,
   .regular ⟨.polynomial 16,[59, 35, 50, 46, 57, 38, 21],⟨areaIndex (2,4,8),true,(230487/1000000)⟩⟩, .regular ⟨.polynomial 17,[48, 31, 39, 41, 47, 33, 18],⟨areaIndex (3,7,8),true,(19103/200000)⟩⟩,
   .regular ⟨.polynomial 18,[54, 62, 65, 50, 71, 33, 30],⟨areaIndex (5,7,9),true,(26333/200000)⟩⟩, .regular ⟨.polynomial 19,[71, 8, 54],⟨areaIndex (0,1,4),true,(11793/40000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 11, 39],⟨areaIndex (0,3,5),true,(160791/500000)⟩⟩, .regular ⟨.polynomial 21,[67, 12, 13],⟨areaIndex (0,4,5),true,(291353/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[27, 15, 41],⟨areaIndex (1,3,8),false,(667281/1000000)⟩⟩, .regular ⟨.polynomial 23,[27, 16, 15],⟨areaIndex (1,4,8),false,(111283/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(111283/200000)⟩, ⟨areaIndex (1,3,8),false,(667281/1000000)⟩, ⟨areaIndex (0,4,5),true,(291353/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(160791/500000)⟩, ⟨areaIndex (0,1,4),true,(11793/40000)⟩, ⟨areaIndex (5,7,9),true,(26333/200000)⟩,
   ⟨areaIndex (3,7,8),true,(19103/200000)⟩, ⟨areaIndex (2,4,8),true,(230487/1000000)⟩, ⟨areaIndex (2,4,7),true,(48741/250000)⟩,
   ⟨areaIndex (2,3,7),true,(97361/500000)⟩, ⟨areaIndex (0,3,8),true,(125501/1000000)⟩, ⟨areaIndex (1,3,8),true,(279949/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[25, 7, 16],⟨areaIndex (2,5,8),false,(277909/500000)⟩⟩, .regular ⟨.polynomial 24,[26, 51, 17],⟨areaIndex (2,4,8),false,(101461/200000)⟩⟩,
   .regular ⟨.polynomial 25,[53, 49, 7],⟨areaIndex (2,5,9),true,(63533/200000)⟩⟩, .regular ⟨.polynomial 26,[46, 9, 41],⟨areaIndex (3,5,7),true,(56303/200000)⟩⟩,
   .regular ⟨.polynomial 27,[20, 44, 42],⟨areaIndex (4,5,7),true,(35159/125000)⟩⟩, .regular ⟨.polynomial 28,[57],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .support 29 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [71, 5] ⟨areaIndex (1,2,5),true,(127413/1000000)⟩, .support 30 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [72, 7] ⟨areaIndex (1,2,4),true,(509/4000)⟩,
   .support 31 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [73, 9] ⟨areaIndex (1,2,3),true,(48507/500000)⟩, .support 32 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [3, 7] ⟨areaIndex (2,8,9),false,(303511/500000)⟩,
   .support 33 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [17, 0] ⟨areaIndex (4,8,9),true,(93721/1000000)⟩, .regular ⟨.polynomial 34,[13],⟨areaIndex (0,2,5),true,(291353/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(291353/1000000)⟩, ⟨areaIndex (4,8,9),true,(93721/1000000)⟩, ⟨areaIndex (2,8,9),false,(303511/500000)⟩,
   ⟨areaIndex (1,2,3),true,(48507/500000)⟩, ⟨areaIndex (1,2,4),true,(509/4000)⟩, ⟨areaIndex (1,2,5),true,(127413/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (4,5,7),true,(35159/125000)⟩, ⟨areaIndex (3,5,7),true,(56303/200000)⟩,
   ⟨areaIndex (2,5,9),true,(63533/200000)⟩, ⟨areaIndex (2,4,8),false,(101461/200000)⟩, ⟨areaIndex (2,5,8),false,(277909/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[58],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 36,[65],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[49, 70, 82, 90, 86, 77, 58],⟨areaIndex (3,4,7),true,(106353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, false⟩,[50, 71, 83, 91, 85, 73, 4],⟨areaIndex (4,7,8),true,(60029/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[46, 32, 31, 86, 30, 1, 12],⟨areaIndex (3,7,8),true,(127287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[45, 12, 29, 76, 81, 37, 14],⟨areaIndex (2,7,9),true,(59427/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[46, 34, 35, 76, 96, 51, 50],⟨areaIndex (0,2,8),false,(742813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[47, 35, 36, 77, 10, 74, 73],⟨areaIndex (2,3,8),true,(291529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[48, 36, 37, 78, 13, 45],⟨areaIndex (2,5,8),false,(15423/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[49, 37, 38, 79, 82, 65, 40],⟨areaIndex (3,8,9),true,(14239/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[9, 65, 72, 2, 10, 25],⟨areaIndex (0,5,8),true,(25759/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[10, 66, 73, 3, 14, 52],⟨areaIndex (1,3,8),false,(17941/31250)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(17941/31250)⟩, ⟨areaIndex (0,5,8),true,(25759/200000)⟩, ⟨areaIndex (3,8,9),true,(14239/125000)⟩,
   ⟨areaIndex (2,5,8),false,(15423/31250)⟩, ⟨areaIndex (2,3,8),true,(291529/1000000)⟩, ⟨areaIndex (0,2,8),false,(742813/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(59427/500000)⟩, ⟨areaIndex (3,7,8),true,(127287/1000000)⟩, ⟨areaIndex (4,7,8),true,(60029/500000)⟩,
   ⟨areaIndex (3,4,7),true,(106353/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[11, 67, 74, 4, 16, 87, 52],⟨areaIndex (1,4,8),false,(461559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[12, 68, 75, 5, 12],⟨areaIndex (2,3,8),false,(107/200)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[13, 69, 76, 6, 81, 51],⟨areaIndex (2,4,8),false,(483577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[14, 70, 77, 7, 79, 73],⟨areaIndex (4,5,8),true,(99767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[53, 23, 79, 36, 106, 32, 105],⟨areaIndex (0,1,7),true,(114291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[54, 24, 80, 37, 104, 17],⟨areaIndex (0,2,7),true,(12139/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 68, 78, 81, 83, 49, 8],⟨areaIndex (3,7,9),true,(6837/62500)⟩⟩, .regular ⟨.polynomial 37,[79, 14],⟨areaIndex (2,3,5),true,(727137/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[80, 16],⟨areaIndex (2,4,5),true,(179977/250000)⟩⟩, .regular ⟨.polynomial 39,[3, 47, 42],⟨areaIndex (0,2,3),true,(26399/62500)⟩⟩,
   .regular ⟨.polynomial 40,[4, 102, 16],⟨areaIndex (0,2,9),true,(83311/250000)⟩⟩, .regular ⟨.polynomial 41,[45, 12, 78],⟨areaIndex (0,3,5),true,(10853/31250)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(10853/31250)⟩, ⟨areaIndex (0,2,9),true,(83311/250000)⟩, ⟨areaIndex (0,2,3),true,(26399/62500)⟩,
   ⟨areaIndex (2,4,5),true,(179977/250000)⟩, ⟨areaIndex (2,3,5),true,(727137/1000000)⟩, ⟨areaIndex (3,7,9),true,(6837/62500)⟩,
   ⟨areaIndex (0,2,7),true,(12139/100000)⟩, ⟨areaIndex (0,1,7),true,(114291/1000000)⟩, ⟨areaIndex (4,5,8),true,(99767/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(483577/1000000)⟩, ⟨areaIndex (2,3,8),false,(107/200)⟩, ⟨areaIndex (1,4,8),false,(461559/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 42,[106, 13, 8],⟨areaIndex (0,4,5),true,(160781/500000)⟩⟩, .regular ⟨.polynomial 0,[65, 95, 9],⟨areaIndex (1,5,8),false,(50281/100000)⟩⟩,
   .regular ⟨.polynomial 43,[97, 95, 22],⟨areaIndex (1,4,8),true,(153029/500000)⟩⟩, .regular ⟨.polynomial 43,[14, 98, 96],⟨areaIndex (4,7,8),false,(275559/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[91, 22, 45],⟨areaIndex (2,5,9),true,(343519/1000000)⟩⟩, .regular ⟨.polynomial 45,[13, 25, 79],⟨areaIndex (4,5,7),true,(12513/40000)⟩⟩,
   .regular ⟨.polynomial 46,[120, 92, 30, 107, 23],⟨areaIndex (1,2,5),true,(72181/500000)⟩⟩, .regular ⟨.polynomial 3,[98, 2, 96, 10, 30],⟨areaIndex (2,4,9),true,(29667/250000)⟩⟩,
   .regular ⟨.polynomial 47,[10, 88, 116, 97, 30],⟨areaIndex (0,3,9),true,(168053/1000000)⟩⟩, .regular ⟨.polynomial 4,[13, 89, 98, 91, 31],⟨areaIndex (3,5,9),true,(249257/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[13, 90, 2, 92, 32],⟨areaIndex (4,5,9),true,(254861/1000000)⟩⟩, .regular ⟨.polynomial 49,[35, 90, 11, 97, 34],⟨areaIndex (0,5,8),true,(2136/15625)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(2136/15625)⟩, ⟨areaIndex (4,5,9),true,(254861/1000000)⟩, ⟨areaIndex (3,5,9),true,(249257/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(168053/1000000)⟩, ⟨areaIndex (2,4,9),true,(29667/250000)⟩, ⟨areaIndex (1,2,5),true,(72181/500000)⟩,
   ⟨areaIndex (4,5,7),true,(12513/40000)⟩, ⟨areaIndex (2,5,9),true,(343519/1000000)⟩, ⟨areaIndex (4,7,8),false,(275559/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(153029/500000)⟩, ⟨areaIndex (1,5,8),false,(50281/100000)⟩, ⟨areaIndex (0,4,5),true,(160781/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 50,[36, 6, 11, 99, 73],⟨areaIndex (0,5,7),true,(34327/250000)⟩⟩, .regular ⟨.polynomial 6,[6, 21, 109, 99, 74],⟨areaIndex (1,5,8),true,(235973/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[17, 93, 100, 96, 37],⟨areaIndex (4,5,8),true,(102423/1000000)⟩⟩, .regular ⟨.polynomial 51,[110, 99, 108, 59, 11],⟨areaIndex (1,2,7),true,(48593/500000)⟩⟩,
   .regular ⟨.polynomial 9,[20, 120, 6, 22, 105, 3, 76],⟨areaIndex (0,3,7),true,(8353/62500)⟩⟩, .regular ⟨.polynomial 52,[108, 65, 99, 1, 21, 112, 78],⟨areaIndex (1,3,7),true,(113149/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[21, 111, 3, 2, 104, 113, 27],⟨areaIndex (1,5,7),true,(212691/1000000)⟩⟩, .regular ⟨.polynomial 53,[127, 106, 40, 43, 2, 22, 42],⟨areaIndex (0,4,7),true,(15363/100000)⟩⟩,
   .regular ⟨.polynomial 13,[128, 106, 101, 44, 126, 24, 81],⟨areaIndex (0,3,8),true,(37191/250000)⟩⟩, .regular ⟨.polynomial 54,[26, 45, 125, 25, 12, 108, 81],⟨areaIndex (0,3,7),true,(139051/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[118, 106, 7, 6, 19, 109, 20],⟨areaIndex (2,4,7),true,(6399/31250)⟩⟩, .regular ⟨.polynomial 55,[8, 120, 9, 103, 20, 13, 87],⟨areaIndex (3,8,9),true,(122233/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(122233/1000000)⟩, ⟨areaIndex (2,4,7),true,(6399/31250)⟩, ⟨areaIndex (0,3,7),true,(139051/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(37191/250000)⟩, ⟨areaIndex (0,4,7),true,(15363/100000)⟩, ⟨areaIndex (1,5,7),true,(212691/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(113149/1000000)⟩, ⟨areaIndex (0,3,7),true,(8353/62500)⟩, ⟨areaIndex (1,2,7),true,(48593/500000)⟩,
   ⟨areaIndex (4,5,8),true,(102423/1000000)⟩, ⟨areaIndex (1,5,8),true,(235973/1000000)⟩, ⟨areaIndex (0,5,7),true,(34327/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 56,[28, 128, 24, 42, 48, 29, 94],⟨areaIndex (5,7,9),true,(161913/1000000)⟩⟩, .regular ⟨.polynomial 19,[32, 5, 120],⟨areaIndex (0,1,4),true,(360921/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 14, 105],⟨areaIndex (0,3,5),true,(94617/250000)⟩⟩, .regular ⟨.polynomial 21,[133, 15, 12],⟨areaIndex (0,4,5),true,(332127/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[12, 121, 112],⟨areaIndex (1,2,8),true,(141593/500000)⟩⟩, .regular ⟨.polynomial 58,[11, 122, 48],⟨areaIndex (1,3,8),true,(83359/250000)⟩⟩,
   .regular ⟨.polynomial 23,[94, 27, 15],⟨areaIndex (1,5,8),false,(59137/125000)⟩⟩, .regular ⟨.polynomial 59,[12, 123, 6],⟨areaIndex (1,5,9),true,(116901/250000)⟩⟩,
   .regular ⟨.polynomial 25,[119, 50, 7],⟨areaIndex (2,5,9),true,(373767/1000000)⟩⟩, .regular ⟨.polynomial 28,[25],⟨areaIndex (2,4,5),false,(220333/250000)⟩⟩,
   .regular ⟨.polynomial 60,[23],⟨areaIndex (2,5,9),false,(745139/1000000)⟩⟩, .regular ⟨.polynomial 60,[2],⟨areaIndex (4,5,9),false,(626233/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(626233/1000000)⟩, ⟨areaIndex (2,5,9),false,(745139/1000000)⟩, ⟨areaIndex (2,4,5),false,(220333/250000)⟩,
   ⟨areaIndex (2,5,9),true,(373767/1000000)⟩, ⟨areaIndex (1,5,9),true,(116901/250000)⟩, ⟨areaIndex (1,5,8),false,(59137/125000)⟩,
   ⟨areaIndex (1,3,8),true,(83359/250000)⟩, ⟨areaIndex (1,2,8),true,(141593/500000)⟩, ⟨areaIndex (0,4,5),true,(332127/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(94617/250000)⟩, ⟨areaIndex (0,1,4),true,(360921/1000000)⟩, ⟨areaIndex (5,7,9),true,(161913/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.support 29 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [7, 51] ⟨areaIndex (1,2,5),true,(29313/200000)⟩, .support 30 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [8, 48] ⟨areaIndex (1,2,4),true,(155417/1000000)⟩,
   .support 31 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [9, 50] ⟨areaIndex (1,2,3),true,(6213/50000)⟩, .regular ⟨.polynomial 34,[11],⟨areaIndex (0,2,5),true,(332127/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[43],⟨areaIndex (2,3,4),false,(70023/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[114, 23, 19, 48, 42, 141, 130],⟨areaIndex (2,7,9),true,(8019/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[115, 24, 20, 49, 148, 39, 123],⟨areaIndex (4,7,8),true,(32869/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[114, 135, 147, 50, 22, 13, 19],⟨areaIndex (3,7,8),true,(156683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[111, 2, 148, 50, 16, 47, 33],⟨areaIndex (4,5,7),true,(167077/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[109, 0, 26, 140, 145, 37, 12],⟨areaIndex (2,7,9),true,(128811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[110, 31, 32, 43, 160, 115, 114],⟨areaIndex (0,2,8),false,(146333/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[111, 32, 33, 44, 8, 138, 51],⟨areaIndex (2,3,8),true,(330429/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(330429/1000000)⟩, ⟨areaIndex (0,2,8),false,(146333/200000)⟩, ⟨areaIndex (2,7,9),true,(128811/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(167077/500000)⟩, ⟨areaIndex (3,7,8),true,(156683/1000000)⟩, ⟨areaIndex (4,7,8),true,(32869/250000)⟩,
   ⟨areaIndex (2,7,9),true,(8019/62500)⟩, ⟨areaIndex (2,3,4),false,(70023/250000)⟩, ⟨areaIndex (0,2,5),true,(332127/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(6213/50000)⟩, ⟨areaIndex (1,2,4),true,(155417/1000000)⟩, ⟨areaIndex (1,2,5),true,(29313/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[112, 33, 34, 45, 11, 14],⟨areaIndex (2,5,8),false,(455937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[113, 34, 35, 46, 146, 129, 39],⟨areaIndex (3,8,9),true,(147247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,5,8, false⟩,[61, 7, 143, 145, 19, 35],⟨areaIndex (5,7,8),false,(26181/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[74, 130, 137, 3, 11, 24],⟨areaIndex (0,5,8),true,(75237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[75, 131, 138, 4, 13, 117],⟨areaIndex (1,3,8),false,(285659/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[76, 132, 139, 5, 15, 152, 117],⟨areaIndex (1,4,8),false,(458671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[77, 133, 140, 6, 145, 20],⟨areaIndex (2,4,8),false,(60429/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[21, 10, 142, 32, 169, 29, 168],⟨areaIndex (0,1,7),true,(121271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[22, 11, 143, 33, 167, 16],⟨areaIndex (0,2,7),true,(67069/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[8, 131, 141, 144, 61, 9],⟨areaIndex (2,3,7),true,(215717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 132, 142, 145, 147, 48, 8],⟨areaIndex (3,7,9),true,(135937/1000000)⟩⟩, .regular ⟨.polynomial 37,[143, 15],⟨areaIndex (2,3,5),true,(756533/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(756533/1000000)⟩, ⟨areaIndex (3,7,9),true,(135937/1000000)⟩, ⟨areaIndex (2,3,7),true,(215717/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(67069/500000)⟩, ⟨areaIndex (0,1,7),true,(121271/1000000)⟩, ⟨areaIndex (2,4,8),false,(60429/125000)⟩,
   ⟨areaIndex (1,4,8),false,(458671/1000000)⟩, ⟨areaIndex (1,3,8),false,(285659/500000)⟩, ⟨areaIndex (0,5,8),true,(75237/500000)⟩,
   ⟨areaIndex (5,7,8),false,(26181/100000)⟩, ⟨areaIndex (3,8,9),true,(147247/1000000)⟩, ⟨areaIndex (2,5,8),false,(455937/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 38,[144, 17],⟨areaIndex (2,4,5),true,(365663/500000)⟩⟩, .regular ⟨.polynomial 39,[4, 39, 3],⟨areaIndex (0,2,3),true,(244453/500000)⟩⟩,
   .regular ⟨.polynomial 40,[5, 166, 16],⟨areaIndex (0,2,9),true,(355949/1000000)⟩⟩, .regular ⟨.polynomial 41,[42, 11, 142],⟨areaIndex (0,3,5),true,(196119/500000)⟩⟩,
   .regular ⟨.polynomial 61,[46, 157, 20],⟨areaIndex (1,3,8),true,(22677/62500)⟩⟩, .regular ⟨.polynomial 43,[160, 158, 22],⟨areaIndex (1,4,8),true,(79369/250000)⟩⟩,
   .regular ⟨.polynomial 44,[153, 20, 41],⟨areaIndex (2,5,9),true,(95931/250000)⟩⟩, .regular ⟨.polynomial 62,[146, 23, 141],⟨areaIndex (3,5,7),true,(342683/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[182, 154, 28, 39, 21],⟨areaIndex (1,2,5),true,(16401/100000)⟩⟩, .regular ⟨.polynomial 3,[160, 2, 158, 8, 92],⟨areaIndex (2,4,9),true,(3909/31250)⟩⟩,
   .regular ⟨.polynomial 47,[8, 150, 178, 159, 29],⟨areaIndex (0,3,9),true,(41137/200000)⟩⟩, .regular ⟨.polynomial 63,[32, 61, 169, 160, 94],⟨areaIndex (1,3,9),true,(26327/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(26327/250000)⟩, ⟨areaIndex (0,3,9),true,(41137/200000)⟩, ⟨areaIndex (2,4,9),true,(3909/31250)⟩,
   ⟨areaIndex (1,2,5),true,(16401/100000)⟩, ⟨areaIndex (3,5,7),true,(342683/1000000)⟩, ⟨areaIndex (2,5,9),true,(95931/250000)⟩,
   ⟨areaIndex (1,4,8),true,(79369/250000)⟩, ⟨areaIndex (1,3,8),true,(22677/62500)⟩, ⟨areaIndex (0,3,5),true,(196119/500000)⟩,
   ⟨areaIndex (0,2,9),true,(355949/1000000)⟩, ⟨areaIndex (0,2,3),true,(244453/500000)⟩, ⟨areaIndex (2,4,5),true,(365663/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 4,[12, 152, 161, 154, 31],⟨areaIndex (3,5,9),true,(282073/1000000)⟩⟩, .regular ⟨.polynomial 48,[12, 153, 3, 155, 37],⟨areaIndex (2,3,4),true,(127183/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[13, 154, 4, 156, 33],⟨areaIndex (4,5,9),true,(142179/500000)⟩⟩, .regular ⟨.polynomial 64,[35, 7, 11, 162, 98],⟨areaIndex (0,5,7),true,(82851/500000)⟩⟩,
   .regular ⟨.polynomial 49,[36, 155, 12, 162, 99],⟨areaIndex (0,5,8),true,(15471/100000)⟩⟩, .regular ⟨.polynomial 7,[16, 156, 163, 159, 100],⟨areaIndex (4,5,8),true,(51797/500000)⟩⟩,
   .regular ⟨.polynomial 65,[59, 162, 171, 165, 27],⟨areaIndex (1,2,7),true,(108587/1000000)⟩⟩, .regular ⟨.polynomial 66,[50, 1, 13, 165, 24],⟨areaIndex (1,5,8),true,(121953/500000)⟩⟩,
   .regular ⟨.polynomial 67,[167, 59, 164, 16, 166, 58, 150],⟨areaIndex (5,7,8),true,(10249/100000)⟩⟩, .regular ⟨.polynomial 9,[21, 185, 8, 24, 170, 5, 46],⟨areaIndex (0,3,7),true,(165881/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[8, 63, 164, 3, 22, 177, 48],⟨areaIndex (1,3,7),true,(60991/500000)⟩⟩, .regular ⟨.polynomial 68,[23, 176, 162, 4, 169, 0, 93],⟨areaIndex (1,5,7),true,(106999/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(106999/500000)⟩, ⟨areaIndex (1,3,7),true,(60991/500000)⟩, ⟨areaIndex (0,3,7),true,(165881/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(10249/100000)⟩, ⟨areaIndex (1,5,8),true,(121953/500000)⟩, ⟨areaIndex (1,2,7),true,(108587/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(51797/500000)⟩, ⟨areaIndex (0,5,8),true,(15471/100000)⟩, ⟨areaIndex (0,5,7),true,(82851/500000)⟩,
   ⟨areaIndex (4,5,9),true,(142179/500000)⟩, ⟨areaIndex (2,3,4),true,(127183/1000000)⟩, ⟨areaIndex (3,5,9),true,(282073/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 69,[11, 5, 17, 1, 173, 0, 107],⟨areaIndex (1,7,9),true,(107319/1000000)⟩⟩, .regular ⟨.polynomial 11,[24, 178, 7, 6, 171, 180, 30],⟨areaIndex (1,5,7),true,(217629/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[194, 172, 167, 46, 192, 26, 52],⟨areaIndex (0,3,8),true,(15621/100000)⟩⟩, .regular ⟨.polynomial 70,[5, 173, 43, 47, 0, 174, 110],⟨areaIndex (0,7,8),true,(124417/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[29, 48, 192, 28, 17, 175, 53],⟨areaIndex (0,3,7),true,(180683/1000000)⟩⟩, .regular ⟨.polynomial 14,[187, 173, 168, 10, 24, 176, 58],⟨areaIndex (2,3,7),true,(45819/200000)⟩⟩,
   .regular ⟨.polynomial 16,[52, 169, 24, 30, 61, 172, 155],⟨areaIndex (2,4,8),true,(3547/12500)⟩⟩, .regular ⟨.polynomial 71,[18, 25, 59, 172, 19, 13, 156],⟨areaIndex (4,8,9),true,(4543/31250)⟩⟩,
   .regular ⟨.polynomial 56,[32, 196, 28, 46, 52, 33, 162],⟨areaIndex (5,7,9),true,(190963/1000000)⟩⟩, .regular ⟨.polynomial 72,[37, 4, 10],⟨areaIndex (0,1,3),true,(6624/15625)⟩⟩,
   .regular ⟨.polynomial 73,[37, 6, 178],⟨areaIndex (0,2,8),true,(70311/200000)⟩⟩, .regular ⟨.polynomial 20,[8, 18, 174],⟨areaIndex (0,3,5),true,(5049/12500)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(5049/12500)⟩, ⟨areaIndex (0,2,8),true,(70311/200000)⟩, ⟨areaIndex (0,1,3),true,(6624/15625)⟩,
   ⟨areaIndex (5,7,9),true,(190963/1000000)⟩, ⟨areaIndex (4,8,9),true,(4543/31250)⟩, ⟨areaIndex (2,4,8),true,(3547/12500)⟩,
   ⟨areaIndex (2,3,7),true,(45819/200000)⟩, ⟨areaIndex (0,3,7),true,(180683/1000000)⟩, ⟨areaIndex (0,7,8),true,(124417/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(15621/100000)⟩, ⟨areaIndex (1,5,7),true,(217629/1000000)⟩, ⟨areaIndex (1,7,9),true,(107319/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 21,[202, 19, 18],⟨areaIndex (0,4,5),true,(43913/125000)⟩⟩, .regular ⟨.polynomial 57,[18, 190, 181],⟨areaIndex (1,2,8),true,(294587/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[15, 191, 54],⟨areaIndex (1,3,8),true,(74333/200000)⟩⟩, .regular ⟨.polynomial 59,[13, 14, 6],⟨areaIndex (1,5,9),true,(515911/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[187, 184, 19],⟨areaIndex (2,5,8),true,(28849/100000)⟩⟩, .regular ⟨.polynomial 25,[188, 55, 8],⟨areaIndex (2,5,9),true,(206387/500000)⟩⟩,
   .regular ⟨.polynomial 60,[27],⟨areaIndex (2,5,9),false,(357821/500000)⟩⟩, .regular ⟨.polynomial 60,[1],⟨areaIndex (4,5,9),false,(293613/500000)⟩⟩,
   .support 30 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [6, 50] ⟨areaIndex (1,2,4),true,(81253/500000)⟩, .support 31 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [7, 52] ⟨areaIndex (1,2,3),true,(32517/250000)⟩,
   .regular ⟨.polynomial 34,[9],⟨areaIndex (0,2,5),true,(43913/125000)⟩⟩, .regular ⟨.polynomial 36,[33],⟨areaIndex (2,4,5),false,(872817/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(872817/1000000)⟩, ⟨areaIndex (0,2,5),true,(43913/125000)⟩, ⟨areaIndex (1,2,3),true,(32517/250000)⟩,
   ⟨areaIndex (1,2,4),true,(81253/500000)⟩, ⟨areaIndex (4,5,9),false,(293613/500000)⟩, ⟨areaIndex (2,5,9),false,(357821/500000)⟩,
   ⟨areaIndex (2,5,9),true,(206387/500000)⟩, ⟨areaIndex (2,5,8),true,(28849/100000)⟩, ⟨areaIndex (1,5,9),true,(515911/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(74333/200000)⟩, ⟨areaIndex (1,2,8),true,(294587/1000000)⟩, ⟨areaIndex (0,4,5),true,(43913/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 36,[47],⟨areaIndex (2,3,4),false,(134337/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[182, 26, 20, 53, 46, 209, 198],⟨areaIndex (2,7,9),true,(134657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[183, 27, 21, 54, 216, 44, 191],⟨areaIndex (4,7,8),true,(5827/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[182, 26, 215, 55, 24, 12, 61],⟨areaIndex (3,7,8),true,(90633/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[179, 2, 216, 55, 16, 52, 39],⟨areaIndex (3,5,7),true,(186179/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[177, 35, 33, 47, 227, 182, 181],⟨areaIndex (0,2,8),false,(729001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[178, 36, 34, 48, 8, 40, 54],⟨areaIndex (2,3,8),true,(70833/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[179, 37, 35, 49, 46, 7],⟨areaIndex (2,5,8),false,(436659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[180, 38, 36, 50, 216, 46, 14],⟨areaIndex (2,8,9),true,(43407/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[181, 39, 37, 51, 45, 197, 44],⟨areaIndex (3,8,9),true,(32507/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[141, 5, 205, 28, 232, 24, 231],⟨areaIndex (0,1,7),true,(31733/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[142, 198, 18, 4, 12, 23],⟨areaIndex (0,5,8),true,(10281/62500)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(10281/62500)⟩, ⟨areaIndex (0,1,7),true,(31733/250000)⟩, ⟨areaIndex (3,8,9),true,(32507/200000)⟩,
   ⟨areaIndex (2,8,9),true,(43407/200000)⟩, ⟨areaIndex (2,5,8),false,(436659/1000000)⟩, ⟨areaIndex (2,3,8),true,(70833/200000)⟩,
   ⟨areaIndex (0,2,8),false,(729001/1000000)⟩, ⟨areaIndex (3,5,7),true,(186179/500000)⟩, ⟨areaIndex (3,7,8),true,(90633/500000)⟩,
   ⟨areaIndex (4,7,8),true,(5827/40000)⟩, ⟨areaIndex (2,7,9),true,(134657/1000000)⟩, ⟨areaIndex (2,3,4),false,(134337/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[143, 199, 19, 5, 14, 185],⟨areaIndex (1,3,8),false,(280181/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[144, 200, 20, 6, 16, 220, 185],⟨areaIndex (1,4,8),false,(55897/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[145, 201, 21, 7, 145],⟨areaIndex (2,3,8),false,(52551/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[146, 202, 22, 8, 49, 15],⟨areaIndex (2,4,8),false,(116313/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[147, 203, 23, 9, 63, 206],⟨areaIndex (4,5,8),true,(104567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[17, 0, 24, 34, 56, 221],⟨areaIndex (1,5,8),true,(49807/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[10, 45, 210, 213, 19, 31],⟨areaIndex (0,2,7),true,(29939/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[11, 46, 211, 214, 67, 12],⟨areaIndex (2,3,7),true,(236557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[12, 47, 212, 215, 5, 207],⟨areaIndex (3,7,8),false,(4404/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[13, 48, 213, 216, 218, 56, 11],⟨areaIndex (3,7,9),true,(74039/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[14, 49, 214, 217, 60, 55, 38],⟨areaIndex (4,7,9),true,(16333/100000)⟩⟩, .regular ⟨.polynomial 75,[224, 50],⟨areaIndex (1,4,5),true,(35117/50000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(35117/50000)⟩, ⟨areaIndex (4,7,9),true,(16333/100000)⟩, ⟨areaIndex (3,7,9),true,(74039/500000)⟩,
   ⟨areaIndex (3,7,8),false,(4404/15625)⟩, ⟨areaIndex (2,3,7),true,(236557/1000000)⟩, ⟨areaIndex (0,2,7),true,(29939/200000)⟩,
   ⟨areaIndex (1,5,8),true,(49807/200000)⟩, ⟨areaIndex (4,5,8),true,(104567/1000000)⟩, ⟨areaIndex (2,4,8),false,(116313/250000)⟩,
   ⟨areaIndex (2,3,8),false,(52551/100000)⟩, ⟨areaIndex (1,4,8),false,(55897/125000)⟩, ⟨areaIndex (1,3,8),false,(280181/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 37,[216, 20],⟨areaIndex (2,3,5),true,(195279/250000)⟩⟩, .regular ⟨.polynomial 38,[217, 22],⟨areaIndex (2,4,5),true,(29821/40000)⟩⟩,
   .regular ⟨.polynomial 76,[15, 45, 51],⟨areaIndex (0,1,3),true,(429597/1000000)⟩⟩, .regular ⟨.polynomial 39,[8, 46, 7],⟨areaIndex (0,2,3),true,(113387/200000)⟩⟩,
   .regular ⟨.polynomial 77,[9, 48, 220],⟨areaIndex (0,2,8),true,(45889/125000)⟩⟩, .regular ⟨.polynomial 41,[50, 17, 216],⟨areaIndex (0,3,5),true,(206853/500000)⟩⟩,
   .regular ⟨.polynomial 78,[39, 12, 217],⟨areaIndex (1,3,5),true,(7137/10000)⟩⟩, .regular ⟨.polynomial 61,[56, 232, 27],⟨areaIndex (1,3,8),true,(49531/125000)⟩⟩,
   .regular ⟨.polynomial 43,[235, 233, 29],⟨areaIndex (1,4,8),true,(13267/40000)⟩⟩, .regular ⟨.polynomial 44,[228, 31, 48],⟨areaIndex (2,5,9),true,(20931/50000)⟩⟩,
   .regular ⟨.polynomial 62,[221, 30, 61],⟨areaIndex (3,5,7),true,(94189/250000)⟩⟩, .regular ⟨.polynomial 46,[257, 42, 36, 45, 29],⟨areaIndex (1,2,5),true,(44691/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(44691/250000)⟩, ⟨areaIndex (3,5,7),true,(94189/250000)⟩, ⟨areaIndex (2,5,9),true,(20931/50000)⟩,
   ⟨areaIndex (1,4,8),true,(13267/40000)⟩, ⟨areaIndex (1,3,8),true,(49531/125000)⟩, ⟨areaIndex (1,3,5),true,(7137/10000)⟩,
   ⟨areaIndex (0,3,5),true,(206853/500000)⟩, ⟨areaIndex (0,2,8),true,(45889/125000)⟩, ⟨areaIndex (0,2,3),true,(113387/200000)⟩,
   ⟨areaIndex (0,1,3),true,(429597/1000000)⟩, ⟨areaIndex (2,4,5),true,(29821/40000)⟩, ⟨areaIndex (2,3,5),true,(195279/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 79,[37, 228, 7, 231, 28],⟨areaIndex (0,2,7),true,(9563/62500)⟩⟩, .regular ⟨.polynomial 3,[71, 3, 234, 11, 168],⟨areaIndex (2,4,9),true,(135143/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[13, 230, 31, 233, 30],⟨areaIndex (2,3,7),true,(241793/1000000)⟩⟩, .regular ⟨.polynomial 81,[234, 30, 5, 231, 31],⟨areaIndex (2,7,9),true,(67691/500000)⟩⟩,
   .regular ⟨.polynomial 82,[12, 229, 61, 74, 25],⟨areaIndex (0,3,4),true,(17267/125000)⟩⟩, .regular ⟨.polynomial 47,[13, 229, 0, 238, 40],⟨areaIndex (0,3,9),true,(30507/125000)⟩⟩,
   .regular ⟨.polynomial 63,[44, 77, 11, 239, 173],⟨areaIndex (1,3,9),true,(11363/100000)⟩⟩, .regular ⟨.polynomial 4,[18, 231, 240, 233, 42],⟨areaIndex (3,5,9),true,(30257/100000)⟩⟩,
   .regular ⟨.polynomial 48,[18, 232, 6, 234, 48],⟨areaIndex (2,3,4),true,(8717/62500)⟩⟩, .regular ⟨.polynomial 48,[19, 233, 7, 235, 44],⟨areaIndex (4,5,9),true,(152419/500000)⟩⟩,
   .regular ⟨.polynomial 64,[47, 11, 16, 241, 177],⟨areaIndex (0,5,7),true,(94173/500000)⟩⟩, .regular ⟨.polynomial 49,[48, 234, 17, 54, 178],⟨areaIndex (0,5,8),true,(20951/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(20951/125000)⟩, ⟨areaIndex (0,5,7),true,(94173/500000)⟩, ⟨areaIndex (4,5,9),true,(152419/500000)⟩,
   ⟨areaIndex (2,3,4),true,(8717/62500)⟩, ⟨areaIndex (3,5,9),true,(30257/100000)⟩, ⟨areaIndex (1,3,9),true,(11363/100000)⟩,
   ⟨areaIndex (0,3,9),true,(30507/125000)⟩, ⟨areaIndex (0,3,4),true,(17267/125000)⟩, ⟨areaIndex (2,7,9),true,(67691/500000)⟩,
   ⟨areaIndex (2,3,7),true,(241793/1000000)⟩, ⟨areaIndex (2,4,9),true,(135143/1000000)⟩, ⟨areaIndex (0,2,7),true,(9563/62500)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 7,[22, 235, 55, 238, 179],⟨areaIndex (4,5,8),true,(106023/1000000)⟩⟩, .regular ⟨.polynomial 83,[74, 241, 250, 10, 28],⟨areaIndex (1,2,7),true,(120029/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[60, 1, 17, 57, 34],⟨areaIndex (1,5,8),true,(272793/1000000)⟩⟩, .regular ⟨.polynomial 67,[246, 72, 243, 21, 58, 70, 229],⟨areaIndex (5,7,8),true,(60457/500000)⟩⟩,
   .regular ⟨.polynomial 9,[27, 264, 8, 15, 249, 5, 57],⟨areaIndex (0,3,7),true,(7627/40000)⟩⟩, .regular ⟨.polynomial 52,[8, 75, 243, 3, 28, 256, 53],⟨areaIndex (1,3,7),true,(65397/500000)⟩⟩,
   .regular ⟨.polynomial 68,[29, 255, 241, 4, 61, 0, 39],⟨areaIndex (1,5,7),true,(115639/500000)⟩⟩, .regular ⟨.polynomial 69,[11, 5, 21, 1, 252, 0, 186],⟨areaIndex (1,7,9),true,(62061/500000)⟩⟩,
   .regular ⟨.polynomial 84,[32, 253, 10, 58, 64, 11, 187],⟨areaIndex (1,4,9),true,(195063/1000000)⟩⟩, .regular ⟨.polynomial 85,[30, 252, 3, 58, 4, 21, 188],⟨areaIndex (0,1,7),true,(132289/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[17, 65, 247, 59, 272, 33, 58],⟨areaIndex (0,3,8),true,(83159/500000)⟩⟩, .regular ⟨.polynomial 86,[18, 25, 247, 60, 17, 33, 190],⟨areaIndex (0,4,9),true,(300383/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(300383/1000000)⟩, ⟨areaIndex (0,3,8),true,(83159/500000)⟩, ⟨areaIndex (0,1,7),true,(132289/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(195063/1000000)⟩, ⟨areaIndex (1,7,9),true,(62061/500000)⟩, ⟨areaIndex (1,5,7),true,(115639/500000)⟩,
   ⟨areaIndex (1,3,7),true,(65397/500000)⟩, ⟨areaIndex (0,3,7),true,(7627/40000)⟩, ⟨areaIndex (5,7,8),true,(60457/500000)⟩,
   ⟨areaIndex (1,5,8),true,(272793/1000000)⟩, ⟨areaIndex (1,2,7),true,(120029/1000000)⟩, ⟨areaIndex (4,5,8),true,(106023/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 70,[7, 67, 56, 61, 1, 255, 191],⟨areaIndex (0,7,8),true,(14791/100000)⟩⟩, .regular ⟨.polynomial 54,[39, 62, 273, 36, 19, 256, 66],⟨areaIndex (0,3,7),true,(102957/500000)⟩⟩,
   .regular ⟨.polynomial 87,[39, 63, 274, 36, 2, 257, 67],⟨areaIndex (0,4,7),true,(6753/31250)⟩⟩, .regular ⟨.polynomial 16,[66, 250, 30, 38, 73, 253, 236],⟨areaIndex (2,4,8),true,(15229/50000)⟩⟩,
   .regular ⟨.polynomial 56,[39, 276, 34, 24, 65, 42, 242],⟨areaIndex (5,7,9),true,(51951/250000)⟩⟩, .regular ⟨.polynomial 73,[28, 4, 257],⟨areaIndex (0,2,8),true,(196959/500000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 18, 253],⟨areaIndex (0,3,5),true,(213463/500000)⟩⟩, .regular ⟨.polynomial 21,[281, 19, 18],⟨areaIndex (0,4,5),true,(366631/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[18, 269, 260],⟨areaIndex (1,2,8),true,(306029/1000000)⟩⟩, .regular ⟨.polynomial 22,[37, 18, 256],⟨areaIndex (1,3,5),true,(762041/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[16, 271, 66],⟨areaIndex (1,3,8),true,(20253/50000)⟩⟩, .regular ⟨.polynomial 74,[266, 263, 19],⟨areaIndex (2,5,8),true,(153457/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(153457/500000)⟩, ⟨areaIndex (1,3,8),true,(20253/50000)⟩, ⟨areaIndex (1,3,5),true,(762041/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(306029/1000000)⟩, ⟨areaIndex (0,4,5),true,(366631/1000000)⟩, ⟨areaIndex (0,3,5),true,(213463/500000)⟩,
   ⟨areaIndex (0,2,8),true,(196959/500000)⟩, ⟨areaIndex (5,7,9),true,(51951/250000)⟩, ⟨areaIndex (2,4,8),true,(15229/50000)⟩,
   ⟨areaIndex (0,4,7),true,(6753/31250)⟩, ⟨areaIndex (0,3,7),true,(102957/500000)⟩, ⟨areaIndex (0,7,8),true,(14791/100000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 25,[267, 32, 7],⟨areaIndex (2,5,9),true,(218093/500000)⟩⟩, .regular ⟨.polynomial 28,[47],⟨areaIndex (2,4,9),false,(10179/40000)⟩⟩,
   .regular ⟨.polynomial 60,[28],⟨areaIndex (2,5,9),false,(347581/500000)⟩⟩, .regular ⟨.polynomial 60,[2],⟨areaIndex (4,5,9),false,(281907/500000)⟩⟩,
   .support 30 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [7, 62] ⟨areaIndex (1,2,4),true,(5383/31250)⟩, .support 31 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [8, 64] ⟨areaIndex (1,2,3),true,(138397/1000000)⟩,
   .support 32 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [4, 62] ⟨areaIndex (2,8,9),false,(466749/1000000)⟩, .support 33 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [15, 0] ⟨areaIndex (4,8,9),true,(165613/1000000)⟩,
   .regular ⟨.polynomial 34,[12],⟨areaIndex (0,2,5),true,(366631/1000000)⟩⟩, .regular ⟨.polynomial 36,[36],⟨areaIndex (2,4,5),false,(53783/62500)⟩⟩,
   .regular ⟨.polynomial 36,[56],⟨areaIndex (2,3,4),false,(10179/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[264, 29, 21, 25, 297, 50, 272],⟨areaIndex (4,7,8),true,(39207/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(39207/250000)⟩, ⟨areaIndex (2,3,4),false,(10179/40000)⟩, ⟨areaIndex (2,4,5),false,(53783/62500)⟩,
   ⟨areaIndex (0,2,5),true,(366631/1000000)⟩, ⟨areaIndex (4,8,9),true,(165613/1000000)⟩, ⟨areaIndex (2,8,9),false,(466749/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(138397/1000000)⟩, ⟨areaIndex (1,2,4),true,(5383/31250)⟩, ⟨areaIndex (4,5,9),false,(281907/500000)⟩,
   ⟨areaIndex (2,5,9),false,(347581/500000)⟩, ⟨areaIndex (2,4,9),false,(10179/40000)⟩, ⟨areaIndex (2,5,9),true,(218093/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[263, 28, 296, 26, 25, 13, 74],⟨areaIndex (3,7,8),true,(198411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[257, 36, 34, 52, 307, 262, 261],⟨areaIndex (0,2,8),false,(362307/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[258, 37, 35, 53, 8, 41, 61],⟨areaIndex (2,3,8),true,(380539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[259, 38, 36, 54, 51, 5],⟨areaIndex (2,5,8),false,(205891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[260, 39, 37, 55, 296, 50, 15],⟨areaIndex (2,8,9),true,(235157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[261, 40, 38, 56, 46, 277, 45],⟨areaIndex (3,8,9),true,(174327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[221, 277, 18, 3, 9, 23],⟨areaIndex (0,5,8),true,(182057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[222, 278, 19, 4, 13, 264],⟨areaIndex (1,3,8),false,(107879/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[223, 279, 20, 5, 15, 299, 264],⟨areaIndex (1,4,8),false,(425271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[224, 280, 21, 6, 57, 23],⟨areaIndex (1,5,8),true,(276191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[225, 281, 22, 7, 225],⟨areaIndex (2,3,8),false,(253543/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[226, 282, 23, 8, 50, 13],⟨areaIndex (2,4,8),false,(43391/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(43391/100000)⟩, ⟨areaIndex (2,3,8),false,(253543/500000)⟩, ⟨areaIndex (1,5,8),true,(276191/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(425271/1000000)⟩, ⟨areaIndex (1,3,8),false,(107879/200000)⟩, ⟨areaIndex (0,5,8),true,(182057/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(174327/1000000)⟩, ⟨areaIndex (2,8,9),true,(235157/1000000)⟩, ⟨areaIndex (2,5,8),false,(205891/500000)⟩,
   ⟨areaIndex (2,3,8),true,(380539/1000000)⟩, ⟨areaIndex (0,2,8),false,(362307/500000)⟩, ⟨areaIndex (3,7,8),true,(198411/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[227, 283, 24, 9, 70, 286],⟨areaIndex (4,5,8),true,(13489/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[228, 284, 25, 10, 23, 285, 21],⟨areaIndex (4,8,9),false,(309841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[16, 1, 26, 34, 24, 23],⟨areaIndex (2,8,9),false,(450813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[11, 47, 291, 294, 18, 33],⟨areaIndex (0,2,7),true,(21471/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,3, false⟩,[12, 48, 292, 295, 278, 33, 41],⟨areaIndex (0,3,7),false,(342733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[13, 49, 293, 296, 76, 14],⟨areaIndex (2,3,7),true,(262357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[14, 50, 294, 297, 76, 38],⟨areaIndex (2,4,7),true,(237163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[15, 51, 295, 298, 30, 14],⟨areaIndex (2,7,9),true,(151621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[16, 52, 296, 299, 301, 60, 14],⟨areaIndex (3,7,9),true,(79349/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,8, true⟩,[17, 53, 297, 300, 9, 8],⟨areaIndex (4,7,8),false,(26693/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[18, 54, 298, 301, 68, 60, 26],⟨areaIndex (4,7,9),true,(180349/1000000)⟩⟩, .regular ⟨.polynomial 75,[308, 55],⟨areaIndex (1,4,5),true,(180191/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(180191/250000)⟩, ⟨areaIndex (4,7,9),true,(180349/1000000)⟩, ⟨areaIndex (4,7,8),false,(26693/125000)⟩,
   ⟨areaIndex (3,7,9),true,(79349/500000)⟩, ⟨areaIndex (2,7,9),true,(151621/1000000)⟩, ⟨areaIndex (2,4,7),true,(237163/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(262357/1000000)⟩, ⟨areaIndex (0,3,7),false,(342733/1000000)⟩, ⟨areaIndex (0,2,7),true,(21471/125000)⟩,
   ⟨areaIndex (2,8,9),false,(450813/1000000)⟩, ⟨areaIndex (4,8,9),false,(309841/1000000)⟩, ⟨areaIndex (4,5,8),true,(13489/125000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 37,[300, 23],⟨areaIndex (2,3,5),true,(798261/1000000)⟩⟩, .regular ⟨.polynomial 38,[301, 25],⟨areaIndex (2,4,5),true,(378339/500000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 48, 8],⟨areaIndex (0,2,3),true,(640039/1000000)⟩⟩, .regular ⟨.polynomial 88,[11, 48, 8],⟨areaIndex (0,2,4),true,(625027/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[12, 51, 304],⟨areaIndex (0,2,8),true,(206339/500000)⟩⟩, .regular ⟨.polynomial 41,[54, 22, 300],⟨areaIndex (0,3,5),true,(3531/8000)⟩⟩,
   .regular ⟨.polynomial 42,[328, 23, 17],⟨areaIndex (0,4,5),true,(382969/1000000)⟩⟩, .regular ⟨.polynomial 78,[44, 21, 302],⟨areaIndex (1,3,5),true,(774251/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[62, 317, 31],⟨areaIndex (1,3,8),true,(84441/200000)⟩⟩, .regular ⟨.polynomial 61,[25, 318, 32],⟨areaIndex (1,3,7),false,(15499/62500)⟩⟩,
   .regular ⟨.polynomial 0,[290, 85, 21],⟨areaIndex (1,5,8),false,(44199/100000)⟩⟩, .regular ⟨.polynomial 43,[322, 320, 35],⟨areaIndex (1,4,8),true,(85707/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(85707/250000)⟩, ⟨areaIndex (1,5,8),false,(44199/100000)⟩, ⟨areaIndex (1,3,7),false,(15499/62500)⟩,
   ⟨areaIndex (1,3,8),true,(84441/200000)⟩, ⟨areaIndex (1,3,5),true,(774251/1000000)⟩, ⟨areaIndex (0,4,5),true,(382969/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(3531/8000)⟩, ⟨areaIndex (0,2,8),true,(206339/500000)⟩, ⟨areaIndex (0,2,4),true,(625027/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(640039/1000000)⟩, ⟨areaIndex (2,4,5),true,(378339/500000)⟩, ⟨areaIndex (2,3,5),true,(798261/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 43,[27, 321, 36],⟨areaIndex (1,4,7),false,(175443/1000000)⟩⟩, .regular ⟨.polynomial 44,[316, 17, 56],⟨areaIndex (2,5,9),true,(18097/40000)⟩⟩,
   .regular ⟨.polynomial 62,[309, 37, 70],⟨areaIndex (3,5,7),true,(16493/40000)⟩⟩, .regular ⟨.polynomial 46,[345, 51, 42, 54, 37],⟨areaIndex (1,2,5),true,(194231/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[43, 316, 11, 319, 36],⟨areaIndex (0,2,7),true,(35201/200000)⟩⟩, .regular ⟨.polynomial 89,[56, 322, 333, 38, 26],⟨areaIndex (1,2,3),true,(70817/500000)⟩⟩,
   .regular ⟨.polynomial 3,[81, 4, 323, 16, 257],⟨areaIndex (2,4,9),true,(147157/1000000)⟩⟩, .regular ⟨.polynomial 90,[17, 319, 63, 322, 39],⟨areaIndex (2,4,7),true,(119841/500000)⟩⟩,
   .regular ⟨.polynomial 81,[323, 39, 6, 320, 40],⟨areaIndex (2,7,9),true,(19411/125000)⟩⟩, .regular ⟨.polynomial 82,[18, 318, 70, 84, 34],⟨areaIndex (0,3,4),true,(20391/125000)⟩⟩,
   .regular ⟨.polynomial 47,[19, 318, 0, 327, 47],⟨areaIndex (0,3,9),true,(73381/250000)⟩⟩, .regular ⟨.polynomial 63,[5, 87, 15, 328, 262],⟨areaIndex (1,3,9),true,(31659/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(31659/250000)⟩, ⟨areaIndex (0,3,9),true,(73381/250000)⟩, ⟨areaIndex (0,3,4),true,(20391/125000)⟩,
   ⟨areaIndex (2,7,9),true,(19411/125000)⟩, ⟨areaIndex (2,4,7),true,(119841/500000)⟩, ⟨areaIndex (2,4,9),true,(147157/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(70817/500000)⟩, ⟨areaIndex (0,2,7),true,(35201/200000)⟩, ⟨areaIndex (1,2,5),true,(194231/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(16493/40000)⟩, ⟨areaIndex (2,5,9),true,(18097/40000)⟩, ⟨areaIndex (1,4,7),false,(175443/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 4,[23, 320, 329, 322, 49],⟨areaIndex (3,5,9),true,(162859/500000)⟩⟩, .regular ⟨.polynomial 91,[21, 322, 347, 88, 37],⟨areaIndex (0,3,4),true,(32771/200000)⟩⟩,
   .regular ⟨.polynomial 92,[14, 322, 77, 323, 36],⟨areaIndex (1,3,4),true,(3229/20000)⟩⟩, .regular ⟨.polynomial 48,[25, 323, 8, 325, 59],⟨areaIndex (2,3,4),true,(29817/200000)⟩⟩,
   .regular ⟨.polynomial 48,[26, 324, 9, 326, 53],⟨areaIndex (4,5,9),true,(330313/1000000)⟩⟩, .regular ⟨.polynomial 64,[56, 14, 23, 332, 268],⟨areaIndex (0,5,7),true,(26491/125000)⟩⟩,
   .regular ⟨.polynomial 49,[57, 325, 24, 66, 269],⟨areaIndex (0,5,8),true,(93473/500000)⟩⟩, .regular ⟨.polynomial 7,[29, 326, 67, 329, 270],⟨areaIndex (4,5,8),true,(1704/15625)⟩⟩,
   .regular ⟨.polynomial 51,[343, 332, 341, 12, 34],⟨areaIndex (1,2,7),true,(28977/200000)⟩⟩, .regular ⟨.polynomial 93,[28, 330, 355, 54, 45],⟨areaIndex (0,3,8),true,(17001/100000)⟩⟩,
   .regular ⟨.polynomial 66,[73, 2, 22, 70, 46],⟨areaIndex (1,5,8),true,(79851/250000)⟩⟩, .regular ⟨.polynomial 94,[23, 330, 0, 332, 51],⟨areaIndex (4,5,8),true,(57089/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(57089/500000)⟩, ⟨areaIndex (1,5,8),true,(79851/250000)⟩, ⟨areaIndex (0,3,8),true,(17001/100000)⟩,
   ⟨areaIndex (1,2,7),true,(28977/200000)⟩, ⟨areaIndex (4,5,8),true,(1704/15625)⟩, ⟨areaIndex (0,5,8),true,(93473/500000)⟩,
   ⟨areaIndex (0,5,7),true,(26491/125000)⟩, ⟨areaIndex (4,5,9),true,(330313/1000000)⟩, ⟨areaIndex (2,3,4),true,(29817/200000)⟩,
   ⟨areaIndex (1,3,4),true,(3229/20000)⟩, ⟨areaIndex (0,3,4),true,(32771/200000)⟩, ⟨areaIndex (3,5,9),true,(162859/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 67,[339, 2, 336, 30, 72, 82, 322],⟨areaIndex (5,7,8),true,(27617/200000)⟩⟩, .regular ⟨.polynomial 95,[12, 33, 23, 11, 342, 30, 276],⟨areaIndex (0,4,9),true,(172729/500000)⟩⟩,
   .regular ⟨.polynomial 96,[10, 8, 336, 21, 36, 84, 277],⟨areaIndex (0,4,7),true,(56167/250000)⟩⟩, .regular ⟨.polynomial 97,[11, 359, 335, 22, 344, 0, 46],⟨areaIndex (2,4,9),true,(5967/40000)⟩⟩,
   .regular ⟨.polynomial 9,[39, 360, 15, 23, 345, 10, 73],⟨areaIndex (0,3,7),true,(217611/1000000)⟩⟩, .regular ⟨.polynomial 98,[16, 36, 27, 7, 346, 10, 280],⟨areaIndex (0,8,9),true,(252171/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[353, 0, 351, 4, 30, 362, 44],⟨areaIndex (0,1,9),true,(51197/125000)⟩⟩, .regular ⟨.polynomial 100,[42, 31, 338, 74, 79, 16, 323],⟨areaIndex (2,3,8),true,(384807/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[16, 353, 341, 11, 0, 355, 56],⟨areaIndex (1,3,7),true,(72741/500000)⟩⟩, .regular ⟨.polynomial 68,[44, 354, 340, 12, 81, 0, 58],⟨areaIndex (1,5,7),true,(130513/500000)⟩⟩,
   .regular ⟨.polynomial 69,[21, 13, 32, 1, 351, 0, 285],⟨areaIndex (1,7,9),true,(151363/1000000)⟩⟩, .regular ⟨.polynomial 102,[0, 74, 367, 31, 4, 350, 80],⟨areaIndex (0,1,7),true,(160607/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(160607/1000000)⟩, ⟨areaIndex (1,7,9),true,(151363/1000000)⟩, ⟨areaIndex (1,5,7),true,(130513/500000)⟩,
   ⟨areaIndex (1,3,7),true,(72741/500000)⟩, ⟨areaIndex (2,3,8),true,(384807/1000000)⟩, ⟨areaIndex (0,1,9),true,(51197/125000)⟩,
   ⟨areaIndex (0,8,9),true,(252171/1000000)⟩, ⟨areaIndex (0,3,7),true,(217611/1000000)⟩, ⟨areaIndex (2,4,9),true,(5967/40000)⟩,
   ⟨areaIndex (0,4,7),true,(56167/250000)⟩, ⟨areaIndex (0,4,9),true,(172729/500000)⟩, ⟨areaIndex (5,7,8),true,(27617/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 13,[22, 84, 345, 75, 370, 47, 74],⟨areaIndex (0,3,8),true,(184333/1000000)⟩⟩, .regular ⟨.polynomial 86,[23, 35, 345, 76, 26, 47, 288],⟨areaIndex (0,4,9),true,(182101/500000)⟩⟩,
   .regular ⟨.polynomial 70,[9, 86, 73, 77, 1, 353, 289],⟨areaIndex (0,7,8),true,(172739/1000000)⟩⟩, .regular ⟨.polynomial 54,[54, 78, 371, 50, 28, 354, 84],⟨areaIndex (0,3,7),true,(114879/500000)⟩⟩,
   .regular ⟨.polynomial 87,[53, 79, 372, 50, 2, 355, 85],⟨areaIndex (0,4,7),true,(24507/100000)⟩⟩, .regular ⟨.polynomial 14,[45, 353, 348, 20, 44, 356, 42],⟨areaIndex (2,3,7),true,(141117/500000)⟩⟩,
   .regular ⟨.polynomial 15,[54, 354, 18, 21, 42, 357, 43],⟨areaIndex (2,4,7),true,(13061/50000)⟩⟩, .regular ⟨.polynomial 16,[86, 350, 43, 54, 94, 353, 336],⟨areaIndex (2,4,8),true,(64261/200000)⟩⟩,
   .regular ⟨.polynomial 55,[20, 32, 21, 352, 44, 31, 336],⟨areaIndex (3,8,9),true,(176761/1000000)⟩⟩, .regular ⟨.polynomial 56,[56, 377, 51, 36, 84, 60, 343],⟨areaIndex (5,7,9),true,(231141/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[41, 7, 358],⟨areaIndex (0,2,8),true,(27609/62500)⟩⟩, .regular ⟨.polynomial 20,[10, 28, 354],⟨areaIndex (0,3,5),true,(464279/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(464279/1000000)⟩, ⟨areaIndex (0,2,8),true,(27609/62500)⟩, ⟨areaIndex (5,7,9),true,(231141/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(176761/1000000)⟩, ⟨areaIndex (2,4,8),true,(64261/200000)⟩, ⟨areaIndex (2,4,7),true,(13061/50000)⟩,
   ⟨areaIndex (2,3,7),true,(141117/500000)⟩, ⟨areaIndex (0,4,7),true,(24507/100000)⟩, ⟨areaIndex (0,3,7),true,(114879/500000)⟩,
   ⟨areaIndex (0,7,8),true,(172739/1000000)⟩, ⟨areaIndex (0,4,9),true,(182101/500000)⟩, ⟨areaIndex (0,3,8),true,(184333/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 21,[382, 29, 24],⟨areaIndex (0,4,5),true,(98531/250000)⟩⟩, .regular ⟨.polynomial 103,[28, 51, 7],⟨areaIndex (1,2,3),true,(35827/200000)⟩⟩,
   .regular ⟨.polynomial 104,[29, 49, 7],⟨areaIndex (1,2,4),true,(115331/500000)⟩⟩, .regular ⟨.polynomial 105,[102, 28, 83],⟨areaIndex (1,2,5),true,(213651/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[31, 373, 364],⟨areaIndex (1,2,8),true,(66177/200000)⟩⟩, .regular ⟨.polynomial 22,[56, 30, 360],⟨areaIndex (1,3,5),true,(834609/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[21, 375, 89],⟨areaIndex (1,3,8),true,(436893/1000000)⟩⟩, .regular ⟨.polynomial 23,[55, 32, 31],⟨areaIndex (1,4,5),true,(77641/100000)⟩⟩,
   .regular ⟨.polynomial 23,[348, 56, 32],⟨areaIndex (1,5,8),false,(424571/1000000)⟩⟩, .regular ⟨.polynomial 74,[372, 369, 32],⟨areaIndex (2,5,8),true,(64817/200000)⟩⟩,
   .regular ⟨.polynomial 25,[373, 49, 12],⟨areaIndex (2,5,9),true,(479429/1000000)⟩⟩, .regular ⟨.polynomial 28,[69],⟨areaIndex (2,4,9),false,(121661/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(121661/500000)⟩, ⟨areaIndex (2,5,9),true,(479429/1000000)⟩, ⟨areaIndex (2,5,8),true,(64817/200000)⟩,
   ⟨areaIndex (1,5,8),false,(424571/1000000)⟩, ⟨areaIndex (1,4,5),true,(77641/100000)⟩, ⟨areaIndex (1,3,8),true,(436893/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(834609/1000000)⟩, ⟨areaIndex (1,2,8),true,(66177/200000)⟩, ⟨areaIndex (1,2,5),true,(213651/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(115331/500000)⟩, ⟨areaIndex (1,2,3),true,(35827/200000)⟩, ⟨areaIndex (0,4,5),true,(98531/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 28,[32],⟨areaIndex (2,4,5),false,(34033/40000)⟩⟩, .regular ⟨.polynomial 60,[44],⟨areaIndex (2,5,9),false,(669687/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[3],⟨areaIndex (4,5,9),false,(520571/1000000)⟩⟩, .support 32 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [3, 87] ⟨areaIndex (2,8,9),false,(105637/250000)⟩,
   .support 33 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [20, 0] ⟨areaIndex (4,8,9),true,(18859/100000)⟩, .regular ⟨.polynomial 34,[16],⟨areaIndex (0,2,5),true,(98531/250000)⟩⟩,
   .regular ⟨.polynomial 36,[76],⟨areaIndex (2,3,4),false,(121661/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[368, 34, 27, 31, 401, 67, 376],⟨areaIndex (4,7,8),true,(167547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[367, 33, 400, 32, 20, 14, 55],⟨areaIndex (3,5,7),true,(432143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[368, 34, 401, 33, 32, 14, 24],⟨areaIndex (3,7,8),true,(216243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[369, 35, 402, 34, 21, 14, 53],⟨areaIndex (4,5,7),true,(51251/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[363, 47, 48, 71, 413, 368, 367],⟨areaIndex (0,2,8),false,(357131/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(357131/500000)⟩, ⟨areaIndex (4,5,7),true,(51251/125000)⟩, ⟨areaIndex (3,7,8),true,(216243/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(432143/1000000)⟩, ⟨areaIndex (4,7,8),true,(167547/1000000)⟩, ⟨areaIndex (2,3,4),false,(121661/500000)⟩,
   ⟨areaIndex (0,2,5),true,(98531/250000)⟩, ⟨areaIndex (4,8,9),true,(18859/100000)⟩, ⟨areaIndex (2,8,9),false,(105637/250000)⟩,
   ⟨areaIndex (4,5,9),false,(520571/1000000)⟩, ⟨areaIndex (2,5,9),false,(669687/1000000)⟩, ⟨areaIndex (2,4,5),false,(34033/40000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[364, 48, 49, 72, 22, 56, 83],⟨areaIndex (2,3,8),true,(101357/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,4, false⟩,[365, 49, 50, 73, 22, 83],⟨areaIndex (2,4,8),true,(324131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[366, 50, 51, 74, 22, 13],⟨areaIndex (2,5,8),false,(38209/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[367, 51, 52, 75, 403, 47, 16],⟨areaIndex (2,8,9),true,(263627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[368, 52, 53, 76, 64, 384, 63],⟨areaIndex (3,8,9),true,(37571/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[328, 8, 392, 35, 328],⟨areaIndex (2,3,7),false,(381857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[329, 9, 393, 36, 62, 17],⟨areaIndex (2,4,7),false,(342921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[330, 386, 21, 6, 13, 31],⟨areaIndex (0,5,8),true,(41261/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[331, 387, 22, 7, 30, 373],⟨areaIndex (1,3,8),false,(64559/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[332, 388, 23, 8, 332],⟨areaIndex (2,3,8),false,(97983/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[333, 389, 24, 9, 66, 21],⟨areaIndex (2,4,8),false,(203151/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[334, 390, 25, 10, 334],⟨areaIndex (3,5,8),false,(177487/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(177487/1000000)⟩, ⟨areaIndex (2,4,8),false,(203151/500000)⟩, ⟨areaIndex (2,3,8),false,(97983/200000)⟩,
   ⟨areaIndex (1,3,8),false,(64559/125000)⟩, ⟨areaIndex (0,5,8),true,(41261/200000)⟩, ⟨areaIndex (2,4,7),false,(342921/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(381857/1000000)⟩, ⟨areaIndex (3,8,9),true,(37571/200000)⟩, ⟨areaIndex (2,8,9),true,(263627/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(38209/100000)⟩, ⟨areaIndex (2,4,8),true,(324131/1000000)⟩, ⟨areaIndex (2,3,8),true,(101357/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[335, 391, 26, 11, 24, 392, 21],⟨areaIndex (4,8,9),false,(54581/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[24, 14, 400, 42, 23, 68],⟨areaIndex (5,7,9),false,(14191/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[25, 62, 28, 12, 34, 30],⟨areaIndex (1,5,8),true,(324411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[26, 63, 29, 13, 26],⟨areaIndex (4,5,8),false,(202609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[13, 63, 400, 403, 22, 41],⟨areaIndex (0,2,7),true,(25431/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,3, false⟩,[14, 64, 401, 404, 387, 41, 52],⟨areaIndex (0,3,7),false,(288327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[15, 65, 402, 405, 387, 41, 424],⟨areaIndex (0,4,7),false,(41733/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[16, 66, 403, 406, 102, 18],⟨areaIndex (2,3,7),true,(11719/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[17, 67, 404, 407, 102, 18],⟨areaIndex (2,4,7),true,(131533/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[18, 68, 405, 408, 34, 17],⟨areaIndex (2,7,9),true,(90429/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[19, 69, 406, 409, 345, 10],⟨areaIndex (3,5,7),false,(127169/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[20, 70, 407, 410, 13, 402],⟨areaIndex (3,7,8),false,(228791/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(228791/1000000)⟩, ⟨areaIndex (3,5,7),false,(127169/250000)⟩, ⟨areaIndex (2,7,9),true,(90429/500000)⟩,
   ⟨areaIndex (2,4,7),true,(131533/500000)⟩, ⟨areaIndex (2,3,7),true,(11719/40000)⟩, ⟨areaIndex (0,4,7),false,(41733/125000)⟩,
   ⟨areaIndex (0,3,7),false,(288327/1000000)⟩, ⟨areaIndex (0,2,7),true,(25431/125000)⟩, ⟨areaIndex (4,5,8),false,(202609/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(324411/1000000)⟩, ⟨areaIndex (5,7,9),false,(14191/40000)⟩, ⟨areaIndex (4,8,9),false,(54581/200000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[21, 71, 408, 411, 413, 83, 19],⟨areaIndex (3,7,9),true,(17273/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[22, 72, 409, 412, 36, 9],⟨areaIndex (4,5,7),false,(242981/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,8, true⟩,[23, 73, 410, 413, 15, 74],⟨areaIndex (4,7,8),false,(7229/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,5,8, false⟩,[24, 74, 411, 414, 24],⟨areaIndex (5,7,8),false,(19609/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[2, 75, 32, 76, 84, 111, 8],⟨areaIndex (2,3,8),true,(406711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[3, 76, 33, 77, 409, 88, 4],⟨areaIndex (3,8,9),true,(191967/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[414, 34],⟨areaIndex (2,4,5),true,(767397/1000000)⟩⟩, .regular ⟨.polynomial 39,[14, 63, 11],⟨areaIndex (0,2,3),true,(726181/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[15, 63, 11],⟨areaIndex (0,2,4),true,(22237/31250)⟩⟩, .regular ⟨.polynomial 77,[16, 66, 417],⟨areaIndex (0,2,8),true,(469187/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[69, 26, 413],⟨areaIndex (0,3,5),true,(241819/500000)⟩⟩, .regular ⟨.polynomial 78,[52, 20, 414],⟨areaIndex (1,3,5),true,(26697/31250)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(26697/31250)⟩, ⟨areaIndex (0,3,5),true,(241819/500000)⟩, ⟨areaIndex (0,2,8),true,(469187/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(22237/31250)⟩, ⟨areaIndex (0,2,3),true,(726181/1000000)⟩, ⟨areaIndex (2,4,5),true,(767397/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(191967/1000000)⟩, ⟨areaIndex (2,3,8),true,(406711/1000000)⟩, ⟨areaIndex (5,7,8),false,(19609/100000)⟩,
   ⟨areaIndex (4,7,8),false,(7229/40000)⟩, ⟨areaIndex (4,5,7),false,(242981/500000)⟩, ⟨areaIndex (3,7,9),true,(17273/100000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 61,[75, 429, 38],⟨areaIndex (1,3,8),true,(18189/40000)⟩⟩, .regular ⟨.polynomial 61,[28, 430, 39],⟨areaIndex (1,3,7),false,(207229/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[433, 431, 42],⟨areaIndex (1,4,8),true,(353547/1000000)⟩⟩, .regular ⟨.polynomial 106,[10, 53, 418],⟨areaIndex (2,3,5),true,(205949/250000)⟩⟩,
   .regular ⟨.polynomial 44,[427, 18, 66],⟨areaIndex (2,5,9),true,(504999/1000000)⟩⟩, .regular ⟨.polynomial 62,[420, 43, 88],⟨areaIndex (3,5,7),true,(13979/31250)⟩⟩,
   .regular ⟨.polynomial 46,[456, 56, 48, 61, 42],⟨areaIndex (1,2,5),true,(28097/125000)⟩⟩, .regular ⟨.polynomial 79,[49, 427, 9, 430, 40],⟨areaIndex (0,2,7),true,(13133/62500)⟩⟩,
   .regular ⟨.polynomial 3,[100, 3, 433, 13, 367],⟨areaIndex (2,4,9),true,(161693/1000000)⟩⟩, .regular ⟨.polynomial 80,[5, 429, 16, 432, 42],⟨areaIndex (2,3,7),true,(299503/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[15, 430, 44, 433, 43],⟨areaIndex (2,4,7),true,(10627/40000)⟩⟩, .regular ⟨.polynomial 82,[15, 428, 82, 103, 37],⟨areaIndex (0,3,4),true,(24243/125000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(24243/125000)⟩, ⟨areaIndex (2,4,7),true,(10627/40000)⟩, ⟨areaIndex (2,3,7),true,(299503/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(161693/1000000)⟩, ⟨areaIndex (0,2,7),true,(13133/62500)⟩, ⟨areaIndex (1,2,5),true,(28097/125000)⟩,
   ⟨areaIndex (3,5,7),true,(13979/31250)⟩, ⟨areaIndex (2,5,9),true,(504999/1000000)⟩, ⟨areaIndex (2,3,5),true,(205949/250000)⟩,
   ⟨areaIndex (1,4,8),true,(353547/1000000)⟩, ⟨areaIndex (1,3,7),false,(207229/1000000)⟩, ⟨areaIndex (1,3,8),true,(18189/40000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 47,[16, 428, 0, 437, 53],⟨areaIndex (0,3,9),true,(1099/3125)⟩⟩, .regular ⟨.polynomial 107,[71, 19, 12, 438, 39],⟨areaIndex (1,3,9),true,(156511/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 430, 439, 432, 55],⟨areaIndex (3,5,9),true,(43801/125000)⟩⟩, .regular ⟨.polynomial 91,[18, 432, 457, 107, 40],⟨areaIndex (0,3,4),true,(197001/1000000)⟩⟩,
   .regular ⟨.polynomial 108,[73, 100, 13, 21, 416],⟨areaIndex (2,4,8),true,(33763/100000)⟩⟩, .regular ⟨.polynomial 109,[74, 60, 14, 8, 42],⟨areaIndex (1,4,9),true,(247763/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[15, 434, 0, 435, 41],⟨areaIndex (1,3,4),true,(204913/1000000)⟩⟩, .regular ⟨.polynomial 48,[24, 435, 10, 437, 64],⟨areaIndex (2,3,4),true,(165981/1000000)⟩⟩,
   .regular ⟨.polynomial 110,[0, 60, 9, 437, 45],⟨areaIndex (3,4,7),true,(129257/1000000)⟩⟩, .regular ⟨.polynomial 111,[4, 437, 12, 438, 44],⟨areaIndex (2,3,4),true,(85079/500000)⟩⟩,
   .regular ⟨.polynomial 64,[64, 16, 23, 445, 381],⟨areaIndex (0,5,7),true,(24397/100000)⟩⟩, .regular ⟨.polynomial 112,[15, 61, 91, 443, 53],⟨areaIndex (0,7,8),true,(3499/20000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(3499/20000)⟩, ⟨areaIndex (0,5,7),true,(24397/100000)⟩, ⟨areaIndex (2,3,4),true,(85079/500000)⟩,
   ⟨areaIndex (3,4,7),true,(129257/1000000)⟩, ⟨areaIndex (2,3,4),true,(165981/1000000)⟩, ⟨areaIndex (1,3,4),true,(204913/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(247763/1000000)⟩, ⟨areaIndex (2,4,8),true,(33763/100000)⟩, ⟨areaIndex (0,3,4),true,(197001/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(43801/125000)⟩, ⟨areaIndex (1,3,9),true,(156511/1000000)⟩, ⟨areaIndex (0,3,9),true,(1099/3125)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 113,[16, 35, 464, 14, 42],⟨areaIndex (2,7,9),true,(222487/1000000)⟩⟩, .regular ⟨.polynomial 114,[2, 36, 465, 19, 47],⟨areaIndex (0,3,7),true,(236043/1000000)⟩⟩,
   .regular ⟨.polynomial 114,[3, 37, 466, 20, 44],⟨areaIndex (5,7,9),true,(145221/500000)⟩⟩, .regular ⟨.polynomial 51,[458, 447, 456, 16, 36],⟨areaIndex (1,2,7),true,(46143/250000)⟩⟩,
   .regular ⟨.polynomial 115,[459, 66, 457, 7, 37],⟨areaIndex (1,3,7),true,(2778/15625)⟩⟩, .regular ⟨.polynomial 116,[0, 112, 458, 23, 41],⟨areaIndex (1,5,7),true,(18071/62500)⟩⟩,
   .regular ⟨.polynomial 117,[453, 68, 450, 24, 38],⟨areaIndex (2,3,7),true,(314713/1000000)⟩⟩, .regular ⟨.polynomial 117,[454, 69, 451, 25, 61],⟨areaIndex (5,7,8),true,(16161/100000)⟩⟩,
   .regular ⟨.polynomial 118,[70, 5, 43, 0, 45],⟨areaIndex (7,8,9),true,(178347/1000000)⟩⟩, .regular ⟨.polynomial 93,[35, 450, 475, 40, 58],⟨areaIndex (0,3,8),true,(200487/1000000)⟩⟩,
   .regular ⟨.polynomial 119,[36, 449, 0, 84, 60],⟨areaIndex (0,5,8),true,(221689/1000000)⟩⟩, .regular ⟨.polynomial 120,[477, 73, 11, 452, 44],⟨areaIndex (0,3,8),true,(40261/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(40261/200000)⟩, ⟨areaIndex (0,5,8),true,(221689/1000000)⟩, ⟨areaIndex (0,3,8),true,(200487/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(178347/1000000)⟩, ⟨areaIndex (5,7,8),true,(16161/100000)⟩, ⟨areaIndex (2,3,7),true,(314713/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(18071/62500)⟩, ⟨areaIndex (1,3,7),true,(2778/15625)⟩, ⟨areaIndex (1,2,7),true,(46143/250000)⟩,
   ⟨areaIndex (5,7,9),true,(145221/500000)⟩, ⟨areaIndex (0,3,7),true,(236043/1000000)⟩, ⟨areaIndex (2,7,9),true,(222487/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 121,[91, 451, 35, 86, 87],⟨areaIndex (2,3,8),true,(20979/50000)⟩⟩, .regular ⟨.polynomial 122,[36, 457, 466, 0, 49],⟨areaIndex (1,2,8),true,(355391/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[0, 122, 35, 88, 63],⟨areaIndex (1,5,8),true,(95469/250000)⟩⟩, .regular ⟨.polynomial 94,[36, 454, 0, 456, 66],⟨areaIndex (4,5,8),true,(66213/500000)⟩⟩,
   .regular ⟨.polynomial 123,[37, 78, 469, 457, 49],⟨areaIndex (1,3,8),true,(470887/1000000)⟩⟩, .regular ⟨.polynomial 124,[38, 9, 470, 1, 50],⟨areaIndex (1,5,8),true,(192149/500000)⟩⟩,
   .regular ⟨.polynomial 124,[93, 51, 471, 2, 39],⟨areaIndex (5,7,8),false,(182197/1000000)⟩⟩, .regular ⟨.polynomial 125,[93, 83, 463, 3, 0],⟨areaIndex (2,4,8),true,(365621/1000000)⟩⟩,
   .regular ⟨.polynomial 125,[94, 84, 464, 4, 69],⟨areaIndex (5,7,8),true,(81977/500000)⟩⟩, .regular ⟨.polynomial 125,[70, 2, 465, 5, 85],⟨areaIndex (2,5,8),false,(368323/1000000)⟩⟩,
   .regular ⟨.polynomial 126,[463, 1, 461, 86, 58],⟨areaIndex (4,5,8),true,(539/4000)⟩⟩, .regular ⟨.polynomial 127,[464, 14, 53, 87, 59],⟨areaIndex (4,8,9),true,(8523/40000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(8523/40000)⟩, ⟨areaIndex (4,5,8),true,(539/4000)⟩, ⟨areaIndex (2,5,8),false,(368323/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(81977/500000)⟩, ⟨areaIndex (2,4,8),true,(365621/1000000)⟩, ⟨areaIndex (5,7,8),false,(182197/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(192149/500000)⟩, ⟨areaIndex (1,3,8),true,(470887/1000000)⟩, ⟨areaIndex (4,5,8),true,(66213/500000)⟩,
   ⟨areaIndex (1,5,8),true,(95469/250000)⟩, ⟨areaIndex (1,2,8),true,(355391/1000000)⟩, ⟨areaIndex (2,3,8),true,(20979/50000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 67,[471, 12, 468, 49, 98, 22, 5],⟨areaIndex (0,2,3),true,(192371/250000)⟩⟩, .regular ⟨.polynomial 128,[27, 25, 466, 41, 5, 23, 75],⟨areaIndex (0,4,7),true,(276809/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[28, 490, 466, 42, 475, 0, 68],⟨areaIndex (2,4,9),true,(105973/500000)⟩⟩, .regular ⟨.polynomial 9,[47, 491, 36, 43, 476, 28, 69],⟨areaIndex (2,5,9),true,(29989/50000)⟩⟩,
   .regular ⟨.polynomial 9,[48, 492, 37, 44, 477, 29, 98],⟨areaIndex (0,3,7),true,(258229/1000000)⟩⟩, .regular ⟨.polynomial 129,[9, 493, 5, 45, 2, 29, 70],⟨areaIndex (2,8,9),true,(173507/500000)⟩⟩,
   .regular ⟨.polynomial 98,[39, 56, 2, 18, 479, 19, 413],⟨areaIndex (0,8,9),true,(168557/500000)⟩⟩, .regular ⟨.polynomial 130,[26, 0, 484, 42, 14, 495, 67],⟨areaIndex (0,1,9),true,(596329/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[65, 463, 487, 1, 53, 496, 485],⟨areaIndex (0,4,9),false,(139117/250000)⟩⟩, .regular ⟨.polynomial 131,[480, 16, 477, 57, 11, 55, 14],⟨areaIndex (1,2,3),true,(257499/1000000)⟩⟩,
   .regular ⟨.polynomial 132,[5, 16, 96, 507, 22, 28, 459],⟨areaIndex (0,7,8),true,(89657/500000)⟩⟩, .regular ⟨.polynomial 133,[11, 31, 5, 490, 8, 488, 84],⟨areaIndex (1,7,9),true,(7023/31250)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(7023/31250)⟩, ⟨areaIndex (0,7,8),true,(89657/500000)⟩, ⟨areaIndex (1,2,3),true,(257499/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(139117/250000)⟩, ⟨areaIndex (0,1,9),true,(596329/1000000)⟩, ⟨areaIndex (0,8,9),true,(168557/500000)⟩,
   ⟨areaIndex (2,8,9),true,(173507/500000)⟩, ⟨areaIndex (0,3,7),true,(258229/1000000)⟩, ⟨areaIndex (2,5,9),true,(29989/50000)⟩,
   ⟨areaIndex (2,4,9),true,(105973/500000)⟩, ⟨areaIndex (0,4,7),true,(276809/1000000)⟩, ⟨areaIndex (0,2,3),true,(192371/250000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 134,[477, 0, 66, 491, 476, 489, 58],⟨areaIndex (4,8,9),true,(228743/1000000)⟩⟩, .regular ⟨.polynomial 135,[503, 486, 0, 12, 6, 39, 87],⟨areaIndex (0,4,9),true,(98803/200000)⟩⟩,
   .regular ⟨.polynomial 135,[504, 487, 1, 13, 7, 40, 5],⟨areaIndex (2,3,8),true,(434931/1000000)⟩⟩, .regular ⟨.polynomial 136,[4, 488, 8, 32, 503, 0, 469],⟨areaIndex (7,8,9),true,(187729/1000000)⟩⟩,
   .regular ⟨.polynomial 137,[17, 6, 22, 42, 61, 60, 90],⟨areaIndex (1,4,5),true,(798791/1000000)⟩⟩, .regular ⟨.polynomial 138,[105, 490, 1, 43, 4, 34, 91],⟨areaIndex (4,7,9),true,(60987/250000)⟩⟩,
   .regular ⟨.polynomial 102,[6, 108, 506, 59, 10, 489, 112],⟨areaIndex (0,1,7),true,(246289/1000000)⟩⟩, .regular ⟨.polynomial 54,[78, 109, 507, 63, 54, 490, 113],⟨areaIndex (0,3,7),true,(132447/500000)⟩⟩,
   .regular ⟨.polynomial 87,[2, 110, 508, 73, 6, 491, 85],⟨areaIndex (2,5,9),true,(639353/1000000)⟩⟩, .regular ⟨.polynomial 87,[86, 115, 509, 74, 7, 492, 111],⟨areaIndex (4,7,9),false,(67411/250000)⟩⟩,
   .regular ⟨.polynomial 139,[512, 1, 9, 112, 8, 120, 117],⟨areaIndex (0,8,9),true,(182009/500000)⟩⟩, .regular ⟨.polynomial 15,[6, 491, 24, 43, 68, 494, 100],⟨areaIndex (1,5,8),true,(4813/12500)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(4813/12500)⟩, ⟨areaIndex (0,8,9),true,(182009/500000)⟩, ⟨areaIndex (4,7,9),false,(67411/250000)⟩,
   ⟨areaIndex (2,5,9),true,(639353/1000000)⟩, ⟨areaIndex (0,3,7),true,(132447/500000)⟩, ⟨areaIndex (0,1,7),true,(246289/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(60987/250000)⟩, ⟨areaIndex (1,4,5),true,(798791/1000000)⟩, ⟨areaIndex (7,8,9),true,(187729/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(434931/1000000)⟩, ⟨areaIndex (0,4,9),true,(98803/200000)⟩, ⟨areaIndex (4,8,9),true,(228743/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 15,[7, 492, 25, 44, 69, 495, 123],⟨areaIndex (2,4,7),true,(19437/62500)⟩⟩, .regular ⟨.polynomial 140,[6, 489, 13, 57, 513, 54, 480],⟨areaIndex (3,4,7),true,(134371/1000000)⟩⟩,
   .regular ⟨.polynomial 141,[516, 85, 13, 6, 3, 0, 17],⟨areaIndex (3,7,8),true,(45131/200000)⟩⟩, .regular ⟨.polynomial 142,[5, 101, 50, 492, 24, 0, 2],⟨areaIndex (3,8,9),false,(102229/500000)⟩⟩,
   .regular ⟨.polynomial 55,[29, 62, 4, 492, 73, 61, 0],⟨areaIndex (1,4,5),true,(221053/250000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(221053/250000)⟩, ⟨areaIndex (3,8,9),false,(102229/500000)⟩, ⟨areaIndex (3,7,8),true,(45131/200000)⟩,
   ⟨areaIndex (3,4,7),true,(134371/1000000)⟩, ⟨areaIndex (2,4,7),true,(19437/62500)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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
  have hb27 := replay_sound hs hx hr hb26 steps26_checked
  have hb28 := replay_sound hs hx hr hb27 steps27_checked
  have hb29 := replay_sound hs hx hr hb28 steps28_checked
  have hb30 := replay_sound hs hx hr hb29 steps29_checked
  have hb31 := replay_sound hs hx hr hb30 steps30_checked
  have hb32 := replay_sound hs hx hr hb31 steps31_checked
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  exact false_of_endpoints (l := 0) (u := 477)
    (index := areaIndex (1,4,5)) (low := (221053/250000))
    (high := (881577/1000000)) hb40
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppppppStage0
