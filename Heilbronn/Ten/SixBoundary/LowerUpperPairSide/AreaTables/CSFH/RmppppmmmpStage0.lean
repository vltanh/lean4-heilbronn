module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppppmmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppppmmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(341761/500000)), ((21139/200000),(290301/500000)), ((471817/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((471817/1000000),(881577/1000000)), ((436341/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((16731/62500),(788577/1000000)), ((188467/1000000),(336001/500000)), ((21133/200000),(57221/100000)), ((517677/1000000),(907/1000)), ((71/100),(1)), ((119863/1000000),(121213/200000))]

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
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) false,
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(72702751619/125000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(956121019/1000000000)⟩,
   ⟨areaIndex (2,3,4),false,(528183/1000000)⟩, ⟨areaIndex (1,5,9),false,(38334521607/40000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(162232369/200000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(74201106227/100000000000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(440267532403/500000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(52297248381/125000000000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(26531915853/62500000000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(471817/1000000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (72702751619/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (956121019/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (528183/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (38334521607/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (162232369/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (74201106227/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (52297248381/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (26531915853/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (471817/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨8,2,4,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 7 2 3 4 5

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 7 0 2 4 5

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 7 3 4 5 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 3 8 0 2 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 7 9 2 3 4 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (1,4,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,4,5,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,4,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,5,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (3,4,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (4,5,8,9)

def clause19 : Clause := [(relation19.index facts false).getD []]

def terms20 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[(0,4,5),(4,5,7)]), ((-1023/1000),[(0,4,5)]), ((-1023/1000),[(0,5,7)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms23 : SignedPoly := [((1),[(4,5,7),(3,4,5)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(3,5,7)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms24 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .fan (0,1,3) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,3,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (0,5,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (1,2,4) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (1,3,4) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (1,4,5) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (2,3,8) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (2,4,8) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,5,9) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (2,8,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨2,0,1,4,8⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨4,2,3,5,8⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨9,2,3,4,8⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 1 7 2 3 4 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 2 5 0 3 4 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 2 7 3 4 5 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 2 8 0 1 3 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 4 8 2 3 5 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 5 7 2 3 4 9

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 5 8 2 3 4 9

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (0,1,3,7)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (0,2,3,7)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (0,4,7,9)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (1,3,5,7)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (1,4,7,9)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (2,3,5,7)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (2,3,7,8)

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .fan (0,4,5) 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (1,3,5) 7

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨4,0,3,5,9⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨5,0,4,8,9⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 3 5 1 2 7 8

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 3 5 2 4 7 8

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 7 8 2 3 4 9

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (0,4,5,8)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (2,4,7,8)

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .fan (2,3,5) 7

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨3,2,4,8,9⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .six 2 7 4 5 8 9

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 2 8 3 4 5 9

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .six 2 8 3 5 7 9

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .six 3 8 4 5 7 9

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .six 4 5 2 3 7 8

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .affine (2,3,5,8)

def clause86 : Clause := [(relation86.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   clause20_holds S hbox hs,
   clause21_holds S hbox hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 25, 16],⟨areaIndex (2,5,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 20, 17],⟨areaIndex (3,4,8),false,(395623/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[59, 29, 53, 44, 14],⟨areaIndex (1,2,5),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 3,[34, 23, 31, 24, 6],⟨areaIndex (3,5,9),true,(122791/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[59, 31, 51, 1, 9],⟨areaIndex (0,2,5),true,(3303/31250)⟩⟩, .regular ⟨.polynomial 5,[43, 21, 41, 24, 5],⟨areaIndex (1,5,8),true,(112489/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[37, 22, 33, 25, 6],⟨areaIndex (2,5,8),true,(88933/500000)⟩⟩, .regular ⟨.polynomial 7,[36, 23, 32, 26, 6],⟨areaIndex (3,4,8),true,(101837/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[33, 22, 30, 24, 7],⟨areaIndex (4,8,9),true,(101837/1000000)⟩⟩, .regular ⟨.polynomial 9,[41, 54, 30, 59, 36, 58, 11],⟨areaIndex (0,4,7),true,(1327/12500)⟩⟩,
   .regular ⟨.polynomial 10,[37, 64, 57, 51, 5, 45, 22],⟨areaIndex (1,5,7),true,(56897/500000)⟩⟩, .regular ⟨.polynomial 11,[32, 35, 27, 41, 30, 37, 9],⟨areaIndex (2,5,7),true,(27327/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(27327/250000)⟩, ⟨areaIndex (1,5,7),true,(56897/500000)⟩, ⟨areaIndex (0,4,7),true,(1327/12500)⟩,
   ⟨areaIndex (4,8,9),true,(101837/1000000)⟩, ⟨areaIndex (3,4,8),true,(101837/1000000)⟩, ⟨areaIndex (2,5,8),true,(88933/500000)⟩,
   ⟨areaIndex (1,5,8),true,(112489/1000000)⟩, ⟨areaIndex (0,2,5),true,(3303/31250)⟩, ⟨areaIndex (3,5,9),true,(122791/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(25661/250000)⟩, ⟨areaIndex (3,4,8),false,(395623/1000000)⟩, ⟨areaIndex (2,5,8),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[64, 31, 59, 41, 7, 4, 13],⟨areaIndex (0,3,8),true,(3757/25000)⟩⟩, .regular ⟨.polynomial 13,[45, 28, 34, 36, 40, 31, 15],⟨areaIndex (4,7,9),true,(1327/12500)⟩⟩,
   .regular ⟨.polynomial 14,[48, 8, 30],⟨areaIndex (1,4,5),true,(298489/1000000)⟩⟩, .regular ⟨.polynomial 15,[16, 41, 3],⟨areaIndex (4,5,7),false,(679269/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[17, 9, 32],⟨areaIndex (2,4,8),false,(610711/1000000)⟩⟩, .regular ⟨.polynomial 17,[5, 40, 32],⟨areaIndex (2,5,9),true,(73827/250000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 37, 34],⟨areaIndex (3,4,5),true,(287837/1000000)⟩⟩, .regular ⟨.polynomial 19,[35, 10, 33],⟨areaIndex (4,5,9),true,(287837/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[47],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 21,[1],⟨areaIndex (2,5,9),false,(712163/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (4,5,9),false,(176173/250000)⟩⟩, .support 22 ⟨areaIndex (0,4,5), areaIndex (4,5,7), areaIndex (0,5,7), (1023/1000)⟩ [70, 7] ⟨areaIndex (0,5,7),true,(5859/62500)⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(5859/62500)⟩, ⟨areaIndex (4,5,9),false,(176173/250000)⟩, ⟨areaIndex (2,5,9),false,(712163/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (4,5,9),true,(287837/1000000)⟩, ⟨areaIndex (3,4,5),true,(287837/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(73827/250000)⟩, ⟨areaIndex (2,4,8),false,(610711/1000000)⟩, ⟨areaIndex (4,5,7),false,(679269/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(298489/1000000)⟩, ⟨areaIndex (4,7,9),true,(1327/12500)⟩, ⟨areaIndex (0,3,8),true,(3757/25000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.support 23 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [41, 24] ⟨areaIndex (3,5,7),true,(963/8000)⟩, .regular ⟨.polynomial 24,[72],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 25,[7],⟨areaIndex (2,3,5),false,(712163/1000000)⟩⟩, .regular ⟨.polynomial 26,[54],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[41, 58, 77, 78, 75, 55, 9],⟨areaIndex (4,5,7),true,(80941/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[42, 59, 78, 79, 75, 54, 21],⟨areaIndex (4,7,8),true,(56789/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[43, 60, 79, 80, 74, 23, 49],⟨areaIndex (5,7,8),true,(101963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[43, 57, 21, 81, 79, 59, 51],⟨areaIndex (3,7,9),true,(112621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[43, 48, 76, 78, 86, 67, 21],⟨areaIndex (1,7,8),true,(23873/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[44, 49, 77, 79, 81, 53, 29],⟨areaIndex (3,8,9),true,(7429/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[44, 20, 77, 24, 91, 76, 74],⟨areaIndex (1,2,7),true,(112653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[44, 50, 78, 11, 22, 54, 1],⟨areaIndex (3,7,8),true,(101807/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(101807/1000000)⟩, ⟨areaIndex (1,2,7),true,(112653/1000000)⟩, ⟨areaIndex (3,8,9),true,(7429/62500)⟩,
   ⟨areaIndex (1,7,8),true,(23873/250000)⟩, ⟨areaIndex (3,7,9),true,(112621/1000000)⟩, ⟨areaIndex (5,7,8),true,(101963/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(56789/500000)⟩, ⟨areaIndex (4,5,7),true,(80941/250000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(712163/1000000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (3,5,7),true,(963/8000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[42, 0, 3, 73, 76, 64, 58],⟨areaIndex (2,7,9),true,(28581/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[41, 52, 70, 26, 76, 18, 57],⟨areaIndex (3,4,7),true,(32489/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 13, 26, 68, 95, 94, 93],⟨areaIndex (0,1,7),true,(30387/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[40, 55, 32, 64, 71, 20],⟨areaIndex (3,4,8),true,(51793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,5, true⟩,[23, 10, 64, 66, 14, 87, 84],⟨areaIndex (0,5,7),true,(38979/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[24, 11, 65, 67, 68, 34],⟨areaIndex (2,5,7),true,(132769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[20, 57, 5, 0, 71, 61, 8],⟨areaIndex (3,7,8),true,(122111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[43, 59, 62, 3, 96, 95, 17],⟨areaIndex (0,2,8),true,(30983/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, true⟩,[44, 60, 63, 4, 52, 51],⟨areaIndex (1,3,8),false,(158433/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[45, 61, 64, 5, 83, 30],⟨areaIndex (1,5,8),true,(23121/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[46, 62, 65, 6, 18, 19],⟨areaIndex (2,3,8),false,(266673/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[47, 63, 66, 7, 79, 48],⟨areaIndex (2,4,8),false,(290359/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(290359/500000)⟩, ⟨areaIndex (2,3,8),false,(266673/500000)⟩, ⟨areaIndex (1,5,8),true,(23121/200000)⟩,
   ⟨areaIndex (1,3,8),false,(158433/200000)⟩, ⟨areaIndex (0,2,8),true,(30983/100000)⟩, ⟨areaIndex (3,7,8),true,(122111/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(132769/1000000)⟩, ⟨areaIndex (0,5,7),true,(38979/250000)⟩, ⟨areaIndex (3,4,8),true,(51793/500000)⟩,
   ⟨areaIndex (0,1,7),true,(30387/250000)⟩, ⟨areaIndex (3,4,7),true,(32489/250000)⟩, ⟨areaIndex (2,7,9),true,(28581/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[48, 64, 67, 8, 16, 34, 63],⟨areaIndex (7,8,9),true,(98241/1000000)⟩⟩, .regular ⟨.polynomial 27,[73, 18],⟨areaIndex (2,4,5),true,(701813/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[11, 99, 87],⟨areaIndex (0,1,3),true,(76887/250000)⟩⟩, .regular ⟨.polynomial 29,[100, 94, 19],⟨areaIndex (0,3,9),true,(298621/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[11, 95, 67],⟨areaIndex (0,5,9),true,(85479/250000)⟩⟩, .regular ⟨.polynomial 31,[18, 88, 79],⟨areaIndex (1,2,4),true,(298653/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[91, 89, 16],⟨areaIndex (1,3,4),true,(78989/250000)⟩⟩, .regular ⟨.polynomial 33,[89, 9, 71],⟨areaIndex (1,4,5),true,(60321/200000)⟩⟩,
   .regular ⟨.polynomial 34,[86, 80, 13],⟨areaIndex (2,3,8),true,(308111/1000000)⟩⟩, .regular ⟨.polynomial 35,[83, 81, 27],⟨areaIndex (2,4,8),true,(149789/500000)⟩⟩,
   .regular ⟨.polynomial 36,[16, 21, 73],⟨areaIndex (2,5,9),true,(340093/1000000)⟩⟩, .regular ⟨.polynomial 37,[83, 22, 10],⟨areaIndex (2,8,9),true,(61113/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(61113/200000)⟩, ⟨areaIndex (2,5,9),true,(340093/1000000)⟩, ⟨areaIndex (2,4,8),true,(149789/500000)⟩,
   ⟨areaIndex (2,3,8),true,(308111/1000000)⟩, ⟨areaIndex (1,4,5),true,(60321/200000)⟩, ⟨areaIndex (1,3,4),true,(78989/250000)⟩,
   ⟨areaIndex (1,2,4),true,(298653/1000000)⟩, ⟨areaIndex (0,5,9),true,(85479/250000)⟩, ⟨areaIndex (0,3,9),true,(298621/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(76887/250000)⟩, ⟨areaIndex (2,4,5),true,(701813/1000000)⟩, ⟨areaIndex (7,8,9),true,(98241/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 1,[20, 79, 76],⟨areaIndex (3,4,5),true,(144793/500000)⟩⟩, .regular ⟨.polynomial 2,[118, 11, 35, 7, 73],⟨areaIndex (1,2,5),true,(168553/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[119, 4, 18, 8, 74],⟨areaIndex (1,2,8),true,(34141/250000)⟩⟩, .regular ⟨.polynomial 39,[75, 36, 37, 95, 13],⟨areaIndex (0,2,3),false,(339/400)⟩⟩,
   .regular ⟨.polynomial 40,[116, 88, 20, 90, 16],⟨areaIndex (0,2,7),true,(62589/500000)⟩⟩, .regular ⟨.polynomial 41,[11, 93, 105, 97, 44],⟨areaIndex (1,2,3),true,(63379/500000)⟩⟩,
   .regular ⟨.polynomial 42,[98, 7, 94, 16, 39],⟨areaIndex (2,4,9),true,(148201/1000000)⟩⟩, .regular ⟨.polynomial 43,[17, 91, 93, 60, 19],⟨areaIndex (2,5,7),true,(140877/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[2, 88, 13, 96, 40],⟨areaIndex (1,3,9),true,(2691/20000)⟩⟩, .regular ⟨.polynomial 3,[100, 89, 97, 8, 41],⟨areaIndex (3,5,9),true,(43033/200000)⟩⟩,
   .regular ⟨.polynomial 45,[122, 9, 117, 102, 71],⟨areaIndex (0,3,4),true,(192463/1000000)⟩⟩, .regular ⟨.polynomial 46,[103, 87, 13, 10, 72],⟨areaIndex (3,4,8),true,(1109/10000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(1109/10000)⟩, ⟨areaIndex (0,3,4),true,(192463/1000000)⟩, ⟨areaIndex (3,5,9),true,(43033/200000)⟩,
   ⟨areaIndex (1,3,9),true,(2691/20000)⟩, ⟨areaIndex (2,5,7),true,(140877/1000000)⟩, ⟨areaIndex (2,4,9),true,(148201/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(63379/500000)⟩, ⟨areaIndex (0,2,7),true,(62589/500000)⟩, ⟨areaIndex (0,2,3),false,(339/400)⟩,
   ⟨areaIndex (1,2,8),true,(34141/250000)⟩, ⟨areaIndex (1,2,5),true,(168553/1000000)⟩, ⟨areaIndex (3,4,5),true,(144793/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 47,[22, 92, 5, 11, 49],⟨areaIndex (2,3,4),true,(153521/1000000)⟩⟩, .regular ⟨.polynomial 48,[15, 93, 6, 1, 45],⟨areaIndex (4,8,9),true,(72379/500000)⟩⟩,
   .regular ⟨.polynomial 5,[112, 90, 18, 93, 74],⟨areaIndex (1,5,8),true,(14513/125000)⟩⟩, .regular ⟨.polynomial 6,[106, 91, 25, 94, 75],⟨areaIndex (2,5,8),true,(35823/200000)⟩⟩,
   .regular ⟨.polynomial 7,[19, 92, 18, 95, 75],⟨areaIndex (3,4,8),true,(22181/200000)⟩⟩, .regular ⟨.polynomial 49,[105, 3, 17, 97, 56],⟨areaIndex (3,8,9),true,(68431/500000)⟩⟩,
   .regular ⟨.polynomial 10,[28, 39, 125, 43, 52, 113, 90],⟨areaIndex (1,5,7),true,(161847/1000000)⟩⟩, .regular ⟨.polynomial 50,[99, 44, 12, 116, 107, 114, 51],⟨areaIndex (1,7,9),true,(107543/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[9, 12, 42, 54, 129, 30, 53],⟨areaIndex (0,4,7),true,(22579/125000)⟩⟩, .regular ⟨.polynomial 52,[20, 44, 11, 107, 101, 13, 58],⟨areaIndex (2,3,7),true,(5873/62500)⟩⟩,
   .regular ⟨.polynomial 53,[31, 106, 119, 38, 131, 19, 35],⟨areaIndex (0,1,7),true,(26293/200000)⟩⟩, .regular ⟨.polynomial 54,[13, 25, 24, 6, 111, 99, 56],⟨areaIndex (4,8,9),true,(77809/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(77809/500000)⟩, ⟨areaIndex (0,1,7),true,(26293/200000)⟩, ⟨areaIndex (2,3,7),true,(5873/62500)⟩,
   ⟨areaIndex (0,4,7),true,(22579/125000)⟩, ⟨areaIndex (1,7,9),true,(107543/1000000)⟩, ⟨areaIndex (1,5,7),true,(161847/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(68431/500000)⟩, ⟨areaIndex (3,4,8),true,(22181/200000)⟩, ⟨areaIndex (2,5,8),true,(35823/200000)⟩,
   ⟨areaIndex (1,5,8),true,(14513/125000)⟩, ⟨areaIndex (4,8,9),true,(72379/500000)⟩, ⟨areaIndex (2,3,4),true,(153521/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 55,[11, 99, 104, 16, 112, 55, 63],⟨areaIndex (3,5,7),true,(5871/31250)⟩⟩, .regular ⟨.polynomial 56,[105, 9, 18, 104, 113, 101, 57],⟨areaIndex (5,8,9),true,(127743/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[13, 101, 25, 49, 36, 54, 59],⟨areaIndex (4,7,9),true,(177519/1000000)⟩⟩, .regular ⟨.polynomial 57,[4, 136, 124],⟨areaIndex (0,1,3),true,(63493/200000)⟩⟩,
   .regular ⟨.polynomial 58,[23, 137, 6],⟨areaIndex (0,2,3),true,(156073/500000)⟩⟩, .regular ⟨.polynomial 59,[8, 132, 2],⟨areaIndex (0,4,9),true,(451151/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[127, 11, 5],⟨areaIndex (1,3,5),true,(442719/1000000)⟩⟩, .regular ⟨.polynomial 14,[125, 16, 107],⟨areaIndex (1,4,5),true,(37763/125000)⟩⟩,
   .regular ⟨.polynomial 61,[127, 12, 5],⟨areaIndex (1,4,9),true,(189031/500000)⟩⟩, .regular ⟨.polynomial 62,[11, 25, 8],⟨areaIndex (2,3,5),true,(422717/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[12, 118, 51],⟨areaIndex (2,3,8),true,(309079/1000000)⟩⟩, .regular ⟨.polynomial 17,[27, 58, 110],⟨areaIndex (2,5,9),true,(348201/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(348201/1000000)⟩, ⟨areaIndex (2,3,8),true,(309079/1000000)⟩, ⟨areaIndex (2,3,5),true,(422717/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(189031/500000)⟩, ⟨areaIndex (1,4,5),true,(37763/125000)⟩, ⟨areaIndex (1,3,5),true,(442719/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(451151/1000000)⟩, ⟨areaIndex (0,2,3),true,(156073/500000)⟩, ⟨areaIndex (0,1,3),true,(63493/200000)⟩,
   ⟨areaIndex (4,7,9),true,(177519/1000000)⟩, ⟨areaIndex (5,8,9),true,(127743/1000000)⟩, ⟨areaIndex (3,5,7),true,(5871/31250)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 18,[19, 115, 112],⟨areaIndex (3,4,5),true,(59381/200000)⟩⟩, .regular ⟨.polynomial 19,[113, 13, 11],⟨areaIndex (4,5,9),true,(376361/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[48],⟨areaIndex (2,4,9),false,(298187/1000000)⟩⟩, .regular ⟨.polynomial 21,[1],⟨areaIndex (2,5,9),false,(623639/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (4,5,9),false,(651799/1000000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,3,5),false,(140619/200000)⟩⟩,
   .regular ⟨.polynomial 25,[8],⟨areaIndex (3,4,5),false,(577283/1000000)⟩⟩, .regular ⟨.polynomial 26,[30],⟨areaIndex (2,4,5),false,(846479/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[54],⟨areaIndex (2,3,4),false,(298187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[41, 23, 154, 40, 152, 55, 8],⟨areaIndex (4,5,7),true,(328041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[42, 24, 155, 41, 152, 48, 29],⟨areaIndex (4,7,8),true,(118313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[43, 25, 156, 42, 151, 31, 126],⟨areaIndex (5,7,8),true,(102449/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(102449/1000000)⟩, ⟨areaIndex (4,7,8),true,(118313/1000000)⟩, ⟨areaIndex (4,5,7),true,(328041/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(298187/1000000)⟩, ⟨areaIndex (2,4,5),false,(846479/1000000)⟩, ⟨areaIndex (3,4,5),false,(577283/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(140619/200000)⟩, ⟨areaIndex (4,5,9),false,(651799/1000000)⟩, ⟨areaIndex (2,5,9),false,(623639/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(298187/1000000)⟩, ⟨areaIndex (4,5,9),true,(376361/1000000)⟩, ⟨areaIndex (3,4,5),true,(59381/200000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[120, 134, 27, 43, 56, 136, 128],⟨areaIndex (3,7,9),true,(114691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[120, 125, 153, 155, 21, 54, 18],⟨areaIndex (1,3,8),true,(33133/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[121, 126, 154, 156, 27, 145, 31],⟨areaIndex (1,7,8),true,(52931/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[121, 24, 154, 30, 168, 57, 151],⟨areaIndex (1,2,7),true,(11473/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[67, 69, 1, 149, 152, 140, 52],⟨areaIndex (2,7,9),true,(23591/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[117, 128, 33, 34, 3, 132, 35],⟨areaIndex (3,7,8),true,(24707/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[67, 0, 138, 32, 52, 23, 39],⟨areaIndex (1,5,7),true,(46301/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[11, 131, 39, 57, 11],⟨areaIndex (2,4,8),false,(143591/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[12, 132, 40, 58, 12],⟨areaIndex (2,5,8),false,(453901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[13, 133, 41, 59, 18, 17],⟨areaIndex (2,8,9),false,(486257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[14, 134, 42, 60, 45, 21],⟨areaIndex (3,4,8),true,(15243/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[3, 12, 143, 145, 69, 43],⟨areaIndex (2,5,7),true,(71319/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(71319/500000)⟩, ⟨areaIndex (3,4,8),true,(15243/125000)⟩, ⟨areaIndex (2,8,9),false,(486257/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(453901/1000000)⟩, ⟨areaIndex (2,4,8),false,(143591/250000)⟩, ⟨areaIndex (1,5,7),true,(46301/250000)⟩,
   ⟨areaIndex (3,7,8),true,(24707/200000)⟩, ⟨areaIndex (2,7,9),true,(23591/200000)⟩, ⟨areaIndex (1,2,7),true,(11473/100000)⟩,
   ⟨areaIndex (1,7,8),true,(52931/500000)⟩, ⟨areaIndex (1,3,8),true,(33133/100000)⟩, ⟨areaIndex (3,7,9),true,(114691/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[20, 135, 7, 0, 47, 23, 140],⟨areaIndex (3,4,7),true,(140591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[21, 136, 8, 1, 26, 140, 43],⟨areaIndex (3,7,8),true,(67627/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[4, 73, 9, 146, 96, 166, 69],⟨areaIndex (0,5,7),true,(35637/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[20, 139, 142, 4, 34, 175, 97],⟨areaIndex (0,2,8),true,(157701/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[21, 140, 143, 5, 58, 70, 62],⟨areaIndex (1,2,8),true,(81639/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[22, 141, 144, 6, 34, 33],⟨areaIndex (1,5,8),true,(11999/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[23, 142, 145, 7, 17, 39, 141],⟨areaIndex (7,8,9),true,(11011/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[26, 41, 43, 143, 174, 74],⟨areaIndex (0,5,8),true,(20693/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,3, true⟩,[27, 42, 44, 144, 136, 135, 59],⟨areaIndex (1,3,8),false,(390529/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,3, true⟩,[28, 43, 45, 145, 24, 27, 157],⟨areaIndex (2,3,8),false,(510151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[29, 44, 46, 146, 26, 63],⟨areaIndex (2,4,8),false,(538659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[30, 45, 47, 147, 81, 35],⟨areaIndex (2,5,8),true,(187227/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(187227/1000000)⟩, ⟨areaIndex (2,4,8),false,(538659/1000000)⟩, ⟨areaIndex (2,3,8),false,(510151/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(390529/500000)⟩, ⟨areaIndex (0,5,8),true,(20693/200000)⟩, ⟨areaIndex (7,8,9),true,(11011/100000)⟩,
   ⟨areaIndex (1,5,8),true,(11999/100000)⟩, ⟨areaIndex (1,2,8),true,(81639/500000)⟩, ⟨areaIndex (0,2,8),true,(157701/500000)⟩,
   ⟨areaIndex (0,5,7),true,(35637/200000)⟩, ⟨areaIndex (3,7,8),true,(67627/500000)⟩, ⟨areaIndex (3,4,7),true,(140591/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 27,[156, 24],⟨areaIndex (2,4,5),true,(702299/1000000)⟩⟩, .regular ⟨.polynomial 29,[182, 176, 24],⟨areaIndex (0,3,9),true,(300691/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[180, 6, 150],⟨areaIndex (0,4,5),true,(57893/200000)⟩⟩, .regular ⟨.polynomial 30,[12, 178, 150],⟨areaIndex (0,5,9),true,(72837/200000)⟩⟩,
   .regular ⟨.polynomial 31,[24, 171, 162],⟨areaIndex (1,2,4),true,(30073/100000)⟩⟩, .regular ⟨.polynomial 65,[174, 22, 52],⟨areaIndex (1,3,5),true,(116519/250000)⟩⟩,
   .regular ⟨.polynomial 33,[172, 12, 154],⟨areaIndex (1,4,5),true,(30599/100000)⟩⟩, .regular ⟨.polynomial 34,[57, 163, 17],⟨areaIndex (2,3,8),true,(161111/500000)⟩⟩,
   .regular ⟨.polynomial 35,[166, 164, 33],⟨areaIndex (2,4,8),true,(304313/1000000)⟩⟩, .regular ⟨.polynomial 36,[21, 28, 156],⟨areaIndex (2,5,9),true,(353593/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[166, 29, 15],⟨areaIndex (2,8,9),true,(64213/200000)⟩⟩, .regular ⟨.polynomial 1,[24, 162, 159],⟨areaIndex (3,4,5),true,(38493/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(38493/125000)⟩, ⟨areaIndex (2,8,9),true,(64213/200000)⟩, ⟨areaIndex (2,5,9),true,(353593/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(304313/1000000)⟩, ⟨areaIndex (2,3,8),true,(161111/500000)⟩, ⟨areaIndex (1,4,5),true,(30599/100000)⟩,
   ⟨areaIndex (1,3,5),true,(116519/250000)⟩, ⟨areaIndex (1,2,4),true,(30073/100000)⟩, ⟨areaIndex (0,5,9),true,(72837/200000)⟩,
   ⟨areaIndex (0,4,5),true,(57893/200000)⟩, ⟨areaIndex (0,3,9),true,(300691/1000000)⟩, ⟨areaIndex (2,4,5),true,(702299/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 2,[201, 11, 118, 7, 156],⟨areaIndex (1,2,5),true,(169261/1000000)⟩⟩, .regular ⟨.polynomial 39,[157, 43, 119, 72, 12],⟨areaIndex (0,2,3),false,(205397/250000)⟩⟩,
   .regular ⟨.polynomial 40,[198, 170, 22, 172, 15],⟨areaIndex (0,2,7),true,(67957/500000)⟩⟩, .regular ⟨.polynomial 41,[10, 175, 187, 74, 48],⟨areaIndex (1,2,3),true,(141673/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[75, 6, 176, 15, 46],⟨areaIndex (2,4,9),true,(170101/1000000)⟩⟩, .regular ⟨.polynomial 43,[16, 173, 175, 17, 18],⟨areaIndex (2,5,7),true,(153577/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[15, 170, 60, 6, 49],⟨areaIndex (0,3,4),true,(15903/62500)⟩⟩, .regular ⟨.polynomial 46,[78, 167, 10, 7, 47],⟨areaIndex (3,4,8),true,(63787/500000)⟩⟩,
   .regular ⟨.polynomial 47,[19, 172, 3, 8, 51],⟨areaIndex (2,3,4),true,(18057/100000)⟩⟩, .regular ⟨.polynomial 47,[20, 173, 4, 9, 48],⟨areaIndex (4,5,9),true,(394703/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[13, 174, 5, 2, 49],⟨areaIndex (4,8,9),true,(33537/200000)⟩⟩, .regular ⟨.polynomial 67,[20, 69, 19, 171, 54],⟨areaIndex (0,5,8),true,(108693/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(108693/1000000)⟩, ⟨areaIndex (4,8,9),true,(33537/200000)⟩, ⟨areaIndex (4,5,9),true,(394703/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(18057/100000)⟩, ⟨areaIndex (3,4,8),true,(63787/500000)⟩, ⟨areaIndex (0,3,4),true,(15903/62500)⟩,
   ⟨areaIndex (2,5,7),true,(153577/1000000)⟩, ⟨areaIndex (2,4,9),true,(170101/1000000)⟩, ⟨areaIndex (1,2,3),true,(141673/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(67957/500000)⟩, ⟨areaIndex (0,2,3),false,(205397/250000)⟩, ⟨areaIndex (1,2,5),true,(169261/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 5,[18, 172, 17, 175, 53],⟨areaIndex (1,5,8),true,(124379/1000000)⟩⟩, .regular ⟨.polynomial 68,[24, 71, 15, 173, 56],⟨areaIndex (2,5,8),true,(188091/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[18, 174, 17, 177, 41],⟨areaIndex (3,4,8),true,(128371/1000000)⟩⟩, .regular ⟨.polynomial 69,[199, 179, 66, 187, 60],⟨areaIndex (1,3,9),true,(146917/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[188, 6, 18, 180, 61],⟨areaIndex (3,5,9),true,(116691/500000)⟩⟩, .regular ⟨.polynomial 49,[189, 6, 18, 181, 62],⟨areaIndex (3,8,9),true,(152433/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[11, 12, 41, 136, 211, 29, 60],⟨areaIndex (0,4,7),true,(102131/500000)⟩⟩, .regular ⟨.polynomial 52,[19, 50, 2, 189, 183, 13, 62],⟨areaIndex (2,3,7),true,(5547/50000)⟩⟩,
   .regular ⟨.polynomial 71,[52, 183, 188, 26, 39, 79, 62],⟨areaIndex (1,7,8),true,(120453/1000000)⟩⟩, .regular ⟨.polynomial 72,[191, 184, 189, 21, 24, 80, 63],⟨areaIndex (4,7,8),true,(33587/250000)⟩⟩,
   .regular ⟨.polynomial 54,[5, 25, 24, 7, 194, 182, 64],⟨areaIndex (4,8,9),true,(11117/62500)⟩⟩, .regular ⟨.polynomial 55,[14, 182, 187, 17, 195, 61, 68],⟨areaIndex (3,5,7),true,(103263/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(103263/500000)⟩, ⟨areaIndex (4,8,9),true,(11117/62500)⟩, ⟨areaIndex (4,7,8),true,(33587/250000)⟩,
   ⟨areaIndex (1,7,8),true,(120453/1000000)⟩, ⟨areaIndex (2,3,7),true,(5547/50000)⟩, ⟨areaIndex (0,4,7),true,(102131/500000)⟩,
   ⟨areaIndex (3,8,9),true,(152433/1000000)⟩, ⟨areaIndex (3,5,9),true,(116691/500000)⟩, ⟨areaIndex (1,3,9),true,(146917/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(128371/1000000)⟩, ⟨areaIndex (2,5,8),true,(188091/1000000)⟩, ⟨areaIndex (1,5,8),true,(124379/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 56,[188, 10, 19, 187, 196, 184, 63],⟨areaIndex (5,8,9),true,(140719/1000000)⟩⟩, .regular ⟨.polynomial 73,[16, 42, 189, 193, 197, 3, 70],⟨areaIndex (3,7,8),true,(8599/62500)⟩⟩,
   .regular ⟨.polynomial 13,[17, 185, 26, 57, 37, 61, 68],⟨areaIndex (4,7,9),true,(190107/1000000)⟩⟩, .regular ⟨.polynomial 58,[24, 220, 7],⟨areaIndex (0,2,3),true,(169927/500000)⟩⟩,
   .regular ⟨.polynomial 74,[218, 16, 188],⟨areaIndex (0,4,5),true,(294693/1000000)⟩⟩, .regular ⟨.polynomial 59,[10, 216, 2],⟨areaIndex (0,4,9),true,(487369/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[211, 59, 6],⟨areaIndex (1,3,5),true,(48473/100000)⟩⟩, .regular ⟨.polynomial 62,[11, 25, 7],⟨areaIndex (2,3,5),true,(471043/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[12, 200, 6],⟨areaIndex (2,3,8),true,(85381/250000)⟩⟩, .regular ⟨.polynomial 75,[203, 201, 11],⟨areaIndex (2,4,8),true,(80087/250000)⟩⟩,
   .regular ⟨.polynomial 17,[28, 65, 193],⟨areaIndex (2,5,9),true,(91133/250000)⟩⟩, .regular ⟨.polynomial 18,[20, 198, 195],⟨areaIndex (3,4,5),true,(314371/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(314371/1000000)⟩, ⟨areaIndex (2,5,9),true,(91133/250000)⟩, ⟨areaIndex (2,4,8),true,(80087/250000)⟩,
   ⟨areaIndex (2,3,8),true,(85381/250000)⟩, ⟨areaIndex (2,3,5),true,(471043/1000000)⟩, ⟨areaIndex (1,3,5),true,(48473/100000)⟩,
   ⟨areaIndex (0,4,9),true,(487369/1000000)⟩, ⟨areaIndex (0,4,5),true,(294693/1000000)⟩, ⟨areaIndex (0,2,3),true,(169927/500000)⟩,
   ⟨areaIndex (4,7,9),true,(190107/1000000)⟩, ⟨areaIndex (3,7,8),true,(8599/62500)⟩, ⟨areaIndex (5,8,9),true,(140719/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 19,[196, 13, 11],⟨areaIndex (4,5,9),true,(411591/1000000)⟩⟩, .regular ⟨.polynomial 20,[48],⟨areaIndex (2,4,9),false,(297701/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[1],⟨areaIndex (2,5,9),false,(588409/1000000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (4,5,9),false,(158867/250000)⟩⟩,
   .regular ⟨.polynomial 24,[11],⟨areaIndex (0,2,5),true,(294693/1000000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (2,3,5),false,(685629/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[10],⟨areaIndex (3,4,5),false,(528957/1000000)⟩⟩, .regular ⟨.polynomial 26,[34],⟨areaIndex (2,4,5),false,(81943/100000)⟩⟩,
   .regular ⟨.polynomial 26,[55],⟨areaIndex (2,3,4),false,(297701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[43, 25, 238, 42, 16, 56, 9],⟨areaIndex (4,5,7),true,(344087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[44, 26, 239, 43, 34, 32, 209],⟨areaIndex (5,7,8),true,(52941/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[203, 217, 28, 44, 57, 219, 211],⟨areaIndex (3,7,9),true,(114909/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(114909/1000000)⟩, ⟨areaIndex (5,7,8),true,(52941/500000)⟩, ⟨areaIndex (4,5,7),true,(344087/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(297701/1000000)⟩, ⟨areaIndex (2,4,5),false,(81943/100000)⟩, ⟨areaIndex (3,4,5),false,(528957/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(685629/1000000)⟩, ⟨areaIndex (0,2,5),true,(294693/1000000)⟩, ⟨areaIndex (4,5,9),false,(158867/250000)⟩,
   ⟨areaIndex (2,5,9),false,(588409/1000000)⟩, ⟨areaIndex (2,4,9),false,(297701/1000000)⟩, ⟨areaIndex (4,5,9),true,(411591/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[202, 21, 235, 29, 249, 55, 232],⟨areaIndex (1,2,7),true,(114949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[64, 23, 28, 230, 233, 221, 50],⟨areaIndex (2,7,9),true,(24031/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[64, 24, 218, 30, 49, 19, 37],⟨areaIndex (1,5,7),true,(101087/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[7, 211, 37, 17, 7],⟨areaIndex (2,4,8),false,(538339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[8, 212, 38, 18, 8],⟨areaIndex (2,5,8),false,(203041/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[9, 213, 39, 19, 15, 14],⟨areaIndex (2,8,9),false,(4549/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[10, 214, 40, 20, 45, 18],⟨areaIndex (3,4,8),true,(143393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[11, 215, 41, 21, 50, 18],⟨areaIndex (4,8,9),true,(45053/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[4, 34, 224, 226, 67, 42],⟨areaIndex (2,5,7),true,(76909/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[18, 216, 7, 0, 48, 21, 221],⟨areaIndex (3,4,7),true,(30409/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[19, 217, 8, 1, 25, 221, 40],⟨areaIndex (3,7,8),true,(18477/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[5, 76, 9, 227, 18, 47, 67],⟨areaIndex (0,5,7),true,(205947/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(205947/1000000)⟩, ⟨areaIndex (3,7,8),true,(18477/125000)⟩, ⟨areaIndex (3,4,7),true,(30409/200000)⟩,
   ⟨areaIndex (2,5,7),true,(76909/500000)⟩, ⟨areaIndex (4,8,9),true,(45053/250000)⟩, ⟨areaIndex (3,4,8),true,(143393/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(4549/10000)⟩, ⟨areaIndex (2,5,8),false,(203041/500000)⟩, ⟨areaIndex (2,4,8),false,(538339/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(101087/500000)⟩, ⟨areaIndex (2,7,9),true,(24031/200000)⟩, ⟨areaIndex (1,2,7),true,(114949/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[17, 220, 223, 5, 32, 256, 19],⟨areaIndex (0,2,8),true,(166887/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[18, 221, 224, 6, 57, 68, 60],⟨areaIndex (1,2,8),true,(44279/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[19, 222, 225, 7, 14, 35, 221],⟨areaIndex (7,8,9),true,(4557/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[23, 38, 7, 223, 34, 71],⟨areaIndex (0,5,8),true,(23711/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,3, true⟩,[24, 39, 8, 224, 216, 215, 48],⟨areaIndex (1,3,8),false,(768807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,3, true⟩,[25, 40, 9, 225, 20, 23, 237],⟨areaIndex (2,3,8),false,(19431/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[26, 41, 10, 226, 22, 61],⟨areaIndex (2,4,8),false,(246579/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[27, 42, 11, 227, 78, 32],⟨areaIndex (2,5,8),true,(104433/500000)⟩⟩,
   .regular ⟨.polynomial 27,[236, 21],⟨areaIndex (2,4,5),true,(176433/250000)⟩⟩, .regular ⟨.polynomial 29,[262, 256, 21],⟨areaIndex (0,3,9),true,(300909/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[260, 6, 230],⟨areaIndex (0,4,5),true,(60911/200000)⟩⟩, .regular ⟨.polynomial 30,[11, 258, 230],⟨areaIndex (0,5,9),true,(391947/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(391947/1000000)⟩, ⟨areaIndex (0,4,5),true,(60911/200000)⟩, ⟨areaIndex (0,3,9),true,(300909/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(176433/250000)⟩, ⟨areaIndex (2,5,8),true,(104433/500000)⟩, ⟨areaIndex (2,4,8),false,(246579/500000)⟩,
   ⟨areaIndex (2,3,8),false,(19431/40000)⟩, ⟨areaIndex (1,3,8),false,(768807/1000000)⟩, ⟨areaIndex (0,5,8),true,(23711/200000)⟩,
   ⟨areaIndex (7,8,9),true,(4557/40000)⟩, ⟨areaIndex (1,2,8),true,(44279/250000)⟩, ⟨areaIndex (0,2,8),true,(166887/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 65,[253, 21, 48],⟨areaIndex (1,3,5),true,(5017/10000)⟩⟩, .regular ⟨.polynomial 76,[53, 16, 49],⟨areaIndex (2,3,5),true,(117821/250000)⟩⟩,
   .regular ⟨.polynomial 34,[54, 242, 15],⟨areaIndex (2,3,8),true,(87939/250000)⟩⟩, .regular ⟨.polynomial 36,[18, 25, 234],⟨areaIndex (2,5,9),true,(366973/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[244, 26, 13],⟨areaIndex (2,8,9),true,(8177/25000)⟩⟩, .regular ⟨.polynomial 1,[22, 240, 237],⟨areaIndex (3,4,5),true,(329393/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[234, 36, 37, 69, 9],⟨areaIndex (0,2,3),false,(156213/200000)⟩⟩, .regular ⟨.polynomial 40,[275, 247, 18, 249, 12],⟨areaIndex (0,2,7),true,(75959/500000)⟩⟩,
   .regular ⟨.polynomial 42,[71, 4, 252, 11, 38],⟨areaIndex (2,4,9),true,(96187/500000)⟩⟩, .regular ⟨.polynomial 43,[12, 249, 251, 13, 14],⟨areaIndex (2,5,7),true,(6899/40000)⟩⟩,
   .regular ⟨.polynomial 3,[8, 246, 254, 4, 37],⟨areaIndex (3,5,9),true,(125063/500000)⟩⟩, .regular ⟨.polynomial 77,[8, 247, 255, 28, 38],⟨areaIndex (3,8,9),true,(154681/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(154681/1000000)⟩, ⟨areaIndex (3,5,9),true,(125063/500000)⟩, ⟨areaIndex (2,5,7),true,(6899/40000)⟩,
   ⟨areaIndex (2,4,9),true,(96187/500000)⟩, ⟨areaIndex (0,2,7),true,(75959/500000)⟩, ⟨areaIndex (0,2,3),false,(156213/200000)⟩,
   ⟨areaIndex (3,4,5),true,(329393/1000000)⟩, ⟨areaIndex (2,8,9),true,(8177/25000)⟩, ⟨areaIndex (2,5,9),true,(366973/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(87939/250000)⟩, ⟨areaIndex (2,3,5),true,(117821/250000)⟩, ⟨areaIndex (1,3,5),true,(5017/10000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 66,[13, 248, 54, 6, 44],⟨areaIndex (0,3,4),true,(297197/1000000)⟩⟩, .regular ⟨.polynomial 47,[16, 249, 4, 7, 45],⟨areaIndex (2,3,4),true,(202999/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[15, 61, 14, 246, 46],⟨areaIndex (0,5,8),true,(62401/500000)⟩⟩, .regular ⟨.polynomial 78,[18, 4, 11, 9, 45],⟨areaIndex (4,5,9),true,(216881/500000)⟩⟩,
   .regular ⟨.polynomial 68,[19, 63, 12, 248, 48],⟨areaIndex (2,5,8),true,(3281/15625)⟩⟩, .regular ⟨.polynomial 7,[14, 249, 55, 252, 36],⟨areaIndex (3,4,8),true,(153923/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[56, 6, 13, 0, 24],⟨areaIndex (4,8,9),true,(51411/250000)⟩⟩, .regular ⟨.polynomial 70,[263, 3, 15, 255, 53],⟨areaIndex (3,5,9),true,(7817/31250)⟩⟩,
   .regular ⟨.polynomial 49,[264, 1, 15, 256, 54],⟨areaIndex (3,8,9),true,(166419/1000000)⟩⟩, .regular ⟨.polynomial 51,[8, 11, 35, 52, 286, 24, 51],⟨areaIndex (0,4,7),true,(235839/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[16, 44, 2, 264, 258, 12, 54],⟨areaIndex (2,3,7),true,(124131/1000000)⟩⟩, .regular ⟨.polynomial 71,[46, 258, 263, 22, 33, 71, 53],⟨areaIndex (1,7,8),true,(68497/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(68497/500000)⟩, ⟨areaIndex (2,3,7),true,(124131/1000000)⟩, ⟨areaIndex (0,4,7),true,(235839/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(166419/1000000)⟩, ⟨areaIndex (3,5,9),true,(7817/31250)⟩, ⟨areaIndex (4,8,9),true,(51411/250000)⟩,
   ⟨areaIndex (3,4,8),true,(153923/1000000)⟩, ⟨areaIndex (2,5,8),true,(3281/15625)⟩, ⟨areaIndex (4,5,9),true,(216881/500000)⟩,
   ⟨areaIndex (0,5,8),true,(62401/500000)⟩, ⟨areaIndex (2,3,4),true,(202999/1000000)⟩, ⟨areaIndex (0,3,4),true,(297197/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 72,[266, 259, 264, 18, 62, 72, 54],⟨areaIndex (4,7,8),true,(153789/1000000)⟩⟩, .regular ⟨.polynomial 54,[5, 63, 21, 7, 269, 257, 55],⟨areaIndex (4,8,9),true,(339/1600)⟩⟩,
   .regular ⟨.polynomial 55,[12, 257, 262, 16, 270, 52, 60],⟨areaIndex (3,5,7),true,(112393/500000)⟩⟩, .regular ⟨.polynomial 56,[263, 10, 18, 262, 271, 259, 54],⟨areaIndex (5,8,9),true,(77373/500000)⟩⟩,
   .regular ⟨.polynomial 73,[14, 37, 264, 268, 272, 3, 62],⟨areaIndex (3,7,8),true,(154779/1000000)⟩⟩, .regular ⟨.polynomial 13,[15, 260, 23, 51, 32, 53, 59],⟨areaIndex (4,7,9),true,(101769/500000)⟩⟩,
   .regular ⟨.polynomial 74,[292, 15, 262],⟨areaIndex (0,4,5),true,(155401/500000)⟩⟩, .regular ⟨.polynomial 62,[8, 21, 4],⟨areaIndex (2,3,5),true,(32587/62500)⟩⟩,
   .regular ⟨.polynomial 63,[9, 272, 3],⟨areaIndex (2,3,8),true,(37191/100000)⟩⟩, .regular ⟨.polynomial 75,[275, 273, 8],⟨areaIndex (2,4,8),true,(339789/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[24, 56, 265],⟨areaIndex (2,5,9),true,(38563/100000)⟩⟩, .regular ⟨.polynomial 18,[17, 270, 267],⟨areaIndex (3,4,5),true,(339923/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(339923/1000000)⟩, ⟨areaIndex (2,5,9),true,(38563/100000)⟩, ⟨areaIndex (2,4,8),true,(339789/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(37191/100000)⟩, ⟨areaIndex (2,3,5),true,(32587/62500)⟩, ⟨areaIndex (0,4,5),true,(155401/500000)⟩,
   ⟨areaIndex (4,7,9),true,(101769/500000)⟩, ⟨areaIndex (3,7,8),true,(154779/1000000)⟩, ⟨areaIndex (5,8,9),true,(77373/500000)⟩,
   ⟨areaIndex (3,5,7),true,(112393/500000)⟩, ⟨areaIndex (4,8,9),true,(339/1600)⟩, ⟨areaIndex (4,7,8),true,(153789/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 19,[268, 10, 8],⟨areaIndex (4,5,9),true,(459621/1000000)⟩⟩, .regular ⟨.polynomial 20,[40],⟨areaIndex (2,4,9),false,(73567/250000)⟩⟩,
   .regular ⟨.polynomial 21,[1],⟨areaIndex (2,5,9),false,(540379/1000000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (4,5,9),false,(61437/100000)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (2,3,5),false,(660077/1000000)⟩⟩, .regular ⟨.polynomial 25,[9],⟨areaIndex (3,4,5),false,(29913/62500)⟩⟩,
   .regular ⟨.polynomial 26,[28],⟨areaIndex (2,4,5),false,(797001/1000000)⟩⟩, .regular ⟨.polynomial 26,[46],⟨areaIndex (2,3,4),false,(73567/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[37, 21, 309, 36, 13, 47, 8],⟨areaIndex (4,5,7),true,(363489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[273, 287, 23, 37, 47, 289, 281],⟨areaIndex (3,7,9),true,(28733/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[53, 17, 22, 299, 302, 290, 41],⟨areaIndex (2,7,9),true,(24263/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[4, 279, 30, 13, 4],⟨areaIndex (2,5,8),false,(91053/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(91053/250000)⟩, ⟨areaIndex (2,7,9),true,(24263/200000)⟩, ⟨areaIndex (3,7,9),true,(28733/250000)⟩,
   ⟨areaIndex (4,5,7),true,(363489/1000000)⟩, ⟨areaIndex (2,3,4),false,(73567/250000)⟩, ⟨areaIndex (2,4,5),false,(797001/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(29913/62500)⟩, ⟨areaIndex (2,3,5),false,(660077/1000000)⟩, ⟨areaIndex (4,5,9),false,(61437/100000)⟩,
   ⟨areaIndex (2,5,9),false,(540379/1000000)⟩, ⟨areaIndex (2,4,9),false,(73567/250000)⟩, ⟨areaIndex (4,5,9),true,(459621/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[5, 280, 31, 14, 34, 12],⟨areaIndex (3,4,8),true,(5269/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[6, 281, 32, 15, 40, 12],⟨areaIndex (4,8,9),true,(218399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[55, 25, 290, 292, 53, 33],⟨areaIndex (2,5,7),true,(86343/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[12, 282, 4, 0, 18, 286, 30],⟨areaIndex (3,7,8),true,(82231/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[10, 284, 287, 3, 20, 55],⟨areaIndex (2,5,8),true,(119223/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[11, 285, 288, 4, 289, 13],⟨areaIndex (4,8,9),false,(357539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,5,7, false⟩,[12, 286, 289, 5, 27, 9],⟨areaIndex (5,7,8),true,(114309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[13, 287, 290, 6, 9, 25, 286],⟨areaIndex (7,8,9),true,(5937/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,3, true⟩,[16, 28, 6, 288, 12, 15, 300],⟨areaIndex (2,3,8),false,(226971/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[17, 29, 7, 289, 14, 48],⟨areaIndex (2,4,8),false,(446489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[18, 30, 8, 290, 20, 19],⟨areaIndex (2,8,9),false,(39659/100000)⟩⟩, .regular ⟨.polynomial 27,[299, 4],⟨areaIndex (2,4,5),true,(714159/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(714159/1000000)⟩, ⟨areaIndex (2,8,9),false,(39659/100000)⟩, ⟨areaIndex (2,4,8),false,(446489/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(226971/500000)⟩, ⟨areaIndex (7,8,9),true,(5937/50000)⟩, ⟨areaIndex (5,7,8),true,(114309/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(357539/1000000)⟩, ⟨areaIndex (2,5,8),true,(119223/500000)⟩, ⟨areaIndex (3,7,8),true,(82231/500000)⟩,
   ⟨areaIndex (2,5,7),true,(86343/500000)⟩, ⟨areaIndex (4,8,9),true,(218399/1000000)⟩, ⟨areaIndex (3,4,8),true,(5269/31250)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 76,[37, 9, 33],⟨areaIndex (2,3,5),true,(521603/1000000)⟩⟩, .regular ⟨.polynomial 34,[38, 301, 9],⟨areaIndex (2,3,8),true,(381593/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[11, 15, 293],⟨areaIndex (2,5,9),true,(387001/1000000)⟩⟩, .regular ⟨.polynomial 37,[303, 16, 7],⟨areaIndex (2,8,9),true,(66611/200000)⟩⟩,
   .regular ⟨.polynomial 1,[15, 299, 296],⟨areaIndex (3,4,5),true,(22163/62500)⟩⟩, .regular ⟨.polynomial 42,[51, 2, 309, 5, 24],⟨areaIndex (2,4,9),true,(219637/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[6, 306, 308, 13, 8],⟨areaIndex (2,5,7),true,(198419/1000000)⟩⟩, .regular ⟨.polynomial 3,[6, 303, 311, 2, 23],⟨areaIndex (3,5,9),true,(69229/250000)⟩⟩,
   .regular ⟨.polynomial 77,[6, 304, 312, 19, 24],⟨areaIndex (3,8,9),true,(43471/250000)⟩⟩, .regular ⟨.polynomial 47,[9, 305, 3, 4, 29],⟨areaIndex (2,3,4),true,(234877/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[9, 302, 10, 305, 28],⟨areaIndex (2,5,8),true,(1921/8000)⟩⟩, .regular ⟨.polynomial 78,[11, 3, 8, 6, 30],⟨areaIndex (4,5,9),true,(50751/100000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(50751/100000)⟩, ⟨areaIndex (2,5,8),true,(1921/8000)⟩, ⟨areaIndex (2,3,4),true,(234877/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(43471/250000)⟩, ⟨areaIndex (3,5,9),true,(69229/250000)⟩, ⟨areaIndex (2,5,7),true,(198419/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(219637/1000000)⟩, ⟨areaIndex (3,4,5),true,(22163/62500)⟩, ⟨areaIndex (2,8,9),true,(66611/200000)⟩,
   ⟨areaIndex (2,5,9),true,(387001/1000000)⟩, ⟨areaIndex (2,3,8),true,(381593/1000000)⟩, ⟨areaIndex (2,3,5),true,(521603/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 7,[10, 304, 38, 307, 24],⟨areaIndex (3,4,8),true,(184201/1000000)⟩⟩, .regular ⟨.polynomial 79,[39, 4, 9, 0, 16],⟨areaIndex (4,8,9),true,(33163/125000)⟩⟩,
   .regular ⟨.polynomial 80,[3, 5, 10, 309, 17],⟨areaIndex (5,8,9),true,(80107/500000)⟩⟩, .regular ⟨.polynomial 70,[319, 3, 12, 311, 37],⟨areaIndex (3,5,9),true,(282699/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[320, 2, 12, 312, 38],⟨areaIndex (3,8,9),true,(11819/62500)⟩⟩, .regular ⟨.polynomial 52,[12, 30, 1, 319, 313, 10, 37],⟨areaIndex (2,3,7),true,(2857/20000)⟩⟩,
   .regular ⟨.polynomial 81,[310, 31, 3, 320, 6, 318, 24],⟨areaIndex (2,5,7),true,(102619/500000)⟩⟩, .regular ⟨.polynomial 82,[14, 15, 3, 45, 315, 8, 39],⟨areaIndex (2,3,8),true,(48117/125000)⟩⟩,
   .regular ⟨.polynomial 83,[311, 0, 34, 9, 4, 320, 21],⟨areaIndex (3,5,7),true,(56537/250000)⟩⟩, .regular ⟨.polynomial 72,[323, 316, 321, 16, 47, 0, 40],⟨areaIndex (4,7,8),true,(179479/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[37, 5, 313, 9, 52, 317, 42],⟨areaIndex (3,7,8),true,(10661/62500)⟩⟩, .regular ⟨.polynomial 85,[5, 315, 0, 23, 323, 18, 26],⟨areaIndex (4,5,7),true,(370271/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(370271/1000000)⟩, ⟨areaIndex (3,7,8),true,(10661/62500)⟩, ⟨areaIndex (4,7,8),true,(179479/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(56537/250000)⟩, ⟨areaIndex (2,3,8),true,(48117/125000)⟩, ⟨areaIndex (2,5,7),true,(102619/500000)⟩,
   ⟨areaIndex (2,3,7),true,(2857/20000)⟩, ⟨areaIndex (3,8,9),true,(11819/62500)⟩, ⟨areaIndex (3,5,9),true,(282699/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(80107/500000)⟩, ⟨areaIndex (4,8,9),true,(33163/125000)⟩, ⟨areaIndex (3,4,8),true,(184201/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 55,[14, 315, 320, 5, 328, 0, 46],⟨areaIndex (3,5,7),true,(256113/1000000)⟩⟩, .regular ⟨.polynomial 62,[7, 6, 0],⟨areaIndex (2,3,5),true,(604201/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[0, 29, 321],⟨areaIndex (2,5,8),true,(243259/1000000)⟩⟩, .regular ⟨.polynomial 75,[329, 327, 5],⟨areaIndex (2,4,8),true,(365479/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[2],⟨areaIndex (3,4,5),false,(395799/1000000)⟩⟩, .regular ⟨.polynomial 26,[19],⟨areaIndex (2,4,5),false,(765123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,5, false⟩,[0, 322, 3, 2, 4, 1],⟨areaIndex (3,5,8),false,(21297/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(21297/250000)⟩, ⟨areaIndex (2,4,5),false,(765123/1000000)⟩, ⟨areaIndex (3,4,5),false,(395799/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(365479/1000000)⟩, ⟨areaIndex (2,5,8),true,(243259/1000000)⟩, ⟨areaIndex (2,3,5),true,(604201/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(256113/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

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
  exact false_of_endpoints (l := 326) (u := 0)
    (index := areaIndex (3,5,8)) (low := (93/1000))
    (high := (21297/250000)) hb26
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppppmmmpStage0
