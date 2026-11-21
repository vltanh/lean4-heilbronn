module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppppmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppppmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(341761/500000)), ((21139/200000),(589857/1000000)), ((471817/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((471817/1000000),(881577/1000000)), ((436341/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((3731/20000),(788577/1000000)), ((188467/1000000),(336219/500000)), ((21133/200000),(35777/62500)), ((517677/1000000),(907/1000)), ((71/100),(1)), ((119863/1000000),(121213/200000))]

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
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(72702751619/125000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(956121019/1000000000)⟩,
   ⟨areaIndex (1,8,9),false,(16223056339/20000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,8),false,(162232369/200000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(74201106227/100000000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(440267532403/500000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(52297248381/125000000000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(53040259221/125000000000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(471817/1000000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(74789740643/500000000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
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
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (16223056339/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (53040259221/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (74789740643/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 0 7 2 3 4 5

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 7 0 2 4 5

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 7 3 4 5 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 3 7 0 2 4 5

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .affine (1,4,5,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (3,4,5,8)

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

def terms14 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[(0,1,3),(1,3,4)]), ((-1156/625),[(0,1,3)]), ((1156/625),[(0,1,4)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 3) (b := 4)
        (c := 5) (d := 0) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms19 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation20 : Relation := .fan (0,1,3) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (0,3,9) 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .fan (1,2,4) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (1,3,4) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (1,4,5) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,4,8) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,8,9) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨2,0,1,4,8⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨2,3,4,8,9⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨4,2,3,5,8⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 2 5 0 3 4 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 2 8 0 1 3 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 2 8 1 3 7 9

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 7 9 2 3 4 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (0,1,3,7)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,2,3,7)

def clause42 : Clause := [(relation42.index facts true).getD []]

def terms43 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation44 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 7 8 2 3 4 9

def clause45 : Clause := [(relation45.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   clause13_holds S hbox hs,
   clause14_holds S hbox hs,
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   clause43_holds S hs,
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 21, 14],⟨areaIndex (2,5,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 16, 15],⟨areaIndex (3,4,8),false,(395623/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[56, 25, 49, 40, 12],⟨areaIndex (1,2,5),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 3,[54, 26, 46, 0, 7],⟨areaIndex (0,2,5),true,(3303/31250)⟩⟩,
   .regular ⟨.polynomial 4,[38, 18, 36, 19, 4],⟨areaIndex (1,5,8),true,(112459/1000000)⟩⟩, .regular ⟨.polynomial 5,[32, 19, 28, 20, 5],⟨areaIndex (2,5,8),true,(88933/500000)⟩⟩,
   .regular ⟨.polynomial 6,[31, 20, 27, 21, 5],⟨areaIndex (3,4,8),true,(101837/1000000)⟩⟩, .regular ⟨.polynomial 7,[35, 48, 25, 53, 30, 52, 9],⟨areaIndex (0,4,7),true,(1327/12500)⟩⟩,
   .regular ⟨.polynomial 8,[31, 58, 51, 45, 4, 39, 18],⟨areaIndex (1,5,7),true,(56897/500000)⟩⟩, .regular ⟨.polynomial 9,[27, 29, 23, 35, 24, 31, 7],⟨areaIndex (2,5,7),true,(27327/250000)⟩⟩,
   .regular ⟨.polynomial 10,[33, 55, 53, 36, 6, 27, 20],⟨areaIndex (3,5,7),true,(56897/500000)⟩⟩, .regular ⟨.polynomial 11,[41, 6, 25],⟨areaIndex (1,4,5),true,(298459/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(298459/1000000)⟩, ⟨areaIndex (3,5,7),true,(56897/500000)⟩, ⟨areaIndex (2,5,7),true,(27327/250000)⟩,
   ⟨areaIndex (1,5,7),true,(56897/500000)⟩, ⟨areaIndex (0,4,7),true,(1327/12500)⟩, ⟨areaIndex (3,4,8),true,(101837/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(88933/500000)⟩, ⟨areaIndex (1,5,8),true,(112459/1000000)⟩, ⟨areaIndex (0,2,5),true,(3303/31250)⟩,
   ⟨areaIndex (1,2,5),true,(25661/250000)⟩, ⟨areaIndex (3,4,8),false,(395623/1000000)⟩, ⟨areaIndex (2,5,8),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[5, 27, 26],⟨areaIndex (3,4,5),true,(287837/1000000)⟩⟩, .regular ⟨.polynomial 13,[36],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 14,[30],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 15,[58],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 16,[3],⟨areaIndex (2,3,5),false,(712163/1000000)⟩⟩, .regular ⟨.polynomial 17,[40],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[29, 44, 63, 64, 60, 39, 11],⟨areaIndex (4,7,8),true,(56789/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[30, 45, 64, 65, 59, 13, 34],⟨areaIndex (5,7,8),true,(101963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[30, 42, 12, 66, 64, 44, 36],⟨areaIndex (3,7,9),true,(112621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[30, 35, 61, 63, 71, 52, 12],⟨areaIndex (1,7,8),true,(23873/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[31, 36, 62, 64, 67, 39, 11],⟨areaIndex (3,7,8),true,(23873/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[31, 36, 62, 15, 77, 61, 59],⟨areaIndex (1,2,7),true,(112653/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(112653/1000000)⟩, ⟨areaIndex (3,7,8),true,(23873/250000)⟩, ⟨areaIndex (1,7,8),true,(23873/250000)⟩,
   ⟨areaIndex (3,7,9),true,(112621/1000000)⟩, ⟨areaIndex (5,7,8),true,(101963/1000000)⟩, ⟨areaIndex (4,7,8),true,(56789/500000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(712163/1000000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (4,5,9),false,(787137/1000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (3,4,5),true,(287837/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[29, 1, 2, 57, 60, 48, 43],⟨areaIndex (2,7,9),true,(28581/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[28, 37, 54, 3, 60, 18, 41],⟨areaIndex (3,4,7),true,(57669/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[9, 15, 16, 52, 80, 79, 77],⟨areaIndex (0,1,7),true,(30387/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[28, 41, 21, 48, 55, 14],⟨areaIndex (3,4,8),true,(51793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[28, 42, 43, 0, 81, 80, 79],⟨areaIndex (0,1,8),true,(131787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[29, 43, 44, 1, 78, 77, 13],⟨areaIndex (0,2,8),true,(30983/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, true⟩,[30, 44, 45, 2, 37, 36],⟨areaIndex (1,3,8),false,(158433/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[31, 45, 46, 3, 65, 19],⟨areaIndex (1,5,8),true,(115571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[32, 46, 47, 4, 14, 15],⟨areaIndex (2,3,8),false,(266673/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[33, 47, 48, 5, 61, 34],⟨areaIndex (2,4,8),false,(290359/500000)⟩⟩,
   .support 18 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [87, 41] ⟨areaIndex (0,1,4),true,(5221/31250)⟩, .regular ⟨.polynomial 19,[55, 15],⟨areaIndex (2,4,5),true,(701813/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(701813/1000000)⟩, ⟨areaIndex (0,1,4),true,(5221/31250)⟩, ⟨areaIndex (2,4,8),false,(290359/500000)⟩,
   ⟨areaIndex (2,3,8),false,(266673/500000)⟩, ⟨areaIndex (1,5,8),true,(115571/1000000)⟩, ⟨areaIndex (1,3,8),false,(158433/200000)⟩,
   ⟨areaIndex (0,2,8),true,(30983/100000)⟩, ⟨areaIndex (0,1,8),true,(131787/1000000)⟩, ⟨areaIndex (3,4,8),true,(51793/500000)⟩,
   ⟨areaIndex (0,1,7),true,(30387/250000)⟩, ⟨areaIndex (3,4,7),true,(57669/500000)⟩, ⟨areaIndex (2,7,9),true,(28581/250000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 20,[9, 81, 69],⟨areaIndex (0,1,3),true,(76887/250000)⟩⟩, .regular ⟨.polynomial 21,[82, 76, 16],⟨areaIndex (0,3,9),true,(298621/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[14, 69, 60],⟨areaIndex (1,2,4),true,(298653/1000000)⟩⟩, .regular ⟨.polynomial 23,[72, 70, 13],⟨areaIndex (1,3,4),true,(150669/500000)⟩⟩,
   .regular ⟨.polynomial 24,[70, 8, 54],⟨areaIndex (1,4,5),true,(301571/1000000)⟩⟩, .regular ⟨.polynomial 25,[63, 61, 22],⟨areaIndex (2,4,8),true,(149789/500000)⟩⟩,
   .regular ⟨.polynomial 26,[62, 17, 54],⟨areaIndex (2,8,9),true,(75081/250000)⟩⟩, .regular ⟨.polynomial 1,[15, 58, 57],⟨areaIndex (3,4,5),true,(144793/500000)⟩⟩,
   .regular ⟨.polynomial 2,[98, 8, 28, 5, 54],⟨areaIndex (1,2,5),true,(168553/1000000)⟩⟩, .regular ⟨.polynomial 27,[99, 3, 15, 6, 55],⟨areaIndex (1,2,8),true,(34141/250000)⟩⟩,
   .regular ⟨.polynomial 28,[56, 29, 30, 74, 10],⟨areaIndex (0,2,3),false,(339/400)⟩⟩, .regular ⟨.polynomial 29,[95, 67, 17, 69, 13],⟨areaIndex (0,2,7),true,(62589/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(62589/500000)⟩, ⟨areaIndex (0,2,3),false,(339/400)⟩, ⟨areaIndex (1,2,8),true,(34141/250000)⟩,
   ⟨areaIndex (1,2,5),true,(168553/1000000)⟩, ⟨areaIndex (3,4,5),true,(144793/500000)⟩, ⟨areaIndex (2,8,9),true,(75081/250000)⟩,
   ⟨areaIndex (2,4,8),true,(149789/500000)⟩, ⟨areaIndex (1,4,5),true,(301571/1000000)⟩, ⟨areaIndex (1,3,4),true,(150669/500000)⟩,
   ⟨areaIndex (1,2,4),true,(298653/1000000)⟩, ⟨areaIndex (0,3,9),true,(298621/1000000)⟩, ⟨areaIndex (0,1,3),true,(76887/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[9, 72, 84, 76, 34],⟨areaIndex (1,2,3),true,(63379/500000)⟩⟩, .regular ⟨.polynomial 31,[77, 6, 73, 7, 16],⟨areaIndex (2,4,9),true,(2973/25000)⟩⟩,
   .regular ⟨.polynomial 32,[14, 70, 72, 44, 16],⟨areaIndex (2,5,7),true,(140877/1000000)⟩⟩, .regular ⟨.polynomial 33,[2, 67, 11, 75, 33],⟨areaIndex (1,3,9),true,(130107/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[100, 8, 95, 80, 53],⟨areaIndex (0,3,4),true,(192463/1000000)⟩⟩, .regular ⟨.polynomial 35,[81, 67, 11, 9, 54],⟨areaIndex (3,4,8),true,(1109/10000)⟩⟩,
   .regular ⟨.polynomial 36,[18, 70, 4, 10, 39],⟨areaIndex (2,3,4),true,(126669/1000000)⟩⟩, .regular ⟨.polynomial 4,[89, 69, 14, 70, 55],⟨areaIndex (1,5,8),true,(29017/250000)⟩⟩,
   .regular ⟨.polynomial 5,[83, 70, 20, 71, 56],⟨areaIndex (2,5,8),true,(35823/200000)⟩⟩, .regular ⟨.polynomial 8,[21, 30, 100, 33, 41, 88, 67],⟨areaIndex (1,5,7),true,(161847/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 7, 32, 42, 103, 22, 41],⟨areaIndex (0,4,7),true,(34981/200000)⟩⟩, .regular ⟨.polynomial 38,[22, 79, 92, 29, 104, 13, 26],⟨areaIndex (0,1,7),true,(26293/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(26293/200000)⟩, ⟨areaIndex (0,4,7),true,(34981/200000)⟩, ⟨areaIndex (1,5,7),true,(161847/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(35823/200000)⟩, ⟨areaIndex (1,5,8),true,(29017/250000)⟩, ⟨areaIndex (2,3,4),true,(126669/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(1109/10000)⟩, ⟨areaIndex (0,3,4),true,(192463/1000000)⟩, ⟨areaIndex (1,3,9),true,(130107/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(140877/1000000)⟩, ⟨areaIndex (2,4,9),true,(2973/25000)⟩, ⟨areaIndex (1,2,3),true,(63379/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[93, 17, 39, 14, 8, 80, 27],⟨areaIndex (1,7,9),true,(103891/1000000)⟩⟩, .regular ⟨.polynomial 10,[25, 106, 104, 87, 45, 35, 71],⟨areaIndex (3,5,7),true,(13997/100000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 74, 8, 37, 20, 41, 29],⟨areaIndex (4,7,9),true,(109117/1000000)⟩⟩, .regular ⟨.polynomial 41,[3, 108, 96],⟨areaIndex (0,1,3),true,(63493/200000)⟩⟩,
   .regular ⟨.polynomial 42,[16, 109, 90],⟨areaIndex (0,2,3),true,(155589/500000)⟩⟩, .regular ⟨.polynomial 11,[95, 9, 79],⟨areaIndex (1,4,5),true,(75517/250000)⟩⟩,
   .regular ⟨.polynomial 12,[12, 81, 80],⟨areaIndex (3,4,5),true,(2969/10000)⟩⟩, .regular ⟨.polynomial 13,[31],⟨areaIndex (2,4,9),false,(298187/1000000)⟩⟩,
   .support 43 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [25, 34] ⟨areaIndex (2,4,9),true,(129841/1000000)⟩, .regular ⟨.polynomial 16,[2],⟨areaIndex (2,3,5),false,(7031/10000)⟩⟩,
   .regular ⟨.polynomial 17,[15],⟨areaIndex (2,4,5),false,(873331/1000000)⟩⟩, .regular ⟨.polynomial 17,[35],⟨areaIndex (2,3,4),false,(298187/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(298187/1000000)⟩, ⟨areaIndex (2,4,5),false,(873331/1000000)⟩, ⟨areaIndex (2,3,5),false,(7031/10000)⟩,
   ⟨areaIndex (2,4,9),true,(129841/1000000)⟩, ⟨areaIndex (2,4,9),false,(298187/1000000)⟩, ⟨areaIndex (3,4,5),true,(2969/10000)⟩,
   ⟨areaIndex (1,4,5),true,(75517/250000)⟩, ⟨areaIndex (0,2,3),true,(155589/500000)⟩, ⟨areaIndex (0,1,3),true,(63493/200000)⟩,
   ⟨areaIndex (4,7,9),true,(109117/1000000)⟩, ⟨areaIndex (3,5,7),true,(13997/100000)⟩, ⟨areaIndex (1,7,9),true,(103891/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[25, 98, 117, 24, 114, 30, 18],⟨areaIndex (4,7,8),true,(14789/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[26, 99, 118, 25, 113, 16, 88],⟨areaIndex (5,7,8),true,(102449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[84, 96, 15, 26, 36, 98, 90],⟨areaIndex (3,7,9),true,(114691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[84, 89, 115, 117, 15, 106, 17],⟨areaIndex (1,7,8),true,(52931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[85, 90, 116, 118, 121, 50, 14],⟨areaIndex (3,7,8),true,(101307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[85, 14, 116, 18, 131, 38, 113],⟨areaIndex (1,2,7),true,(11473/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[47, 1, 2, 111, 114, 102, 35],⟨areaIndex (2,7,9),true,(117339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[82, 91, 18, 3, 39, 25, 95],⟨areaIndex (3,4,7),true,(59589/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[47, 3, 100, 106, 134, 16, 51],⟨areaIndex (0,1,7),true,(138903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[48, 4, 101, 107, 36, 115, 25],⟨areaIndex (1,5,7),true,(179787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[11, 96, 25, 40, 27, 15],⟨areaIndex (3,4,8),true,(57667/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[83, 97, 98, 0, 19, 48, 134],⟨areaIndex (0,1,8),true,(28147/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(28147/200000)⟩, ⟨areaIndex (3,4,8),true,(57667/500000)⟩, ⟨areaIndex (1,5,7),true,(179787/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(138903/1000000)⟩, ⟨areaIndex (3,4,7),true,(59589/500000)⟩, ⟨areaIndex (2,7,9),true,(117339/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(11473/100000)⟩, ⟨areaIndex (3,7,8),true,(101307/1000000)⟩, ⟨areaIndex (1,7,8),true,(52931/500000)⟩,
   ⟨areaIndex (3,7,9),true,(114691/1000000)⟩, ⟨areaIndex (5,7,8),true,(102449/1000000)⟩, ⟨areaIndex (4,7,8),true,(14789/125000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[84, 98, 99, 1, 19, 132, 68],⟨areaIndex (0,2,8),true,(9843/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[85, 99, 100, 2, 36, 46, 40],⟨areaIndex (1,2,8),true,(162531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[86, 100, 101, 3, 120, 20],⟨areaIndex (1,5,8),true,(29037/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[87, 101, 102, 4, 15, 17],⟨areaIndex (2,3,8),false,(131483/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[88, 102, 103, 5, 33, 17],⟨areaIndex (2,4,8),false,(57379/100000)⟩⟩, .support 18 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [25, 96] ⟨areaIndex (0,1,4),true,(95053/500000)⟩,
   .regular ⟨.polynomial 19,[110, 16],⟨areaIndex (2,4,5),true,(702299/1000000)⟩⟩, .regular ⟨.polynomial 20,[10, 136, 124],⟨areaIndex (0,1,3),true,(324903/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[137, 131, 17],⟨areaIndex (0,3,9),true,(300691/1000000)⟩⟩, .regular ⟨.polynomial 22,[15, 124, 115],⟨areaIndex (1,2,4),true,(30073/100000)⟩⟩,
   .regular ⟨.polynomial 23,[127, 125, 14],⟨areaIndex (1,3,4),true,(152589/500000)⟩⟩, .regular ⟨.polynomial 24,[125, 8, 109],⟨areaIndex (1,4,5),true,(75537/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(75537/250000)⟩, ⟨areaIndex (1,3,4),true,(152589/500000)⟩, ⟨areaIndex (1,2,4),true,(30073/100000)⟩,
   ⟨areaIndex (0,3,9),true,(300691/1000000)⟩, ⟨areaIndex (0,1,3),true,(324903/1000000)⟩, ⟨areaIndex (2,4,5),true,(702299/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(95053/500000)⟩, ⟨areaIndex (2,4,8),false,(57379/100000)⟩, ⟨areaIndex (2,3,8),false,(131483/250000)⟩,
   ⟨areaIndex (1,5,8),true,(29037/250000)⟩, ⟨areaIndex (1,2,8),true,(162531/1000000)⟩, ⟨areaIndex (0,2,8),true,(9843/31250)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 25,[118, 116, 23],⟨areaIndex (2,4,8),true,(38039/125000)⟩⟩, .regular ⟨.polynomial 26,[117, 18, 109],⟨areaIndex (2,8,9),true,(303339/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[15, 113, 112],⟨areaIndex (3,4,5),true,(150667/500000)⟩⟩, .regular ⟨.polynomial 2,[153, 8, 83, 5, 109],⟨areaIndex (1,2,5),true,(169261/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[110, 30, 84, 45, 9],⟨areaIndex (0,2,3),false,(416131/500000)⟩⟩, .regular ⟨.polynomial 29,[149, 121, 16, 123, 12],⟨areaIndex (0,2,7),true,(127523/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 126, 138, 47, 34],⟨areaIndex (1,2,3),true,(133299/1000000)⟩⟩, .regular ⟨.polynomial 32,[12, 123, 125, 46, 14],⟨areaIndex (2,5,7),true,(142859/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[1, 120, 9, 128, 32],⟨areaIndex (1,3,9),true,(68377/500000)⟩⟩, .regular ⟨.polynomial 44,[15, 8, 147, 11, 115],⟨areaIndex (1,4,8),true,(97347/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[154, 7, 149, 51, 35],⟨areaIndex (0,3,4),true,(101631/500000)⟩⟩, .regular ⟨.polynomial 35,[52, 121, 10, 8, 36],⟨areaIndex (3,4,8),true,(14811/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(14811/125000)⟩, ⟨areaIndex (0,3,4),true,(101631/500000)⟩, ⟨areaIndex (1,4,8),true,(97347/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(68377/500000)⟩, ⟨areaIndex (2,5,7),true,(142859/1000000)⟩, ⟨areaIndex (1,2,3),true,(133299/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(127523/1000000)⟩, ⟨areaIndex (0,2,3),false,(416131/500000)⟩, ⟨areaIndex (1,2,5),true,(169261/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(150667/500000)⟩, ⟨areaIndex (2,8,9),true,(303339/1000000)⟩, ⟨areaIndex (2,4,8),true,(38039/125000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 36,[17, 124, 39, 9, 93],⟨areaIndex (2,3,4),true,(66341/500000)⟩⟩, .regular ⟨.polynomial 4,[143, 123, 13, 124, 109],⟨areaIndex (1,5,8),true,(363/3125)⟩⟩,
   .regular ⟨.polynomial 5,[137, 124, 19, 125, 110],⟨areaIndex (2,5,8),true,(179193/1000000)⟩⟩, .regular ⟨.polynomial 37,[4, 7, 31, 95, 156, 20, 41],⟨areaIndex (0,4,7),true,(36297/200000)⟩⟩,
   .regular ⟨.polynomial 38,[20, 132, 145, 27, 157, 26, 24],⟨areaIndex (0,1,7),true,(141889/1000000)⟩⟩, .regular ⟨.polynomial 39,[146, 15, 38, 27, 8, 133, 25],⟨areaIndex (1,7,9),true,(7079/62500)⟩⟩,
   .regular ⟨.polynomial 45,[5, 126, 130, 134, 138, 41, 46],⟨areaIndex (3,7,8),true,(53643/500000)⟩⟩, .regular ⟨.polynomial 40,[6, 127, 7, 36, 18, 40, 27],⟨areaIndex (4,7,9),true,(116259/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[3, 161, 149],⟨areaIndex (0,1,3),true,(327889/1000000)⟩⟩, .regular ⟨.polynomial 42,[15, 162, 143],⟨areaIndex (0,2,3),true,(313523/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[12, 8, 132],⟨areaIndex (1,4,5),true,(306507/1000000)⟩⟩, .regular ⟨.polynomial 12,[11, 134, 133],⟨areaIndex (3,4,5),true,(38061/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(38061/125000)⟩, ⟨areaIndex (1,4,5),true,(306507/1000000)⟩, ⟨areaIndex (0,2,3),true,(313523/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(327889/1000000)⟩, ⟨areaIndex (4,7,9),true,(116259/1000000)⟩, ⟨areaIndex (3,7,8),true,(53643/500000)⟩,
   ⟨areaIndex (1,7,9),true,(7079/62500)⟩, ⟨areaIndex (0,1,7),true,(141889/1000000)⟩, ⟨areaIndex (0,4,7),true,(36297/200000)⟩,
   ⟨areaIndex (2,5,8),true,(179193/1000000)⟩, ⟨areaIndex (1,5,8),true,(363/3125)⟩, ⟨areaIndex (2,3,4),true,(66341/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 13,[29],⟨areaIndex (2,4,9),false,(297701/1000000)⟩⟩, .support 43 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [23, 32] ⟨areaIndex (2,4,9),true,(133199/1000000)⟩,
   .regular ⟨.polynomial 16,[2],⟨areaIndex (2,3,5),false,(86939/125000)⟩⟩, .regular ⟨.polynomial 17,[14],⟨areaIndex (2,4,5),false,(433659/500000)⟩⟩,
   .regular ⟨.polynomial 17,[33],⟨areaIndex (2,3,4),false,(297701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[24, 151, 170, 23, 167, 28, 17],⟨areaIndex (4,7,8),true,(60259/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[25, 152, 171, 24, 166, 15, 141],⟨areaIndex (5,7,8),true,(102631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[137, 149, 15, 25, 34, 151, 143],⟨areaIndex (3,7,9),true,(114909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[137, 142, 168, 170, 15, 159, 46],⟨areaIndex (1,7,8),true,(54631/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[137, 13, 168, 17, 183, 35, 165],⟨areaIndex (1,2,7),true,(114949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[99, 15, 1, 163, 166, 154, 32],⟨areaIndex (2,7,9),true,(117693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[134, 143, 17, 2, 36, 23, 147],⟨areaIndex (3,4,7),true,(24177/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(24177/200000)⟩, ⟨areaIndex (2,7,9),true,(117693/1000000)⟩, ⟨areaIndex (1,2,7),true,(114949/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(54631/500000)⟩, ⟨areaIndex (3,7,9),true,(114909/1000000)⟩, ⟨areaIndex (5,7,8),true,(102631/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(60259/500000)⟩, ⟨areaIndex (2,3,4),false,(297701/1000000)⟩, ⟨areaIndex (2,4,5),false,(433659/500000)⟩,
   ⟨areaIndex (2,3,5),false,(86939/125000)⟩, ⟨areaIndex (2,4,9),true,(133199/1000000)⟩, ⟨areaIndex (2,4,9),false,(297701/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[44, 17, 152, 158, 186, 15, 48],⟨areaIndex (0,1,7),true,(2234/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[45, 18, 153, 159, 33, 167, 23],⟨areaIndex (1,5,7),true,(45371/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[10, 148, 23, 37, 25, 14],⟨areaIndex (3,4,8),true,(121061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[135, 149, 150, 0, 17, 183, 119],⟨areaIndex (0,2,8),true,(315351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[136, 150, 151, 1, 33, 42, 36],⟨areaIndex (1,2,8),true,(41889/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[137, 151, 152, 2, 171, 18],⟨areaIndex (1,5,8),true,(116857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[138, 152, 153, 3, 13, 15],⟨areaIndex (2,3,8),false,(520693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[139, 153, 154, 4, 30, 15],⟨areaIndex (2,4,8),false,(568739/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[160, 13],⟨areaIndex (2,4,5),true,(702481/1000000)⟩⟩, .regular ⟨.polynomial 20,[8, 186, 174],⟨areaIndex (0,1,3),true,(20561/62500)⟩⟩,
   .regular ⟨.polynomial 21,[187, 181, 14],⟨areaIndex (0,3,9),true,(300909/1000000)⟩⟩, .regular ⟨.polynomial 22,[13, 174, 165],⟨areaIndex (1,2,4),true,(300949/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(300949/1000000)⟩, ⟨areaIndex (0,3,9),true,(300909/1000000)⟩, ⟨areaIndex (0,1,3),true,(20561/62500)⟩,
   ⟨areaIndex (2,4,5),true,(702481/1000000)⟩, ⟨areaIndex (2,4,8),false,(568739/1000000)⟩, ⟨areaIndex (2,3,8),false,(520693/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(116857/1000000)⟩, ⟨areaIndex (1,2,8),true,(41889/250000)⟩, ⟨areaIndex (0,2,8),true,(315351/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(121061/1000000)⟩, ⟨areaIndex (1,5,7),true,(45371/250000)⟩, ⟨areaIndex (0,1,7),true,(2234/15625)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 23,[177, 175, 12],⟨areaIndex (1,3,4),true,(61377/200000)⟩⟩, .regular ⟨.polynomial 24,[39, 7, 159],⟨areaIndex (1,4,5),true,(76801/250000)⟩⟩,
   .regular ⟨.polynomial 25,[168, 166, 20],⟨areaIndex (2,4,8),true,(153259/500000)⟩⟩, .regular ⟨.polynomial 26,[167, 16, 159],⟨areaIndex (2,8,9),true,(303693/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[13, 163, 162],⟨areaIndex (3,4,5),true,(307061/1000000)⟩⟩, .regular ⟨.polynomial 2,[203, 8, 133, 5, 159],⟨areaIndex (1,2,5),true,(3387/20000)⟩⟩,
   .regular ⟨.polynomial 28,[160, 27, 134, 41, 9],⟨areaIndex (0,2,3),false,(164027/200000)⟩⟩, .regular ⟨.polynomial 29,[199, 171, 15, 173, 11],⟨areaIndex (0,2,7),true,(128717/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 176, 188, 43, 31],⟨areaIndex (1,2,3),true,(135463/1000000)⟩⟩, .regular ⟨.polynomial 32,[12, 173, 175, 42, 13],⟨areaIndex (2,5,7),true,(144171/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[1, 170, 9, 178, 29],⟨areaIndex (1,3,9),true,(69093/500000)⟩⟩, .regular ⟨.polynomial 34,[203, 6, 198, 46, 31],⟨areaIndex (0,3,4),true,(209721/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(209721/1000000)⟩, ⟨areaIndex (1,3,9),true,(69093/500000)⟩, ⟨areaIndex (2,5,7),true,(144171/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(135463/1000000)⟩, ⟨areaIndex (0,2,7),true,(128717/1000000)⟩, ⟨areaIndex (0,2,3),false,(164027/200000)⟩,
   ⟨areaIndex (1,2,5),true,(3387/20000)⟩, ⟨areaIndex (3,4,5),true,(307061/1000000)⟩, ⟨areaIndex (2,8,9),true,(303693/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(153259/500000)⟩, ⟨areaIndex (1,4,5),true,(76801/250000)⟩, ⟨areaIndex (1,3,4),true,(61377/200000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 35,[47, 170, 9, 7, 32],⟨areaIndex (3,4,8),true,(24549/200000)⟩⟩, .regular ⟨.polynomial 36,[16, 173, 35, 8, 142],⟨areaIndex (2,3,4),true,(67479/500000)⟩⟩,
   .regular ⟨.polynomial 4,[192, 172, 12, 173, 158],⟨areaIndex (1,5,8),true,(116969/1000000)⟩⟩, .regular ⟨.polynomial 5,[186, 173, 18, 174, 159],⟨areaIndex (2,5,8),true,(89611/500000)⟩⟩,
   .regular ⟨.polynomial 37,[4, 6, 28, 144, 205, 19, 37],⟨areaIndex (0,4,7),true,(23237/125000)⟩⟩, .regular ⟨.polynomial 38,[19, 181, 194, 25, 206, 24, 22],⟨areaIndex (0,1,7),true,(9063/62500)⟩⟩,
   .regular ⟨.polynomial 39,[195, 14, 34, 25, 7, 182, 23],⟨areaIndex (1,7,9),true,(1159/10000)⟩⟩, .regular ⟨.polynomial 45,[5, 175, 179, 183, 187, 37, 42],⟨areaIndex (3,7,8),true,(108861/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 176, 7, 33, 17, 36, 25],⟨areaIndex (4,7,9),true,(29873/250000)⟩⟩, .regular ⟨.polynomial 41,[3, 210, 198],⟨areaIndex (0,1,3),true,(5172/15625)⟩⟩,
   .regular ⟨.polynomial 42,[14, 211, 192],⟨areaIndex (0,2,3),true,(314717/1000000)⟩⟩, .regular ⟨.polynomial 12,[10, 182, 181],⟨areaIndex (3,4,5),true,(61749/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(61749/200000)⟩, ⟨areaIndex (0,2,3),true,(314717/1000000)⟩, ⟨areaIndex (0,1,3),true,(5172/15625)⟩,
   ⟨areaIndex (4,7,9),true,(29873/250000)⟩, ⟨areaIndex (3,7,8),true,(108861/1000000)⟩, ⟨areaIndex (1,7,9),true,(1159/10000)⟩,
   ⟨areaIndex (0,1,7),true,(9063/62500)⟩, ⟨areaIndex (0,4,7),true,(23237/125000)⟩, ⟨areaIndex (2,5,8),true,(89611/500000)⟩,
   ⟨areaIndex (1,5,8),true,(116969/1000000)⟩, ⟨areaIndex (2,3,4),true,(67479/500000)⟩, ⟨areaIndex (3,4,8),true,(24549/200000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 13,[27],⟨areaIndex (2,4,9),false,(297519/1000000)⟩⟩, .support 43 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [21, 29] ⟨areaIndex (2,4,9),true,(67427/500000)⟩,
   .regular ⟨.polynomial 16,[2],⟨areaIndex (2,3,5),false,(138251/200000)⟩⟩, .regular ⟨.polynomial 17,[13],⟨areaIndex (2,4,5),false,(432521/500000)⟩⟩,
   .regular ⟨.polynomial 17,[31],⟨areaIndex (2,3,4),false,(297519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[22, 199, 218, 21, 215, 26, 16],⟨areaIndex (4,7,8),true,(3047/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[23, 200, 219, 22, 214, 14, 189],⟨areaIndex (5,7,8),true,(102777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[185, 197, 14, 23, 32, 199, 191],⟨areaIndex (3,7,9),true,(28733/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[185, 190, 216, 218, 14, 207, 42],⟨areaIndex (1,7,8),true,(109839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[185, 12, 216, 16, 231, 33, 213],⟨areaIndex (1,2,7),true,(114973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[147, 14, 1, 211, 214, 202, 30],⟨areaIndex (2,7,9),true,(23547/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[182, 191, 16, 2, 34, 22, 195],⟨areaIndex (3,4,7),true,(30443/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(30443/250000)⟩, ⟨areaIndex (2,7,9),true,(23547/200000)⟩, ⟨areaIndex (1,2,7),true,(114973/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(109839/1000000)⟩, ⟨areaIndex (3,7,9),true,(28733/250000)⟩, ⟨areaIndex (5,7,8),true,(102777/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(3047/25000)⟩, ⟨areaIndex (2,3,4),false,(297519/1000000)⟩, ⟨areaIndex (2,4,5),false,(432521/500000)⟩,
   ⟨areaIndex (2,3,5),false,(138251/200000)⟩, ⟨areaIndex (2,4,9),true,(67427/500000)⟩, ⟨areaIndex (2,4,9),false,(297519/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[41, 16, 200, 206, 30, 214, 21],⟨areaIndex (1,5,7),true,(5713/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[9, 195, 21, 34, 23, 13],⟨areaIndex (3,4,8),true,(123909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[182, 196, 197, 0, 15, 230, 166],⟨areaIndex (0,2,8),true,(157771/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[183, 197, 198, 1, 30, 39, 33],⟨areaIndex (1,2,8),true,(169143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[184, 198, 199, 2, 11, 13],⟨areaIndex (2,3,8),false,(64721/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[185, 199, 200, 3, 27, 13],⟨areaIndex (2,4,8),false,(566827/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[206, 11],⟨areaIndex (2,4,5),true,(702627/1000000)⟩⟩, .regular ⟨.polynomial 22,[9, 218, 209],⟨areaIndex (1,2,4),true,(300973/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[210, 208, 14],⟨areaIndex (2,4,8),true,(7697/25000)⟩⟩, .regular ⟨.polynomial 26,[209, 10, 201],⟨areaIndex (2,8,9),true,(60747/200000)⟩⟩,
   .regular ⟨.polynomial 1,[8, 205, 204],⟨areaIndex (3,4,5),true,(309909/1000000)⟩⟩, .regular ⟨.polynomial 28,[201, 20, 175, 33, 4],⟨areaIndex (0,2,3),false,(20343/25000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(20343/25000)⟩, ⟨areaIndex (3,4,5),true,(309909/1000000)⟩, ⟨areaIndex (2,8,9),true,(60747/200000)⟩,
   ⟨areaIndex (2,4,8),true,(7697/25000)⟩, ⟨areaIndex (1,2,4),true,(300973/1000000)⟩, ⟨areaIndex (2,4,5),true,(702627/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(566827/1000000)⟩, ⟨areaIndex (2,3,8),false,(64721/125000)⟩, ⟨areaIndex (1,2,8),true,(169143/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(157771/500000)⟩, ⟨areaIndex (3,4,8),true,(123909/1000000)⟩, ⟨areaIndex (1,5,7),true,(5713/31250)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 29,[240, 212, 9, 214, 6],⟨areaIndex (0,2,7),true,(64591/500000)⟩⟩, .regular ⟨.polynomial 32,[6, 213, 215, 33, 7],⟨areaIndex (2,5,7),true,(72343/500000)⟩⟩,
   .regular ⟨.polynomial 34,[242, 3, 237, 36, 22],⟨areaIndex (0,3,4),true,(2657/12500)⟩⟩, .regular ⟨.polynomial 35,[37, 209, 6, 4, 23],⟨areaIndex (3,4,8),true,(124809/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[9, 212, 26, 5, 181],⟨areaIndex (2,3,4),true,(136109/1000000)⟩⟩, .regular ⟨.polynomial 5,[224, 211, 10, 212, 197],⟨areaIndex (2,5,8),true,(89623/500000)⟩⟩,
   .regular ⟨.polynomial 37,[3, 4, 18, 182, 243, 11, 27],⟨areaIndex (0,4,7),true,(188169/1000000)⟩⟩, .regular ⟨.polynomial 38,[33, 219, 232, 16, 244, 15, 14],⟨areaIndex (0,1,7),true,(9157/62500)⟩⟩,
   .regular ⟨.polynomial 45,[3, 212, 216, 220, 224, 26, 31],⟨areaIndex (3,7,8),true,(109713/1000000)⟩⟩, .regular ⟨.polynomial 40,[4, 213, 5, 22, 12, 25, 16],⟨areaIndex (4,7,9),true,(121169/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 247, 228],⟨areaIndex (0,2,3),true,(157591/500000)⟩⟩, .regular ⟨.polynomial 12,[7, 218, 217],⟨areaIndex (3,4,5),true,(310809/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(310809/1000000)⟩, ⟨areaIndex (0,2,3),true,(157591/500000)⟩, ⟨areaIndex (4,7,9),true,(121169/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(109713/1000000)⟩, ⟨areaIndex (0,1,7),true,(9157/62500)⟩, ⟨areaIndex (0,4,7),true,(188169/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(89623/500000)⟩, ⟨areaIndex (2,3,4),true,(136109/1000000)⟩, ⟨areaIndex (3,4,8),true,(124809/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(2657/12500)⟩, ⟨areaIndex (2,5,7),true,(72343/500000)⟩, ⟨areaIndex (0,2,7),true,(64591/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 16,[0],⟨areaIndex (2,3,5),false,(689191/1000000)⟩⟩, .regular ⟨.polynomial 17,[8],⟨areaIndex (2,4,5),false,(863891/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[19],⟨areaIndex (2,3,4),false,(297373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[15, 233, 252, 14, 249, 18, 11],⟨areaIndex (4,7,8),true,(7663/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[16, 234, 253, 15, 248, 10, 223],⟨areaIndex (5,7,8),true,(102857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[218, 223, 249, 251, 9, 240, 28],⟨areaIndex (1,7,8),true,(110179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[218, 8, 249, 11, 264, 22, 246],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[180, 10, 1, 244, 247, 235, 21],⟨areaIndex (2,7,9),true,(5887/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[6, 226, 14, 23, 15, 8],⟨areaIndex (3,4,8),true,(6271/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[213, 227, 228, 0, 10, 261, 197],⟨areaIndex (0,2,8),true,(9863/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[214, 228, 229, 1, 7, 9],⟨areaIndex (2,3,8),false,(516341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[215, 229, 230, 2, 18, 9],⟨areaIndex (2,4,8),false,(28293/50000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(28293/50000)⟩, ⟨areaIndex (2,3,8),false,(516341/1000000)⟩, ⟨areaIndex (0,2,8),true,(9863/31250)⟩,
   ⟨areaIndex (3,4,8),true,(6271/50000)⟩, ⟨areaIndex (2,7,9),true,(5887/50000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩,
   ⟨areaIndex (1,7,8),true,(110179/1000000)⟩, ⟨areaIndex (5,7,8),true,(102857/1000000)⟩, ⟨areaIndex (4,7,8),true,(7663/62500)⟩,
   ⟨areaIndex (2,3,4),false,(297373/1000000)⟩, ⟨areaIndex (2,4,5),false,(863891/1000000)⟩, ⟨areaIndex (2,3,5),false,(689191/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 19,[236, 7],⟨areaIndex (2,4,5),true,(702707/1000000)⟩⟩, .regular ⟨.polynomial 22,[6, 248, 239],⟨areaIndex (1,2,4),true,(12039/40000)⟩⟩,
   .regular ⟨.polynomial 25,[240, 238, 10],⟨areaIndex (2,4,8),true,(4822/15625)⟩⟩, .regular ⟨.polynomial 26,[239, 7, 231],⟨areaIndex (2,8,9),true,(15187/50000)⟩⟩,
   .regular ⟨.polynomial 1,[7, 235, 234],⟨areaIndex (3,4,5),true,(15571/50000)⟩⟩, .regular ⟨.polynomial 28,[231, 16, 205, 24, 4],⟨areaIndex (0,2,3),false,(810581/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[270, 242, 8, 244, 6],⟨areaIndex (0,2,7),true,(25883/200000)⟩⟩, .regular ⟨.polynomial 31,[26, 3, 247, 4, 8],⟨areaIndex (2,4,9),true,(135651/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[27, 238, 5, 3, 18],⟨areaIndex (3,4,8),true,(125901/1000000)⟩⟩, .regular ⟨.polynomial 36,[8, 241, 1, 4, 210],⟨areaIndex (2,3,4),true,(136693/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[253, 240, 9, 241, 226],⟨areaIndex (2,5,8),true,(89629/500000)⟩⟩, .regular ⟨.polynomial 42,[4, 272, 253],⟨areaIndex (0,2,3),true,(63083/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(63083/200000)⟩, ⟨areaIndex (2,5,8),true,(89629/500000)⟩, ⟨areaIndex (2,3,4),true,(136693/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(125901/1000000)⟩, ⟨areaIndex (2,4,9),true,(135651/1000000)⟩, ⟨areaIndex (0,2,7),true,(25883/200000)⟩,
   ⟨areaIndex (0,2,3),false,(810581/1000000)⟩, ⟨areaIndex (3,4,5),true,(15571/50000)⟩, ⟨areaIndex (2,8,9),true,(15187/50000)⟩,
   ⟨areaIndex (2,4,8),true,(4822/15625)⟩, ⟨areaIndex (1,2,4),true,(12039/40000)⟩, ⟨areaIndex (2,4,5),true,(702707/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 12,[3, 243, 242],⟨areaIndex (3,4,5),true,(311901/1000000)⟩⟩, .regular ⟨.polynomial 16,[0],⟨areaIndex (2,3,5),false,(688099/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[4],⟨areaIndex (2,4,5),false,(863307/1000000)⟩⟩, .regular ⟨.polynomial 17,[14],⟨areaIndex (2,3,4),false,(297293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[10, 258, 277, 9, 274, 13, 7],⟨areaIndex (4,7,8),true,(12299/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[11, 259, 278, 10, 273, 6, 248],⟨areaIndex (5,7,8),true,(6431/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[3, 248, 7, 15, 8, 5],⟨areaIndex (3,4,8),true,(126221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[235, 249, 250, 0, 7, 283, 219],⟨areaIndex (0,2,8),true,(315653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[236, 250, 251, 1, 4, 6],⟨areaIndex (2,3,8),false,(103117/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[237, 251, 252, 2, 11, 6],⟨areaIndex (2,4,8),false,(565369/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[258, 4],⟨areaIndex (2,4,5),true,(351373/500000)⟩⟩, .regular ⟨.polynomial 25,[261, 259, 6],⟨areaIndex (2,4,8),true,(30899/100000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(30899/100000)⟩, ⟨areaIndex (2,4,5),true,(351373/500000)⟩, ⟨areaIndex (2,4,8),false,(565369/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(103117/200000)⟩, ⟨areaIndex (0,2,8),true,(315653/1000000)⟩, ⟨areaIndex (3,4,8),true,(126221/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(6431/62500)⟩, ⟨areaIndex (4,7,8),true,(12299/100000)⟩, ⟨areaIndex (2,3,4),false,(297293/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(863307/1000000)⟩, ⟨areaIndex (2,3,5),false,(688099/1000000)⟩, ⟨areaIndex (3,4,5),true,(311901/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 1,[5, 255, 254],⟨areaIndex (3,4,5),true,(312221/1000000)⟩⟩, .regular ⟨.polynomial 28,[251, 11, 225, 15, 2],⟨areaIndex (0,2,3),false,(404467/500000)⟩⟩,
   .regular ⟨.polynomial 29,[290, 262, 6, 264, 4],⟨areaIndex (0,2,7),true,(64767/500000)⟩⟩, .regular ⟨.polynomial 31,[17, 23, 267, 3, 6],⟨areaIndex (2,4,9),true,(136263/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[18, 258, 4, 3, 13],⟨areaIndex (3,4,8),true,(126473/1000000)⟩⟩, .regular ⟨.polynomial 36,[6, 261, 1, 4, 230],⟨areaIndex (2,3,4),true,(68539/500000)⟩⟩,
   .regular ⟨.polynomial 5,[273, 260, 7, 261, 246],⟨areaIndex (2,5,8),true,(35853/200000)⟩⟩, .regular ⟨.polynomial 42,[4, 292, 273],⟨areaIndex (0,2,3),true,(157767/500000)⟩⟩,
   .regular ⟨.polynomial 12,[3, 263, 262],⟨areaIndex (3,4,5),true,(312473/1000000)⟩⟩, .regular ⟨.polynomial 16,[0],⟨areaIndex (2,3,5),false,(687527/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[4],⟨areaIndex (2,4,5),false,(431461/500000)⟩⟩, .regular ⟨.polynomial 17,[12],⟨areaIndex (2,3,4),false,(148627/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(148627/500000)⟩, ⟨areaIndex (2,4,5),false,(431461/500000)⟩, ⟨areaIndex (2,3,5),false,(687527/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(312473/1000000)⟩, ⟨areaIndex (0,2,3),true,(157767/500000)⟩, ⟨areaIndex (2,5,8),true,(35853/200000)⟩,
   ⟨areaIndex (2,3,4),true,(68539/500000)⟩, ⟨areaIndex (3,4,8),true,(126473/1000000)⟩, ⟨areaIndex (2,4,9),true,(136263/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(64767/500000)⟩, ⟨areaIndex (0,2,3),false,(404467/500000)⟩, ⟨areaIndex (3,4,5),true,(312221/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[10, 278, 297, 9, 294, 12, 7],⟨areaIndex (4,7,8),true,(123191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[11, 279, 298, 10, 293, 6, 268],⟨areaIndex (5,7,8),true,(102917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[3, 268, 7, 14, 8, 5],⟨areaIndex (3,4,8),true,(126661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[255, 269, 270, 0, 7, 303, 239],⟨areaIndex (0,2,8),true,(39459/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[256, 270, 271, 1, 4, 6],⟨areaIndex (2,3,8),false,(51519/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[257, 271, 272, 2, 11, 6],⟨areaIndex (2,4,8),false,(282523/500000)⟩⟩,
   .regular ⟨.polynomial 19,[278, 4],⟨areaIndex (2,4,5),true,(702767/1000000)⟩⟩, .regular ⟨.polynomial 25,[281, 279, 6],⟨areaIndex (2,4,8),true,(309191/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 275, 274],⟨areaIndex (3,4,5),true,(312661/1000000)⟩⟩, .regular ⟨.polynomial 28,[271, 11, 245, 15, 2],⟨areaIndex (0,2,3),false,(20201/25000)⟩⟩,
   .regular ⟨.polynomial 29,[310, 282, 6, 284, 4],⟨areaIndex (0,2,7),true,(129611/1000000)⟩⟩, .regular ⟨.polynomial 31,[17, 43, 287, 3, 6],⟨areaIndex (2,4,9),true,(13663/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(13663/100000)⟩, ⟨areaIndex (0,2,7),true,(129611/1000000)⟩, ⟨areaIndex (0,2,3),false,(20201/25000)⟩,
   ⟨areaIndex (3,4,5),true,(312661/1000000)⟩, ⟨areaIndex (2,4,8),true,(309191/1000000)⟩, ⟨areaIndex (2,4,5),true,(702767/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(282523/500000)⟩, ⟨areaIndex (2,3,8),false,(51519/100000)⟩, ⟨areaIndex (0,2,8),true,(39459/125000)⟩,
   ⟨areaIndex (3,4,8),true,(126661/1000000)⟩, ⟨areaIndex (5,7,8),true,(102917/1000000)⟩, ⟨areaIndex (4,7,8),true,(123191/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 35,[18, 278, 4, 3, 13],⟨areaIndex (3,4,8),true,(126801/1000000)⟩⟩, .regular ⟨.polynomial 36,[6, 281, 1, 4, 250],⟨areaIndex (2,3,4),true,(68651/500000)⟩⟩,
   .regular ⟨.polynomial 5,[293, 280, 7, 281, 266],⟨areaIndex (2,5,8),true,(44817/250000)⟩⟩, .regular ⟨.polynomial 42,[4, 312, 293],⟨areaIndex (0,2,3),true,(315611/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[3, 283, 282],⟨areaIndex (3,4,5),true,(312801/1000000)⟩⟩, .regular ⟨.polynomial 16,[0],⟨areaIndex (2,3,5),false,(687199/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[4],⟨areaIndex (2,4,5),false,(431349/500000)⟩⟩, .regular ⟨.polynomial 17,[12],⟨areaIndex (2,3,4),false,(297233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[10, 298, 317, 9, 314, 12, 7],⟨areaIndex (4,7,8),true,(123303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[11, 299, 318, 10, 313, 6, 288],⟨areaIndex (5,7,8),true,(6433/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[3, 288, 7, 14, 8, 5],⟨areaIndex (3,4,8),true,(126909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[275, 289, 290, 0, 7, 323, 259],⟨areaIndex (0,2,8),true,(63137/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(63137/200000)⟩, ⟨areaIndex (3,4,8),true,(126909/1000000)⟩, ⟨areaIndex (5,7,8),true,(6433/62500)⟩,
   ⟨areaIndex (4,7,8),true,(123303/1000000)⟩, ⟨areaIndex (2,3,4),false,(297233/1000000)⟩, ⟨areaIndex (2,4,5),false,(431349/500000)⟩,
   ⟨areaIndex (2,3,5),false,(687199/1000000)⟩, ⟨areaIndex (3,4,5),true,(312801/1000000)⟩, ⟨areaIndex (0,2,3),true,(315611/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(44817/250000)⟩, ⟨areaIndex (2,3,4),true,(68651/500000)⟩, ⟨areaIndex (3,4,8),true,(126801/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[276, 290, 291, 1, 4, 6],⟨areaIndex (2,3,8),false,(514963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[277, 291, 292, 2, 11, 6],⟨areaIndex (2,4,8),false,(564857/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[298, 4],⟨areaIndex (2,4,5),true,(351389/500000)⟩⟩, .regular ⟨.polynomial 25,[301, 299, 6],⟨areaIndex (2,4,8),true,(309303/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 295, 294],⟨areaIndex (3,4,5),true,(312909/1000000)⟩⟩, .regular ⟨.polynomial 28,[291, 11, 265, 15, 2],⟨areaIndex (0,2,3),false,(807527/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[330, 302, 6, 304, 4],⟨areaIndex (0,2,7),true,(129657/1000000)⟩⟩, .regular ⟨.polynomial 31,[17, 63, 307, 3, 6],⟨areaIndex (2,4,9),true,(136843/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[18, 298, 4, 3, 13],⟨areaIndex (3,4,8),true,(31747/250000)⟩⟩, .regular ⟨.polynomial 36,[6, 301, 1, 4, 270],⟨areaIndex (2,3,4),true,(137431/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[313, 300, 7, 301, 286],⟨areaIndex (2,5,8),true,(17927/100000)⟩⟩, .regular ⟨.polynomial 42,[4, 332, 313],⟨areaIndex (0,2,3),true,(315657/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(315657/1000000)⟩, ⟨areaIndex (2,5,8),true,(17927/100000)⟩, ⟨areaIndex (2,3,4),true,(137431/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(31747/250000)⟩, ⟨areaIndex (2,4,9),true,(136843/1000000)⟩, ⟨areaIndex (0,2,7),true,(129657/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(807527/1000000)⟩, ⟨areaIndex (3,4,5),true,(312909/1000000)⟩, ⟨areaIndex (2,4,8),true,(309303/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(351389/500000)⟩, ⟨areaIndex (2,4,8),false,(564857/1000000)⟩, ⟨areaIndex (2,3,8),false,(514963/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 12,[3, 303, 302],⟨areaIndex (3,4,5),true,(78247/250000)⟩⟩, .regular ⟨.polynomial 16,[0],⟨areaIndex (2,3,5),false,(171753/250000)⟩⟩,
   .regular ⟨.polynomial 17,[4],⟨areaIndex (2,4,5),false,(862569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[9, 317, 336, 8, 333, 11, 6],⟨areaIndex (4,7,8),true,(123367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[10, 318, 337, 9, 332, 5, 307],⟨areaIndex (5,7,8),true,(20587/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[2, 307, 6, 13, 7, 4],⟨areaIndex (3,4,8),true,(127049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[294, 308, 309, 0, 6, 342, 278],⟨areaIndex (0,2,8),true,(78923/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[295, 309, 310, 1, 9, 4],⟨areaIndex (2,4,8),false,(564749/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[316, 3],⟨areaIndex (2,4,5),true,(140557/200000)⟩⟩, .regular ⟨.polynomial 25,[319, 317, 5],⟨areaIndex (2,4,8),true,(309367/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 313, 312],⟨areaIndex (3,4,5),true,(313049/1000000)⟩⟩, .regular ⟨.polynomial 28,[309, 9, 283, 13, 2],⟨areaIndex (0,2,3),false,(807233/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(807233/1000000)⟩, ⟨areaIndex (3,4,5),true,(313049/1000000)⟩, ⟨areaIndex (2,4,8),true,(309367/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(140557/200000)⟩, ⟨areaIndex (2,4,8),false,(564749/1000000)⟩, ⟨areaIndex (0,2,8),true,(78923/250000)⟩,
   ⟨areaIndex (3,4,8),true,(127049/1000000)⟩, ⟨areaIndex (5,7,8),true,(20587/200000)⟩, ⟨areaIndex (4,7,8),true,(123367/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(862569/1000000)⟩, ⟨areaIndex (2,3,5),false,(171753/250000)⟩, ⟨areaIndex (3,4,5),true,(78247/250000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 29,[348, 320, 5, 322, 4],⟨areaIndex (0,2,7),true,(64841/500000)⟩⟩, .regular ⟨.polynomial 35,[15, 315, 3, 2, 10],⟨areaIndex (3,4,8),true,(63547/500000)⟩⟩,
   .regular ⟨.polynomial 12,[0, 317, 316],⟨areaIndex (3,4,5),true,(156547/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[3, 329, 348, 2, 346, 6, 0],⟨areaIndex (4,5,7),true,(3333/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[4, 330, 349, 3, 346, 6, 2],⟨areaIndex (4,7,8),true,(30851/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,5, true⟩,[9, 0, 325, 327, 289, 348, 345],⟨areaIndex (0,5,7),true,(10267/62500)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(10267/62500)⟩, ⟨areaIndex (4,7,8),true,(30851/250000)⟩, ⟨areaIndex (4,5,7),true,(3333/10000)⟩,
   ⟨areaIndex (3,4,5),true,(156547/500000)⟩, ⟨areaIndex (3,4,8),true,(63547/500000)⟩, ⟨areaIndex (0,2,7),true,(64841/500000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(10267/62500)⟩, ⟨areaIndex (1,2,4),true,(12039/40000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(309367/1000000)⟩, ⟨areaIndex (4,5,7),true,(3333/10000)⟩]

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
  have hsub : exported.all (state25.contains) = true := by decide +kernel
  intro e he
  exact hb26 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppppmmmStage0
