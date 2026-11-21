module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppmmppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmppmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((135471/1000000),(313771/500000)), ((107573/1000000),(201211/500000)), ((20759/50000),(881577/1000000)), ((607337/1000000),(907/1000)), ((337637/1000000),(847021/1000000)), ((6073/10000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((465073/1000000),(106453/125000)), ((152339/1000000),(554921/1000000)), ((122503/1000000),(25487/40000)), ((185151/500000),(895613/1000000)), ((71/100),(1)), ((60073/500000),(59437/100000))]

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
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (1,7,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(4157952683/5000000000)⟩, ⟨areaIndex (2,4,9),false,(63090923291/100000000000)⟩, ⟨areaIndex (2,4,5),false,(2151477853/2500000000)⟩,
   ⟨areaIndex (2,3,4),false,(655151501/1000000000)⟩, ⟨areaIndex (1,5,9),false,(95636516401/100000000000)⟩, ⟨areaIndex (1,4,9),false,(27024554083/31250000000)⟩,
   ⟨areaIndex (1,3,5),false,(989995711/1000000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,5),false,(732274218109/1000000000000)⟩,
   ⟨areaIndex (0,3,5),false,(864529/1000000)⟩, ⟨areaIndex (0,2,9),false,(7672120613/12500000000)⟩, ⟨areaIndex (0,2,3),false,(436952872633/500000000000)⟩,
   ⟨areaIndex (0,1,3),false,(185000511819/250000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(337637/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(607303980201/1000000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(225118500121/1000000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(67875602691/500000000000)⟩, ⟨areaIndex (0,2,4),true,(183259255347/500000000000)⟩,
   ⟨areaIndex (0,2,3),true,(8284508147/25000000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(8671250009/62500000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (4157952683/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (63090923291/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (2151477853/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (655151501/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (95636516401/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (27024554083/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (989995711/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (732274218109/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (864529/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (7672120613/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (436952872633/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (185000511819/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (337637/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (607303980201/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (225118500121/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (67875602691/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (183259255347/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (8284508147/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (8671250009/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨9,0,1,3,4⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 0 8 1 2 3 5

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 0 8 2 3 4 5

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 2 4 0 1 7 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 4 0 3 7 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 3 5 0 2 4 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 4 8 0 1 3 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,1,7,9)

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (0,3,5,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def terms14 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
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

def terms17 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation18 : Relation := .fan (0,1,9) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (0,4,5) 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (2,3,4) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (2,4,5) 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (3,5,7) 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨5,0,4,7,8⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 0 7 1 3 5 9

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 1 9 0 2 3 5

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 1 9 0 2 5 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 2 5 0 3 4 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 4 8 0 2 3 5

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 7 9 0 2 3 5

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (0,2,3,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,4,5,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (2,4,5,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (0,2,3) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,3,5) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   clause14_holds S hbox hs,
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[50, 33, 48, 36, 12],⟨areaIndex (1,2,5),true,(55693/500000)⟩⟩, .regular ⟨.polynomial 1,[49, 32, 47, 34, 5],⟨areaIndex (0,1,3),true,(204299/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[52, 31, 46, 38, 13],⟨areaIndex (1,2,4),true,(9169/62500)⟩⟩, .regular ⟨.polynomial 3,[48, 27, 47, 30, 6],⟨areaIndex (0,2,7),true,(24767/250000)⟩⟩,
   .regular ⟨.polynomial 4,[32, 28, 31, 29, 7],⟨areaIndex (2,5,7),true,(73221/500000)⟩⟩, .regular ⟨.polynomial 5,[51, 24, 44, 36, 10],⟨areaIndex (0,3,9),true,(12829/125000)⟩⟩,
   .regular ⟨.polynomial 6,[42, 44, 34, 53, 5, 48, 12],⟨areaIndex (0,2,8),true,(101867/1000000)⟩⟩, .regular ⟨.polynomial 7,[36, 45, 28, 0, 35, 47, 9],⟨areaIndex (0,3,8),true,(23231/200000)⟩⟩,
   .regular ⟨.polynomial 8,[38, 52, 45, 5, 54, 32, 9],⟨areaIndex (0,1,7),true,(58389/500000)⟩⟩, .regular ⟨.polynomial 9,[25, 53, 46, 38, 3, 33, 10],⟨areaIndex (0,3,7),true,(55141/500000)⟩⟩,
   .regular ⟨.polynomial 10,[54, 27, 50, 38, 3, 31, 19],⟨areaIndex (2,4,8),true,(125041/1000000)⟩⟩, .regular ⟨.polynomial 11,[9, 26, 44, 51, 59, 31, 20],⟨areaIndex (1,4,8),true,(9731/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(9731/100000)⟩, ⟨areaIndex (2,4,8),true,(125041/1000000)⟩, ⟨areaIndex (0,3,7),true,(55141/500000)⟩,
   ⟨areaIndex (0,1,7),true,(58389/500000)⟩, ⟨areaIndex (0,3,8),true,(23231/200000)⟩, ⟨areaIndex (0,2,8),true,(101867/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(12829/125000)⟩, ⟨areaIndex (2,5,7),true,(73221/500000)⟩, ⟨areaIndex (0,2,7),true,(24767/250000)⟩,
   ⟨areaIndex (1,2,4),true,(9169/62500)⟩, ⟨areaIndex (0,1,3),true,(204299/1000000)⟩, ⟨areaIndex (1,2,5),true,(55693/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[3, 49, 42],⟨areaIndex (0,1,9),true,(151389/500000)⟩⟩, .regular ⟨.polynomial 13,[5, 51, 30],⟨areaIndex (0,3,5),true,(60431/200000)⟩⟩,
   .regular ⟨.polynomial 14,[37],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 15,[56],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 16,[37],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 16,[45],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[28, 40, 55, 14, 61, 47, 37],⟨areaIndex (3,4,7),true,(6383/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[27, 34, 57, 59, 15, 43, 14],⟨areaIndex (2,7,8),true,(100557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[28, 35, 58, 60, 10, 1, 38],⟨areaIndex (3,7,8),true,(33479/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[28, 48, 53, 56, 9, 10, 41],⟨areaIndex (4,7,8),true,(97871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[25, 3, 46, 49, 6, 8, 63],⟨areaIndex (0,5,7),true,(141143/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[26, 4, 47, 50, 6, 44],⟨areaIndex (3,5,7),false,(318149/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(318149/500000)⟩, ⟨areaIndex (0,5,7),true,(141143/500000)⟩, ⟨areaIndex (4,7,8),true,(97871/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(33479/250000)⟩, ⟨areaIndex (2,7,8),true,(100557/1000000)⟩, ⟨areaIndex (3,4,7),true,(6383/50000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (0,3,5),true,(60431/200000)⟩, ⟨areaIndex (0,1,9),true,(151389/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[27, 5, 48, 51, 9, 6],⟨areaIndex (4,5,7),false,(559743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[26, 39, 47, 49, 75, 74, 12],⟨areaIndex (0,1,7),true,(16333/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 39, 5, 43, 54, 21],⟨areaIndex (2,5,8),true,(122837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[2, 40, 5, 42, 68, 4],⟨areaIndex (0,5,8),true,(11657/125000)⟩⟩,
   .regular ⟨.polynomial 17,[8, 41],⟨areaIndex (2,3,5),true,(700407/1000000)⟩⟩, .regular ⟨.polynomial 18,[3, 66, 59],⟨areaIndex (0,1,9),true,(39583/125000)⟩⟩,
   .regular ⟨.polynomial 19,[70, 2, 45],⟨areaIndex (0,4,5),true,(34907/125000)⟩⟩, .regular ⟨.polynomial 20,[58, 55, 12],⟨areaIndex (2,3,4),true,(15683/50000)⟩⟩,
   .regular ⟨.polynomial 21,[21, 5, 47],⟨areaIndex (2,4,5),true,(170439/500000)⟩⟩, .regular ⟨.polynomial 22,[50, 12, 46],⟨areaIndex (3,5,7),true,(79979/250000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 58, 61, 1, 37],⟨areaIndex (2,5,7),true,(36953/250000)⟩⟩, .regular ⟨.polynomial 23,[6, 54, 61, 56, 38],⟨areaIndex (3,5,9),true,(901/8000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(901/8000)⟩, ⟨areaIndex (2,5,7),true,(36953/250000)⟩, ⟨areaIndex (3,5,7),true,(79979/250000)⟩,
   ⟨areaIndex (2,4,5),true,(170439/500000)⟩, ⟨areaIndex (2,3,4),true,(15683/50000)⟩, ⟨areaIndex (0,4,5),true,(34907/125000)⟩,
   ⟨areaIndex (0,1,9),true,(39583/125000)⟩, ⟨areaIndex (2,3,5),true,(700407/1000000)⟩, ⟨areaIndex (0,5,8),true,(11657/125000)⟩,
   ⟨areaIndex (2,5,8),true,(122837/1000000)⟩, ⟨areaIndex (0,1,7),true,(16333/125000)⟩, ⟨areaIndex (4,5,7),false,(559743/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 24,[80, 57, 5, 4, 21],⟨areaIndex (0,3,4),true,(84381/500000)⟩⟩, .regular ⟨.polynomial 25,[21, 58, 6, 8, 22],⟨areaIndex (0,3,5),true,(307267/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 51, 15, 53, 13],⟨areaIndex (0,5,8),true,(46649/500000)⟩⟩, .regular ⟨.polynomial 27,[10, 52, 4, 56, 15],⟨areaIndex (2,5,8),true,(123973/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[73, 77, 4, 14, 71, 17, 44],⟨areaIndex (0,3,7),true,(78397/500000)⟩⟩, .regular ⟨.polynomial 29,[12, 11, 3, 75, 25, 72, 45],⟨areaIndex (0,2,3),true,(68637/200000)⟩⟩,
   .regular ⟨.polynomial 30,[26, 72, 7, 12, 19, 76, 46],⟨areaIndex (0,2,7),true,(103523/1000000)⟩⟩, .regular ⟨.polynomial 31,[6, 3, 63, 27, 83, 14, 28],⟨areaIndex (0,3,8),true,(155349/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[2, 59, 15, 84, 28, 64, 53],⟨areaIndex (2,4,8),true,(5691/40000)⟩⟩, .regular ⟨.polynomial 33,[16, 82, 7, 67, 29, 61, 56],⟨areaIndex (5,7,9),true,(68463/500000)⟩⟩,
   .regular ⟨.polynomial 34,[3, 5, 73],⟨areaIndex (0,2,3),true,(353317/1000000)⟩⟩, .regular ⟨.polynomial 13,[3, 8, 64],⟨areaIndex (0,3,5),true,(341647/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(341647/1000000)⟩, ⟨areaIndex (0,2,3),true,(353317/1000000)⟩, ⟨areaIndex (5,7,9),true,(68463/500000)⟩,
   ⟨areaIndex (2,4,8),true,(5691/40000)⟩, ⟨areaIndex (0,3,8),true,(155349/1000000)⟩, ⟨areaIndex (0,2,7),true,(103523/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(68637/200000)⟩, ⟨areaIndex (0,3,7),true,(78397/500000)⟩, ⟨areaIndex (2,5,8),true,(123973/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(46649/500000)⟩, ⟨areaIndex (0,3,5),true,(307267/1000000)⟩, ⟨areaIndex (0,3,4),true,(84381/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 35,[88, 9, 63],⟨areaIndex (0,4,5),true,(139649/500000)⟩⟩, .regular ⟨.polynomial 36,[4, 9, 64],⟨areaIndex (2,4,5),true,(22453/62500)⟩⟩,
   .regular ⟨.polynomial 15,[1],⟨areaIndex (0,2,5),true,(139649/500000)⟩⟩, .regular ⟨.polynomial 16,[22],⟨areaIndex (3,4,5),false,(299593/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[20],⟨areaIndex (2,4,5),false,(34317/50000)⟩⟩, .regular ⟨.polynomial 37,[3],⟨areaIndex (2,3,4),false,(40047/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[65, 81, 13, 11, 94, 9, 74],⟨areaIndex (4,7,8),true,(1273/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[65, 77, 92, 12, 18, 23, 74],⟨areaIndex (3,4,7),true,(68957/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[64, 71, 17, 96, 13, 80, 21],⟨areaIndex (2,7,8),true,(101297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[65, 72, 18, 97, 16, 1, 23],⟨areaIndex (3,7,8),true,(81713/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 2, 82, 85, 11, 102],⟨areaIndex (0,2,7),true,(52239/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[5, 3, 83, 86, 8, 11, 10],⟨areaIndex (0,5,7),true,(288347/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(288347/1000000)⟩, ⟨areaIndex (0,2,7),true,(52239/500000)⟩, ⟨areaIndex (3,7,8),true,(81713/500000)⟩,
   ⟨areaIndex (2,7,8),true,(101297/1000000)⟩, ⟨areaIndex (3,4,7),true,(68957/500000)⟩, ⟨areaIndex (4,7,8),true,(1273/12500)⟩,
   ⟨areaIndex (2,3,4),false,(40047/62500)⟩, ⟨areaIndex (2,4,5),false,(34317/50000)⟩, ⟨areaIndex (3,4,5),false,(299593/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(139649/500000)⟩, ⟨areaIndex (2,4,5),true,(22453/62500)⟩, ⟨areaIndex (0,4,5),true,(139649/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 4, 84, 87, 31, 10],⟨areaIndex (2,5,7),true,(769/5000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 5, 85, 88, 44, 82],⟨areaIndex (3,5,7),false,(126043/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 6, 86, 89, 9, 10],⟨areaIndex (4,5,7),false,(530591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[63, 17, 85, 2, 113, 111, 33],⟨areaIndex (0,1,7),true,(26873/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 77, 6, 81, 17, 13, 5],⟨areaIndex (0,2,8),true,(46633/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 78, 7, 82, 36, 4],⟨areaIndex (2,5,8),true,(63027/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[3, 79, 11, 81, 17, 6],⟨areaIndex (0,5,8),true,(49747/500000)⟩⟩, .regular ⟨.polynomial 17,[10, 80],⟨areaIndex (2,3,5),true,(701147/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[4, 105, 98],⟨areaIndex (0,1,9),true,(64073/200000)⟩⟩, .regular ⟨.polynomial 38,[10, 28, 96],⟨areaIndex (0,2,3),true,(11071/31250)⟩⟩,
   .regular ⟨.polynomial 39,[26, 3, 87],⟨areaIndex (0,3,5),true,(347843/1000000)⟩⟩, .regular ⟨.polynomial 19,[111, 4, 86],⟨areaIndex (0,4,5),true,(142747/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(142747/500000)⟩, ⟨areaIndex (0,3,5),true,(347843/1000000)⟩, ⟨areaIndex (0,2,3),true,(11071/31250)⟩,
   ⟨areaIndex (0,1,9),true,(64073/200000)⟩, ⟨areaIndex (2,3,5),true,(701147/1000000)⟩, ⟨areaIndex (0,5,8),true,(49747/500000)⟩,
   ⟨areaIndex (2,5,8),true,(63027/500000)⟩, ⟨areaIndex (0,2,8),true,(46633/250000)⟩, ⟨areaIndex (0,1,7),true,(26873/200000)⟩,
   ⟨areaIndex (4,5,7),false,(530591/1000000)⟩, ⟨areaIndex (3,5,7),false,(126043/200000)⟩, ⟨areaIndex (2,5,7),true,(769/5000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 20,[99, 96, 16],⟨areaIndex (2,3,4),true,(161957/500000)⟩⟩, .regular ⟨.polynomial 21,[28, 7, 88],⟨areaIndex (2,4,5),true,(361329/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[91, 16, 87],⟨areaIndex (3,5,7),true,(174713/500000)⟩⟩, .regular ⟨.polynomial 4,[7, 99, 102, 1, 21],⟨areaIndex (2,5,7),true,(154209/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[8, 95, 102, 97, 22],⟨areaIndex (3,5,9),true,(1801/15625)⟩⟩, .regular ⟨.polynomial 24,[121, 98, 5, 4, 24],⟨areaIndex (0,3,4),true,(461/2500)⟩⟩,
   .regular ⟨.polynomial 26,[6, 91, 18, 93, 15],⟨areaIndex (0,5,8),true,(5029/50000)⟩⟩, .regular ⟨.polynomial 27,[11, 92, 3, 96, 17],⟨areaIndex (2,5,8),true,(126223/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[113, 117, 3, 16, 111, 20, 84],⟨areaIndex (0,3,7),true,(159369/1000000)⟩⟩, .regular ⟨.polynomial 7,[8, 2, 102, 16, 13, 121, 28],⟨areaIndex (0,3,8),true,(167749/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[31, 112, 6, 13, 22, 116, 86],⟨areaIndex (0,2,7),true,(13357/125000)⟩⟩, .regular ⟨.polynomial 32,[13, 98, 15, 123, 32, 103, 92],⟨areaIndex (2,4,8),true,(143579/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(143579/1000000)⟩, ⟨areaIndex (0,2,7),true,(13357/125000)⟩, ⟨areaIndex (0,3,8),true,(167749/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(159369/1000000)⟩, ⟨areaIndex (2,5,8),true,(126223/1000000)⟩, ⟨areaIndex (0,5,8),true,(5029/50000)⟩,
   ⟨areaIndex (0,3,4),true,(461/2500)⟩, ⟨areaIndex (3,5,9),true,(1801/15625)⟩, ⟨areaIndex (2,5,7),true,(154209/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(174713/500000)⟩, ⟨areaIndex (2,4,5),true,(361329/1000000)⟩, ⟨areaIndex (2,3,4),true,(161957/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 33,[16, 121, 13, 106, 33, 100, 95],⟨areaIndex (5,7,9),true,(70677/500000)⟩⟩, .regular ⟨.polynomial 34,[2, 4, 112],⟨areaIndex (0,2,3),true,(14369/40000)⟩⟩,
   .regular ⟨.polynomial 13,[4, 7, 103],⟨areaIndex (0,3,5),true,(361329/1000000)⟩⟩, .regular ⟨.polynomial 35,[127, 8, 102],⟨areaIndex (0,4,5),true,(14329/50000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 8, 103],⟨areaIndex (2,4,5),true,(181401/500000)⟩⟩, .regular ⟨.polynomial 15,[1],⟨areaIndex (0,2,5),true,(14329/50000)⟩⟩,
   .regular ⟨.polynomial 16,[22],⟨areaIndex (3,4,5),false,(298853/1000000)⟩⟩, .regular ⟨.polynomial 37,[18],⟨areaIndex (2,4,5),false,(338043/500000)⟩⟩,
   .regular ⟨.polynomial 37,[3],⟨areaIndex (2,3,4),false,(318599/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[104, 120, 12, 10, 133, 9, 113],⟨areaIndex (4,7,8),true,(102223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[104, 116, 131, 11, 16, 21, 113],⟨areaIndex (3,4,7),true,(141837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[103, 110, 16, 135, 12, 119, 19],⟨areaIndex (2,7,8),true,(102533/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(102533/1000000)⟩, ⟨areaIndex (3,4,7),true,(141837/1000000)⟩, ⟨areaIndex (4,7,8),true,(102223/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(318599/500000)⟩, ⟨areaIndex (2,4,5),false,(338043/500000)⟩, ⟨areaIndex (3,4,5),false,(298853/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(14329/50000)⟩, ⟨areaIndex (2,4,5),true,(181401/500000)⟩, ⟨areaIndex (0,4,5),true,(14329/50000)⟩,
   ⟨areaIndex (0,3,5),true,(361329/1000000)⟩, ⟨areaIndex (0,2,3),true,(14369/40000)⟩, ⟨areaIndex (5,7,9),true,(70677/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[104, 111, 17, 136, 15, 1, 21],⟨areaIndex (3,7,8),true,(170427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[4, 2, 121, 124, 7, 10, 9],⟨areaIndex (0,5,7),true,(297489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 3, 122, 125, 30, 9],⟨areaIndex (2,5,7),true,(38821/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 4, 123, 126, 82, 120],⟨areaIndex (3,5,7),false,(628671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 5, 124, 127, 8, 9],⟨areaIndex (4,5,7),false,(522353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[101, 16, 123, 2, 151, 149, 32],⟨areaIndex (0,1,7),true,(4233/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 115, 5, 119, 16, 12, 19],⟨areaIndex (0,2,8),true,(19291/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 116, 6, 120, 35, 4],⟨areaIndex (2,5,8),true,(31673/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[3, 117, 10, 119, 16, 6],⟨areaIndex (0,5,8),true,(103987/1000000)⟩⟩, .regular ⟨.polynomial 17,[9, 118],⟨areaIndex (2,3,5),true,(702383/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[4, 143, 136],⟨areaIndex (0,1,9),true,(20091/62500)⟩⟩, .regular ⟨.polynomial 39,[25, 2, 124],⟨areaIndex (0,3,5),true,(5699/15625)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(5699/15625)⟩, ⟨areaIndex (0,1,9),true,(20091/62500)⟩, ⟨areaIndex (2,3,5),true,(702383/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(103987/1000000)⟩, ⟨areaIndex (2,5,8),true,(31673/250000)⟩, ⟨areaIndex (0,2,8),true,(19291/100000)⟩,
   ⟨areaIndex (0,1,7),true,(4233/31250)⟩, ⟨areaIndex (4,5,7),false,(522353/1000000)⟩, ⟨areaIndex (3,5,7),false,(628671/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(38821/250000)⟩, ⟨areaIndex (0,5,7),true,(297489/1000000)⟩, ⟨areaIndex (3,7,8),true,(170427/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 19,[148, 3, 123],⟨areaIndex (0,4,5),true,(289987/1000000)⟩⟩, .regular ⟨.polynomial 20,[136, 133, 14],⟨areaIndex (2,3,4),true,(327837/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[26, 6, 125],⟨areaIndex (2,4,5),true,(363271/1000000)⟩⟩, .regular ⟨.polynomial 22,[128, 14, 124],⟨areaIndex (3,5,7),true,(356427/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 136, 139, 1, 19],⟨areaIndex (2,5,7),true,(155533/1000000)⟩⟩, .regular ⟨.polynomial 23,[7, 132, 139, 134, 20],⟨areaIndex (3,5,9),true,(116087/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[158, 135, 5, 4, 22],⟨areaIndex (0,3,4),true,(23879/125000)⟩⟩, .regular ⟨.polynomial 26,[6, 128, 17, 130, 14],⟨areaIndex (0,5,8),true,(52297/500000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 129, 3, 133, 16],⟨areaIndex (2,5,8),true,(1983/15625)⟩⟩, .regular ⟨.polynomial 28,[150, 154, 3, 15, 148, 19, 121],⟨areaIndex (0,3,7),true,(40571/250000)⟩⟩,
   .regular ⟨.polynomial 7,[8, 2, 139, 15, 12, 158, 26],⟨areaIndex (0,3,8),true,(173871/1000000)⟩⟩, .regular ⟨.polynomial 30,[29, 149, 6, 12, 21, 153, 123],⟨areaIndex (0,2,7),true,(54537/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(54537/500000)⟩, ⟨areaIndex (0,3,8),true,(173871/1000000)⟩, ⟨areaIndex (0,3,7),true,(40571/250000)⟩,
   ⟨areaIndex (2,5,8),true,(1983/15625)⟩, ⟨areaIndex (0,5,8),true,(52297/500000)⟩, ⟨areaIndex (0,3,4),true,(23879/125000)⟩,
   ⟨areaIndex (3,5,9),true,(116087/1000000)⟩, ⟨areaIndex (2,5,7),true,(155533/1000000)⟩, ⟨areaIndex (3,5,7),true,(356427/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(363271/1000000)⟩, ⟨areaIndex (2,3,4),true,(327837/1000000)⟩, ⟨areaIndex (0,4,5),true,(289987/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 32,[34, 135, 14, 160, 30, 140, 129],⟨areaIndex (2,4,8),true,(36257/250000)⟩⟩, .regular ⟨.polynomial 33,[15, 158, 13, 143, 31, 137, 132],⟨areaIndex (5,7,9),true,(144059/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 4, 149],⟨areaIndex (0,2,3),true,(182179/500000)⟩⟩, .regular ⟨.polynomial 13,[4, 7, 140],⟨areaIndex (0,3,5),true,(74293/200000)⟩⟩,
   .regular ⟨.polynomial 35,[164, 8, 139],⟨areaIndex (0,4,5),true,(145297/500000)⟩⟩, .regular ⟨.polynomial 36,[4, 8, 140],⟨areaIndex (2,4,5),true,(18247/50000)⟩⟩,
   .regular ⟨.polynomial 15,[1],⟨areaIndex (0,2,5),true,(145297/500000)⟩⟩, .regular ⟨.polynomial 16,[21],⟨areaIndex (3,4,5),false,(297617/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[18],⟨areaIndex (2,4,5),false,(672163/1000000)⟩⟩, .regular ⟨.polynomial 37,[3],⟨areaIndex (2,3,4),false,(31753/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[141, 157, 12, 10, 170, 9, 150],⟨areaIndex (4,7,8),true,(102661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[141, 153, 168, 11, 16, 21, 150],⟨areaIndex (3,4,7),true,(143437/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(143437/1000000)⟩, ⟨areaIndex (4,7,8),true,(102661/1000000)⟩, ⟨areaIndex (2,3,4),false,(31753/50000)⟩,
   ⟨areaIndex (2,4,5),false,(672163/1000000)⟩, ⟨areaIndex (3,4,5),false,(297617/1000000)⟩, ⟨areaIndex (0,2,5),true,(145297/500000)⟩,
   ⟨areaIndex (2,4,5),true,(18247/50000)⟩, ⟨areaIndex (0,4,5),true,(145297/500000)⟩, ⟨areaIndex (0,3,5),true,(74293/200000)⟩,
   ⟨areaIndex (0,2,3),true,(182179/500000)⟩, ⟨areaIndex (5,7,9),true,(144059/1000000)⟩, ⟨areaIndex (2,4,8),true,(36257/250000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[140, 147, 16, 172, 12, 156, 19],⟨areaIndex (2,7,8),true,(102983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[141, 148, 17, 173, 15, 1, 21],⟨areaIndex (3,7,8),true,(2161/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[4, 2, 158, 161, 7, 10, 9],⟨areaIndex (0,5,7),true,(75609/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 3, 159, 162, 29, 9],⟨areaIndex (2,5,7),true,(156301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 4, 160, 163, 119, 157],⟨areaIndex (3,5,7),false,(313867/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 5, 161, 164, 8, 9],⟨areaIndex (4,5,7),false,(3243/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[138, 16, 160, 2, 188, 186, 31],⟨areaIndex (0,1,7),true,(135939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 152, 5, 156, 16, 12, 19],⟨areaIndex (0,2,8),true,(98443/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 153, 6, 157, 34, 4],⟨areaIndex (2,5,8),true,(25443/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[3, 154, 10, 156, 16, 6],⟨areaIndex (0,5,8),true,(10629/100000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 155],⟨areaIndex (2,3,5),true,(702833/1000000)⟩⟩, .regular ⟨.polynomial 18,[4, 180, 173],⟨areaIndex (0,1,9),true,(321939/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(321939/1000000)⟩, ⟨areaIndex (2,3,5),true,(702833/1000000)⟩, ⟨areaIndex (0,5,8),true,(10629/100000)⟩,
   ⟨areaIndex (2,5,8),true,(25443/200000)⟩, ⟨areaIndex (0,2,8),true,(98443/500000)⟩, ⟨areaIndex (0,1,7),true,(135939/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(3243/6250)⟩, ⟨areaIndex (3,5,7),false,(313867/500000)⟩, ⟨areaIndex (2,5,7),true,(156301/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(75609/250000)⟩, ⟨areaIndex (3,7,8),true,(2161/12500)⟩, ⟨areaIndex (2,7,8),true,(102983/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 39,[25, 2, 161],⟨areaIndex (0,3,5),true,(373161/1000000)⟩⟩, .regular ⟨.polynomial 19,[185, 3, 160],⟨areaIndex (0,4,5),true,(29229/100000)⟩⟩,
   .regular ⟨.polynomial 20,[173, 170, 14],⟨areaIndex (2,3,4),true,(329437/1000000)⟩⟩, .regular ⟨.polynomial 21,[26, 6, 162],⟨areaIndex (2,4,5),true,(365243/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[165, 14, 161],⟨areaIndex (3,5,7),true,(2243/6250)⟩⟩, .regular ⟨.polynomial 4,[6, 173, 176, 1, 19],⟨areaIndex (2,5,7),true,(39103/250000)⟩⟩,
   .regular ⟨.polynomial 23,[7, 169, 176, 171, 20],⟨areaIndex (3,5,9),true,(1821/15625)⟩⟩, .regular ⟨.polynomial 24,[195, 172, 5, 4, 22],⟨areaIndex (0,3,4),true,(96983/500000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 165, 17, 167, 14],⟨areaIndex (0,5,8),true,(53297/500000)⟩⟩, .regular ⟨.polynomial 27,[10, 166, 3, 170, 16],⟨areaIndex (2,5,8),true,(63649/500000)⟩⟩,
   .regular ⟨.polynomial 28,[187, 191, 3, 15, 185, 19, 158],⟨areaIndex (0,3,7),true,(163851/1000000)⟩⟩, .regular ⟨.polynomial 7,[8, 2, 176, 15, 12, 195, 26],⟨areaIndex (0,3,8),true,(176727/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(176727/1000000)⟩, ⟨areaIndex (0,3,7),true,(163851/1000000)⟩, ⟨areaIndex (2,5,8),true,(63649/500000)⟩,
   ⟨areaIndex (0,5,8),true,(53297/500000)⟩, ⟨areaIndex (0,3,4),true,(96983/500000)⟩, ⟨areaIndex (3,5,9),true,(1821/15625)⟩,
   ⟨areaIndex (2,5,7),true,(39103/250000)⟩, ⟨areaIndex (3,5,7),true,(2243/6250)⟩, ⟨areaIndex (2,4,5),true,(365243/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(329437/1000000)⟩, ⟨areaIndex (0,4,5),true,(29229/100000)⟩, ⟨areaIndex (0,3,5),true,(373161/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 30,[29, 186, 6, 12, 21, 190, 160],⟨areaIndex (0,2,7),true,(1379/12500)⟩⟩, .regular ⟨.polynomial 32,[34, 172, 14, 197, 30, 177, 166],⟨areaIndex (2,4,8),true,(146061/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[15, 195, 13, 180, 31, 174, 169],⟨areaIndex (5,7,9),true,(14543/100000)⟩⟩, .regular ⟨.polynomial 34,[2, 4, 186],⟨areaIndex (0,2,3),true,(367171/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[4, 7, 177],⟨areaIndex (0,3,5),true,(376321/1000000)⟩⟩, .regular ⟨.polynomial 35,[201, 8, 176],⟨areaIndex (0,4,5),true,(146297/500000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 8, 177],⟨areaIndex (2,4,5),true,(366359/1000000)⟩⟩, .regular ⟨.polynomial 15,[1],⟨areaIndex (0,2,5),true,(146297/500000)⟩⟩,
   .regular ⟨.polynomial 16,[21],⟨areaIndex (3,4,5),false,(297167/1000000)⟩⟩, .regular ⟨.polynomial 37,[18],⟨areaIndex (2,4,5),false,(670563/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[3],⟨areaIndex (2,3,4),false,(633641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[178, 194, 12, 10, 207, 9, 187],⟨areaIndex (4,7,8),true,(25737/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(25737/250000)⟩, ⟨areaIndex (2,3,4),false,(633641/1000000)⟩, ⟨areaIndex (2,4,5),false,(670563/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(297167/1000000)⟩, ⟨areaIndex (0,2,5),true,(146297/500000)⟩, ⟨areaIndex (2,4,5),true,(366359/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(146297/500000)⟩, ⟨areaIndex (0,3,5),true,(376321/1000000)⟩, ⟨areaIndex (0,2,3),true,(367171/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(14543/100000)⟩, ⟨areaIndex (2,4,8),true,(146061/1000000)⟩, ⟨areaIndex (0,2,7),true,(1379/12500)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[178, 190, 205, 11, 16, 21, 187],⟨areaIndex (3,4,7),true,(36031/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[177, 184, 16, 209, 12, 193, 19],⟨areaIndex (2,7,8),true,(103253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[178, 185, 17, 210, 15, 1, 21],⟨areaIndex (3,7,8),true,(173903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[4, 2, 195, 198, 7, 10, 9],⟨areaIndex (0,5,7),true,(152441/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 3, 196, 199, 29, 9],⟨areaIndex (2,5,7),true,(78463/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 4, 197, 200, 156, 194],⟨areaIndex (3,5,7),false,(627109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 5, 198, 201, 8, 9],⟨areaIndex (4,5,7),false,(517341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[175, 16, 197, 2, 225, 223, 31],⟨areaIndex (0,1,7),true,(68101/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 189, 5, 193, 16, 12, 19],⟨areaIndex (0,2,8),true,(198957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 190, 6, 194, 34, 4],⟨areaIndex (2,5,8),true,(127501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[3, 191, 10, 193, 16, 6],⟨areaIndex (0,5,8),true,(21481/200000)⟩⟩, .regular ⟨.polynomial 17,[9, 192],⟨areaIndex (2,3,5),true,(703103/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(703103/1000000)⟩, ⟨areaIndex (0,5,8),true,(21481/200000)⟩, ⟨areaIndex (2,5,8),true,(127501/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(198957/1000000)⟩, ⟨areaIndex (0,1,7),true,(68101/500000)⟩, ⟨areaIndex (4,5,7),false,(517341/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(627109/1000000)⟩, ⟨areaIndex (2,5,7),true,(78463/500000)⟩, ⟨areaIndex (0,5,7),true,(152441/500000)⟩,
   ⟨areaIndex (3,7,8),true,(173903/1000000)⟩, ⟨areaIndex (2,7,8),true,(103253/1000000)⟩, ⟨areaIndex (3,4,7),true,(36031/250000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 18,[4, 217, 210],⟨areaIndex (0,1,9),true,(161101/500000)⟩⟩, .regular ⟨.polynomial 39,[25, 2, 198],⟨areaIndex (0,3,5),true,(94283/250000)⟩⟩,
   .regular ⟨.polynomial 19,[222, 3, 197],⟨areaIndex (0,4,5),true,(58681/200000)⟩⟩, .regular ⟨.polynomial 20,[210, 207, 14],⟨areaIndex (2,3,4),true,(82531/250000)⟩⟩,
   .regular ⟨.polynomial 21,[26, 6, 199],⟨areaIndex (2,4,5),true,(183281/500000)⟩⟩, .regular ⟨.polynomial 22,[202, 14, 198],⟨areaIndex (3,5,7),true,(359903/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 210, 213, 1, 19],⟨areaIndex (2,5,7),true,(31399/200000)⟩⟩, .regular ⟨.polynomial 23,[7, 206, 213, 208, 20],⟨areaIndex (3,5,9),true,(29211/250000)⟩⟩,
   .regular ⟨.polynomial 24,[232, 209, 5, 4, 22],⟨areaIndex (0,3,4),true,(97639/500000)⟩⟩, .regular ⟨.polynomial 26,[6, 202, 17, 204, 14],⟨areaIndex (0,5,8),true,(107551/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 203, 3, 207, 16],⟨areaIndex (2,5,8),true,(1993/15625)⟩⟩, .regular ⟨.polynomial 28,[224, 228, 3, 15, 222, 19, 195],⟨areaIndex (0,3,7),true,(164639/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(164639/1000000)⟩, ⟨areaIndex (2,5,8),true,(1993/15625)⟩, ⟨areaIndex (0,5,8),true,(107551/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(97639/500000)⟩, ⟨areaIndex (3,5,9),true,(29211/250000)⟩, ⟨areaIndex (2,5,7),true,(31399/200000)⟩,
   ⟨areaIndex (3,5,7),true,(359903/1000000)⟩, ⟨areaIndex (2,4,5),true,(183281/500000)⟩, ⟨areaIndex (2,3,4),true,(82531/250000)⟩,
   ⟨areaIndex (0,4,5),true,(58681/200000)⟩, ⟨areaIndex (0,3,5),true,(94283/250000)⟩, ⟨areaIndex (0,1,9),true,(161101/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 7,[8, 2, 213, 15, 12, 232, 26],⟨areaIndex (0,3,8),true,(89027/500000)⟩⟩, .regular ⟨.polynomial 30,[29, 223, 6, 12, 21, 227, 197],⟨areaIndex (0,2,7),true,(6937/62500)⟩⟩,
   .regular ⟨.polynomial 32,[34, 209, 14, 234, 30, 214, 203],⟨areaIndex (2,4,8),true,(146607/1000000)⟩⟩, .regular ⟨.polynomial 33,[15, 232, 13, 217, 31, 211, 206],⟨areaIndex (5,7,9),true,(73047/500000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 4, 223],⟨areaIndex (0,2,3),true,(368631/1000000)⟩⟩, .regular ⟨.polynomial 13,[4, 7, 214],⟨areaIndex (0,3,5),true,(75721/200000)⟩⟩,
   .regular ⟨.polynomial 35,[238, 8, 213],⟨areaIndex (0,4,5),true,(293551/1000000)⟩⟩, .regular ⟨.polynomial 36,[4, 8, 214],⟨areaIndex (2,4,5),true,(367159/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[1],⟨areaIndex (0,2,5),true,(293551/1000000)⟩⟩, .regular ⟨.polynomial 16,[21],⟨areaIndex (3,4,5),false,(296897/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[18],⟨areaIndex (2,4,5),false,(167469/250000)⟩⟩, .regular ⟨.polynomial 37,[3],⟨areaIndex (2,3,4),false,(632841/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(632841/1000000)⟩, ⟨areaIndex (2,4,5),false,(167469/250000)⟩, ⟨areaIndex (3,4,5),false,(296897/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(293551/1000000)⟩, ⟨areaIndex (2,4,5),true,(367159/1000000)⟩, ⟨areaIndex (0,4,5),true,(293551/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(75721/200000)⟩, ⟨areaIndex (0,2,3),true,(368631/1000000)⟩, ⟨areaIndex (5,7,9),true,(73047/500000)⟩,
   ⟨areaIndex (2,4,8),true,(146607/1000000)⟩, ⟨areaIndex (0,2,7),true,(6937/62500)⟩, ⟨areaIndex (0,3,8),true,(89027/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[215, 231, 12, 10, 244, 9, 224],⟨areaIndex (4,7,8),true,(103099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[215, 227, 242, 11, 16, 21, 224],⟨areaIndex (3,4,7),true,(144427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[214, 221, 16, 246, 12, 230, 19],⟨areaIndex (2,7,8),true,(25853/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[215, 222, 17, 247, 15, 1, 21],⟨areaIndex (3,7,8),true,(174359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[4, 2, 232, 235, 7, 10, 9],⟨areaIndex (0,5,7),true,(6121/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 3, 233, 236, 29, 9],⟨areaIndex (2,5,7),true,(157281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 4, 234, 237, 193, 231],⟨areaIndex (3,5,7),false,(125351/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 5, 235, 238, 8, 9],⟨areaIndex (4,5,7),false,(258311/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[212, 16, 234, 2, 262, 260, 31],⟨areaIndex (0,1,7),true,(136349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 226, 5, 230, 16, 12, 19],⟨areaIndex (0,2,8),true,(25001/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 227, 6, 231, 34, 4],⟨areaIndex (2,5,8),true,(63833/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[3, 228, 10, 230, 16, 6],⟨areaIndex (0,5,8),true,(107937/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(107937/1000000)⟩, ⟨areaIndex (2,5,8),true,(63833/500000)⟩, ⟨areaIndex (0,2,8),true,(25001/125000)⟩,
   ⟨areaIndex (0,1,7),true,(136349/1000000)⟩, ⟨areaIndex (4,5,7),false,(258311/500000)⟩, ⟨areaIndex (3,5,7),false,(125351/200000)⟩,
   ⟨areaIndex (2,5,7),true,(157281/1000000)⟩, ⟨areaIndex (0,5,7),true,(6121/20000)⟩, ⟨areaIndex (3,7,8),true,(174359/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(25853/250000)⟩, ⟨areaIndex (3,4,7),true,(144427/1000000)⟩, ⟨areaIndex (4,7,8),true,(103099/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 17,[9, 229],⟨areaIndex (2,3,5),true,(351631/500000)⟩⟩, .regular ⟨.polynomial 18,[4, 254, 247],⟨areaIndex (0,1,9),true,(322349/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[25, 2, 235],⟨areaIndex (0,3,5),true,(378991/1000000)⟩⟩, .regular ⟨.polynomial 19,[259, 3, 234],⟨areaIndex (0,4,5),true,(293937/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[247, 244, 14],⟨areaIndex (2,3,4),true,(330427/1000000)⟩⟩, .regular ⟨.polynomial 21,[26, 6, 236],⟨areaIndex (2,4,5),true,(367273/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[239, 14, 235],⟨areaIndex (3,5,7),true,(360359/1000000)⟩⟩, .regular ⟨.polynomial 4,[6, 247, 250, 1, 19],⟨areaIndex (2,5,7),true,(157321/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[7, 243, 250, 245, 20],⟨areaIndex (3,5,9),true,(23403/200000)⟩⟩, .regular ⟨.polynomial 24,[269, 246, 5, 4, 22],⟨areaIndex (0,3,4),true,(195873/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 239, 17, 241, 14],⟨areaIndex (0,5,8),true,(54003/500000)⟩⟩, .regular ⟨.polynomial 27,[10, 240, 3, 244, 16],⟨areaIndex (2,5,8),true,(7981/62500)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(7981/62500)⟩, ⟨areaIndex (0,5,8),true,(54003/500000)⟩, ⟨areaIndex (0,3,4),true,(195873/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(23403/200000)⟩, ⟨areaIndex (2,5,7),true,(157321/1000000)⟩, ⟨areaIndex (3,5,7),true,(360359/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(367273/1000000)⟩, ⟨areaIndex (2,3,4),true,(330427/1000000)⟩, ⟨areaIndex (0,4,5),true,(293937/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(378991/1000000)⟩, ⟨areaIndex (0,1,9),true,(322349/1000000)⟩, ⟨areaIndex (2,3,5),true,(351631/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 28,[261, 265, 3, 15, 259, 19, 232],⟨areaIndex (0,3,7),true,(82511/500000)⟩⟩, .regular ⟨.polynomial 7,[8, 2, 250, 15, 12, 269, 26],⟨areaIndex (0,3,8),true,(89339/500000)⟩⟩,
   .regular ⟨.polynomial 30,[29, 260, 6, 12, 21, 264, 234],⟨areaIndex (0,2,7),true,(111333/1000000)⟩⟩, .regular ⟨.polynomial 32,[34, 246, 14, 271, 30, 251, 240],⟨areaIndex (2,4,8),true,(36721/250000)⟩⟩,
   .regular ⟨.polynomial 33,[15, 269, 13, 254, 31, 248, 243],⟨areaIndex (5,7,9),true,(146411/1000000)⟩⟩, .regular ⟨.polynomial 34,[2, 4, 260],⟨areaIndex (0,2,3),true,(73871/200000)⟩⟩,
   .regular ⟨.polynomial 13,[4, 7, 251],⟨areaIndex (0,3,5),true,(94921/250000)⟩⟩, .regular ⟨.polynomial 35,[275, 8, 250],⟨areaIndex (0,4,5),true,(147003/500000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 8, 251],⟨areaIndex (2,4,5),true,(18379/50000)⟩⟩, .regular ⟨.polynomial 15,[1],⟨areaIndex (0,2,5),true,(147003/500000)⟩⟩,
   .regular ⟨.polynomial 16,[21],⟨areaIndex (3,4,5),false,(148369/500000)⟩⟩, .regular ⟨.polynomial 37,[18],⟨areaIndex (2,4,5),false,(669573/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(669573/1000000)⟩, ⟨areaIndex (3,4,5),false,(148369/500000)⟩, ⟨areaIndex (0,2,5),true,(147003/500000)⟩,
   ⟨areaIndex (2,4,5),true,(18379/50000)⟩, ⟨areaIndex (0,4,5),true,(147003/500000)⟩, ⟨areaIndex (0,3,5),true,(94921/250000)⟩,
   ⟨areaIndex (0,2,3),true,(73871/200000)⟩, ⟨areaIndex (5,7,9),true,(146411/1000000)⟩, ⟨areaIndex (2,4,8),true,(36721/250000)⟩,
   ⟨areaIndex (0,2,7),true,(111333/1000000)⟩, ⟨areaIndex (0,3,8),true,(89339/500000)⟩, ⟨areaIndex (0,3,7),true,(82511/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 37,[3],⟨areaIndex (2,3,4),false,(31621/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[252, 268, 12, 10, 281, 9, 261],⟨areaIndex (4,7,8),true,(4127/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[252, 264, 279, 11, 16, 21, 261],⟨areaIndex (3,4,7),true,(144563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[251, 258, 16, 283, 12, 267, 19],⟨areaIndex (2,7,8),true,(103497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[252, 259, 17, 284, 15, 1, 21],⟨areaIndex (3,7,8),true,(174567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[4, 2, 269, 272, 7, 10, 9],⟨areaIndex (0,5,7),true,(61321/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 3, 270, 273, 29, 9],⟨areaIndex (2,5,7),true,(157471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 4, 271, 274, 230, 268],⟨areaIndex (3,5,7),false,(78321/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 5, 272, 275, 8, 9],⟨areaIndex (4,5,7),false,(516283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[249, 16, 271, 2, 299, 297, 31],⟨areaIndex (0,1,7),true,(136429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 263, 5, 267, 16, 12, 19],⟨areaIndex (0,2,8),true,(50131/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 264, 6, 268, 34, 4],⟨areaIndex (2,5,8),true,(31939/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(31939/250000)⟩, ⟨areaIndex (0,2,8),true,(50131/250000)⟩, ⟨areaIndex (0,1,7),true,(136429/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(516283/1000000)⟩, ⟨areaIndex (3,5,7),false,(78321/125000)⟩, ⟨areaIndex (2,5,7),true,(157471/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(61321/200000)⟩, ⟨areaIndex (3,7,8),true,(174567/1000000)⟩, ⟨areaIndex (2,7,8),true,(103497/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(144563/1000000)⟩, ⟨areaIndex (4,7,8),true,(4127/40000)⟩, ⟨areaIndex (2,3,4),false,(31621/50000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[3, 265, 10, 267, 16, 6],⟨areaIndex (0,5,8),true,(10819/100000)⟩⟩, .regular ⟨.polynomial 17,[9, 266],⟨areaIndex (2,3,5),true,(703347/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[4, 291, 284],⟨areaIndex (0,1,9),true,(322429/1000000)⟩⟩, .regular ⟨.polynomial 39,[25, 2, 272],⟨areaIndex (0,3,5),true,(94967/250000)⟩⟩,
   .regular ⟨.polynomial 19,[296, 3, 271],⟨areaIndex (0,4,5),true,(29419/100000)⟩⟩, .regular ⟨.polynomial 20,[284, 281, 14],⟨areaIndex (2,3,4),true,(330563/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[26, 6, 273],⟨areaIndex (2,4,5),true,(9191/25000)⟩⟩, .regular ⟨.polynomial 22,[276, 14, 272],⟨areaIndex (3,5,7),true,(360567/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 284, 287, 1, 19],⟨areaIndex (2,5,7),true,(157493/1000000)⟩⟩, .regular ⟨.polynomial 23,[7, 280, 287, 282, 20],⟨areaIndex (3,5,9),true,(58553/500000)⟩⟩,
   .regular ⟨.polynomial 24,[306, 283, 5, 4, 22],⟨areaIndex (0,3,4),true,(98073/500000)⟩⟩, .regular ⟨.polynomial 26,[6, 276, 17, 278, 14],⟨areaIndex (0,5,8),true,(108223/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(108223/1000000)⟩, ⟨areaIndex (0,3,4),true,(98073/500000)⟩, ⟨areaIndex (3,5,9),true,(58553/500000)⟩,
   ⟨areaIndex (2,5,7),true,(157493/1000000)⟩, ⟨areaIndex (3,5,7),true,(360567/1000000)⟩, ⟨areaIndex (2,4,5),true,(9191/25000)⟩,
   ⟨areaIndex (2,3,4),true,(330563/1000000)⟩, ⟨areaIndex (0,4,5),true,(29419/100000)⟩, ⟨areaIndex (0,3,5),true,(94967/250000)⟩,
   ⟨areaIndex (0,1,9),true,(322429/1000000)⟩, ⟨areaIndex (2,3,5),true,(703347/1000000)⟩, ⟨areaIndex (0,5,8),true,(10819/100000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 27,[10, 277, 3, 281, 16],⟨areaIndex (2,5,8),true,(31943/250000)⟩⟩, .regular ⟨.polynomial 28,[298, 302, 3, 15, 296, 19, 269],⟨areaIndex (0,3,7),true,(165207/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[8, 2, 287, 15, 12, 306, 26],⟨areaIndex (0,3,8),true,(178971/1000000)⟩⟩, .regular ⟨.polynomial 30,[29, 297, 6, 12, 21, 301, 271],⟨areaIndex (0,2,7),true,(55751/500000)⟩⟩,
   .regular ⟨.polynomial 32,[34, 283, 14, 308, 30, 288, 277],⟨areaIndex (2,4,8),true,(7351/50000)⟩⟩, .regular ⟨.polynomial 33,[15, 306, 13, 291, 31, 285, 280],⟨areaIndex (5,7,9),true,(73281/500000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 4, 297],⟨areaIndex (0,2,3),true,(369709/1000000)⟩⟩, .regular ⟨.polynomial 13,[4, 7, 288],⟨areaIndex (0,3,5),true,(190097/500000)⟩⟩,
   .regular ⟨.polynomial 35,[312, 8, 287],⟨areaIndex (0,4,5),true,(294223/1000000)⟩⟩, .regular ⟨.polynomial 36,[4, 8, 288],⟨areaIndex (2,4,5),true,(22987/62500)⟩⟩,
   .regular ⟨.polynomial 15,[1],⟨areaIndex (0,2,5),true,(294223/1000000)⟩⟩, .regular ⟨.polynomial 16,[21],⟨areaIndex (3,4,5),false,(296653/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(296653/1000000)⟩, ⟨areaIndex (0,2,5),true,(294223/1000000)⟩, ⟨areaIndex (2,4,5),true,(22987/62500)⟩,
   ⟨areaIndex (0,4,5),true,(294223/1000000)⟩, ⟨areaIndex (0,3,5),true,(190097/500000)⟩, ⟨areaIndex (0,2,3),true,(369709/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(73281/500000)⟩, ⟨areaIndex (2,4,8),true,(7351/50000)⟩, ⟨areaIndex (0,2,7),true,(55751/500000)⟩,
   ⟨areaIndex (0,3,8),true,(178971/1000000)⟩, ⟨areaIndex (0,3,7),true,(165207/1000000)⟩, ⟨areaIndex (2,5,8),true,(31943/250000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 37,[18],⟨areaIndex (2,4,5),false,(669437/1000000)⟩⟩, .regular ⟨.polynomial 37,[3],⟨areaIndex (2,3,4),false,(39513/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[289, 305, 12, 10, 318, 9, 298],⟨areaIndex (4,7,8),true,(25803/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[289, 301, 316, 11, 16, 21, 298],⟨areaIndex (3,4,7),true,(1157/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[288, 295, 16, 320, 12, 304, 19],⟨areaIndex (2,7,8),true,(5177/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[289, 296, 17, 321, 15, 1, 21],⟨areaIndex (3,7,8),true,(174663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[4, 2, 306, 309, 7, 10, 9],⟨areaIndex (0,5,7),true,(306869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 3, 307, 310, 29, 9],⟨areaIndex (2,5,7),true,(2462/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 4, 308, 311, 267, 305],⟨areaIndex (3,5,7),false,(313237/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 5, 309, 312, 8, 9],⟨areaIndex (4,5,7),false,(516123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[286, 16, 308, 2, 336, 334, 31],⟨areaIndex (0,1,7),true,(136471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 300, 5, 304, 16, 12, 19],⟨areaIndex (0,2,8),true,(25097/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(25097/125000)⟩, ⟨areaIndex (0,1,7),true,(136471/1000000)⟩, ⟨areaIndex (4,5,7),false,(516123/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(313237/500000)⟩, ⟨areaIndex (2,5,7),true,(2462/15625)⟩, ⟨areaIndex (0,5,7),true,(306869/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(174663/1000000)⟩, ⟨areaIndex (2,7,8),true,(5177/50000)⟩, ⟨areaIndex (3,4,7),true,(1157/8000)⟩,
   ⟨areaIndex (4,7,8),true,(25803/250000)⟩, ⟨areaIndex (2,3,4),false,(39513/62500)⟩, ⟨areaIndex (2,4,5),false,(669437/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 301, 6, 305, 34, 4],⟨areaIndex (2,5,8),true,(63901/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[3, 302, 10, 304, 16, 6],⟨areaIndex (0,5,8),true,(10831/100000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 303],⟨areaIndex (2,3,5),true,(70339/100000)⟩⟩, .regular ⟨.polynomial 18,[4, 328, 321],⟨areaIndex (0,1,9),true,(322471/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[25, 2, 309],⟨areaIndex (0,3,5),true,(380281/1000000)⟩⟩, .regular ⟨.polynomial 19,[333, 3, 308],⟨areaIndex (0,4,5),true,(29431/100000)⟩⟩,
   .regular ⟨.polynomial 20,[321, 318, 14],⟨areaIndex (2,3,4),true,(529/1600)⟩⟩, .regular ⟨.polynomial 21,[26, 6, 310],⟨areaIndex (2,4,5),true,(183911/500000)⟩⟩,
   .regular ⟨.polynomial 22,[313, 14, 309],⟨areaIndex (3,5,7),true,(360663/1000000)⟩⟩, .regular ⟨.polynomial 4,[6, 321, 324, 1, 19],⟨areaIndex (2,5,7),true,(157579/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[7, 317, 324, 319, 20],⟨areaIndex (3,5,9),true,(117151/1000000)⟩⟩, .regular ⟨.polynomial 24,[343, 320, 5, 4, 22],⟨areaIndex (0,3,4),true,(196273/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(196273/1000000)⟩, ⟨areaIndex (3,5,9),true,(117151/1000000)⟩, ⟨areaIndex (2,5,7),true,(157579/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(360663/1000000)⟩, ⟨areaIndex (2,4,5),true,(183911/500000)⟩, ⟨areaIndex (2,3,4),true,(529/1600)⟩,
   ⟨areaIndex (0,4,5),true,(29431/100000)⟩, ⟨areaIndex (0,3,5),true,(380281/1000000)⟩, ⟨areaIndex (0,1,9),true,(322471/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(70339/100000)⟩, ⟨areaIndex (0,5,8),true,(10831/100000)⟩, ⟨areaIndex (2,5,8),true,(63901/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 26,[6, 313, 17, 315, 14],⟨areaIndex (0,5,8),true,(54163/500000)⟩⟩, .regular ⟨.polynomial 27,[10, 314, 3, 318, 16],⟨areaIndex (2,5,8),true,(12781/100000)⟩⟩,
   .regular ⟨.polynomial 28,[335, 339, 3, 15, 333, 19, 306],⟨areaIndex (0,3,7),true,(10331/62500)⟩⟩, .regular ⟨.polynomial 7,[8, 2, 324, 15, 12, 343, 26],⟨areaIndex (0,3,8),true,(179109/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[29, 334, 6, 12, 21, 338, 308],⟨areaIndex (0,2,7),true,(22317/200000)⟩⟩, .regular ⟨.polynomial 32,[34, 320, 14, 345, 30, 325, 314],⟨areaIndex (2,4,8),true,(73543/500000)⟩⟩,
   .regular ⟨.polynomial 33,[15, 343, 13, 328, 31, 322, 317],⟨areaIndex (5,7,9),true,(146633/1000000)⟩⟩, .regular ⟨.polynomial 34,[2, 4, 334],⟨areaIndex (0,2,3),true,(369881/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[4, 7, 325],⟨areaIndex (0,3,5),true,(76087/200000)⟩⟩, .regular ⟨.polynomial 35,[349, 8, 324],⟨areaIndex (0,4,5),true,(147163/500000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 8, 325],⟨areaIndex (2,4,5),true,(45987/125000)⟩⟩, .regular ⟨.polynomial 15,[1],⟨areaIndex (0,2,5),true,(147163/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(147163/500000)⟩, ⟨areaIndex (2,4,5),true,(45987/125000)⟩, ⟨areaIndex (0,4,5),true,(147163/500000)⟩,
   ⟨areaIndex (0,3,5),true,(76087/200000)⟩, ⟨areaIndex (0,2,3),true,(369881/1000000)⟩, ⟨areaIndex (5,7,9),true,(146633/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(73543/500000)⟩, ⟨areaIndex (0,2,7),true,(22317/200000)⟩, ⟨areaIndex (0,3,8),true,(179109/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(10331/62500)⟩, ⟨areaIndex (2,5,8),true,(12781/100000)⟩, ⟨areaIndex (0,5,8),true,(54163/500000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 16,[21],⟨areaIndex (3,4,5),false,(29661/100000)⟩⟩, .regular ⟨.polynomial 37,[18],⟨areaIndex (2,4,5),false,(1071/1600)⟩⟩,
   .regular ⟨.polynomial 37,[3],⟨areaIndex (2,3,4),false,(79013/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[326, 342, 12, 10, 355, 9, 335],⟨areaIndex (4,7,8),true,(10323/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[326, 338, 353, 11, 16, 21, 335],⟨areaIndex (3,4,7),true,(144653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[325, 332, 16, 357, 12, 341, 19],⟨areaIndex (2,7,8),true,(103561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[326, 333, 17, 358, 15, 1, 21],⟨areaIndex (3,7,8),true,(43677/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[4, 2, 343, 346, 7, 10, 9],⟨areaIndex (0,5,7),true,(61399/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 3, 344, 347, 29, 9],⟨areaIndex (2,5,7),true,(31523/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 4, 345, 348, 304, 342],⟨areaIndex (3,5,7),false,(156607/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 5, 346, 349, 8, 9],⟨areaIndex (4,5,7),false,(32253/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[323, 16, 345, 2, 373, 371, 31],⟨areaIndex (0,1,7),true,(34123/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(34123/250000)⟩, ⟨areaIndex (4,5,7),false,(32253/62500)⟩, ⟨areaIndex (3,5,7),false,(156607/250000)⟩,
   ⟨areaIndex (2,5,7),true,(31523/200000)⟩, ⟨areaIndex (0,5,7),true,(61399/200000)⟩, ⟨areaIndex (3,7,8),true,(43677/250000)⟩,
   ⟨areaIndex (2,7,8),true,(103561/1000000)⟩, ⟨areaIndex (3,4,7),true,(144653/1000000)⟩, ⟨areaIndex (4,7,8),true,(10323/100000)⟩,
   ⟨areaIndex (2,3,4),false,(79013/125000)⟩, ⟨areaIndex (2,4,5),false,(1071/1600)⟩, ⟨areaIndex (3,4,5),false,(29661/100000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 337, 5, 341, 16, 12, 19],⟨areaIndex (0,2,8),true,(200897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 338, 6, 342, 34, 4],⟨areaIndex (2,5,8),true,(5113/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[3, 339, 10, 341, 16, 6],⟨areaIndex (0,5,8),true,(108367/1000000)⟩⟩, .regular ⟨.polynomial 17,[9, 340],⟨areaIndex (2,3,5),true,(703411/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[4, 365, 358],⟨areaIndex (0,1,9),true,(80623/250000)⟩⟩, .regular ⟨.polynomial 19,[369, 2, 344],⟨areaIndex (0,4,5),true,(294367/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[357, 354, 13],⟨areaIndex (2,3,4),true,(330653/1000000)⟩⟩, .regular ⟨.polynomial 21,[25, 5, 346],⟨areaIndex (2,4,5),true,(367911/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 356, 359, 0, 17],⟨areaIndex (2,5,7),true,(157621/1000000)⟩⟩, .regular ⟨.polynomial 23,[5, 352, 359, 354, 18],⟨areaIndex (3,5,9),true,(58587/500000)⟩⟩,
   .regular ⟨.polynomial 24,[378, 355, 4, 3, 20],⟨areaIndex (0,3,4),true,(196331/1000000)⟩⟩, .regular ⟨.polynomial 26,[5, 348, 15, 350, 12],⟨areaIndex (0,5,8),true,(54187/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(54187/500000)⟩, ⟨areaIndex (0,3,4),true,(196331/1000000)⟩, ⟨areaIndex (3,5,9),true,(58587/500000)⟩,
   ⟨areaIndex (2,5,7),true,(157621/1000000)⟩, ⟨areaIndex (2,4,5),true,(367911/1000000)⟩, ⟨areaIndex (2,3,4),true,(330653/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(294367/1000000)⟩, ⟨areaIndex (0,1,9),true,(80623/250000)⟩, ⟨areaIndex (2,3,5),true,(703411/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(108367/1000000)⟩, ⟨areaIndex (2,5,8),true,(5113/40000)⟩, ⟨areaIndex (0,2,8),true,(200897/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 27,[8, 349, 3, 353, 14],⟨areaIndex (2,5,8),true,(127829/1000000)⟩⟩, .regular ⟨.polynomial 28,[370, 374, 3, 13, 368, 17, 341],⟨areaIndex (0,3,7),true,(82669/500000)⟩⟩,
   .regular ⟨.polynomial 7,[7, 2, 359, 13, 10, 378, 24],⟨areaIndex (0,3,8),true,(89587/500000)⟩⟩, .regular ⟨.polynomial 30,[27, 369, 6, 10, 19, 373, 343],⟨areaIndex (0,2,7),true,(893/8000)⟩⟩,
   .regular ⟨.polynomial 32,[32, 355, 12, 380, 28, 360, 349],⟨areaIndex (2,4,8),true,(73559/500000)⟩⟩, .regular ⟨.polynomial 13,[2, 5, 358],⟨areaIndex (0,3,5),true,(95137/250000)⟩⟩,
   .regular ⟨.polynomial 35,[382, 6, 357],⟨areaIndex (0,4,5),true,(147187/500000)⟩⟩, .regular ⟨.polynomial 36,[2, 6, 358],⟨areaIndex (2,4,5),true,(367947/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[1],⟨areaIndex (0,2,5),true,(147187/500000)⟩⟩, .regular ⟨.polynomial 16,[17],⟨areaIndex (3,4,5),false,(296589/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[15],⟨areaIndex (2,4,5),false,(669347/1000000)⟩⟩, .regular ⟨.polynomial 37,[3],⟨areaIndex (2,3,4),false,(632053/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(632053/1000000)⟩, ⟨areaIndex (2,4,5),false,(669347/1000000)⟩, ⟨areaIndex (3,4,5),false,(296589/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(147187/500000)⟩, ⟨areaIndex (2,4,5),true,(367947/1000000)⟩, ⟨areaIndex (0,4,5),true,(147187/500000)⟩,
   ⟨areaIndex (0,3,5),true,(95137/250000)⟩, ⟨areaIndex (2,4,8),true,(73559/500000)⟩, ⟨areaIndex (0,2,7),true,(893/8000)⟩,
   ⟨areaIndex (0,3,8),true,(89587/500000)⟩, ⟨areaIndex (0,3,7),true,(82669/500000)⟩, ⟨areaIndex (2,5,8),true,(127829/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[359, 375, 10, 8, 388, 7, 368],⟨areaIndex (4,7,8),true,(51619/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[359, 371, 386, 9, 14, 18, 368],⟨areaIndex (3,4,7),true,(72333/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[2, 0, 374, 377, 5, 8, 7],⟨areaIndex (0,5,7),true,(307053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[3, 1, 375, 378, 4, 5],⟨areaIndex (4,5,7),false,(516013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[0, 365, 3, 367, 9, 1],⟨areaIndex (0,5,8),true,(108393/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(108393/1000000)⟩, ⟨areaIndex (4,5,7),false,(516013/1000000)⟩, ⟨areaIndex (0,5,7),true,(307053/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(72333/500000)⟩, ⟨areaIndex (4,7,8),true,(51619/500000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(80623/250000)⟩, ⟨areaIndex (0,3,5),true,(95137/250000)⟩,
   ⟨areaIndex (0,3,8),true,(89587/500000)⟩, ⟨areaIndex (0,4,5),true,(147187/500000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(108393/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(330653/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state29.contains) = true := by decide +kernel
  intro e he
  exact hb30 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmppmStage1
