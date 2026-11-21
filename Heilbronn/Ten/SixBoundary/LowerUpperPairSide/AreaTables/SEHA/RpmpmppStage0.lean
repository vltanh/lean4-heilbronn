module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rpmpmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmpmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(153/500)), ((21139/200000),(72207/125000)), ((25601/62500),(881577/1000000)), ((83193/200000),(907/1000)), ((334831/1000000),(190331/250000)), ((813863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((88603/200000),(907/1000)), ((8601/25000),(796953/1000000)), ((123501/1000000),(10861/20000)), ((18923/40000),(869817/1000000)), ((71/100),(1)), ((119863/1000000),(588689/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) true, Bracket.fact (2,4,7) false, Bracket.fact (4,7,9) true,
   Bracket.fact (5,7,9) true, Bracket.fact (1,3,7) true, Bracket.fact (0,3,8) true,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (1,4,7) false, Bracket.fact (5,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(476127680189/1000000000000)⟩, ⟨areaIndex (2,5,9),false,(51970027089/62500000000)⟩, ⟨areaIndex (2,4,9),false,(126881821373/200000000000)⟩,
   ⟨areaIndex (2,3,5),false,(60119107/62500000)⟩, ⟨areaIndex (2,3,4),false,(131642799/200000000)⟩, ⟨areaIndex (1,5,9),false,(191305296771/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,1,9),false,(58662124623/125000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,5,9),true,(137719673441/1000000000000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(334831/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(144927592977/1000000000000)⟩, ⟨areaIndex (0,2,5),true,(13001800663/62500000000)⟩, ⟨areaIndex (0,2,4),true,(38673179/100000000)⟩,
   ⟨areaIndex (0,2,3),true,(7535972401/31250000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,8,9) true false
      [((1),[10, 13]), ((-1),[5, 10]), ((-1),[11, 12]), ((1),[5, 12])] (476127680189/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (51970027089/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (126881821373/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (60119107/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (131642799/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (191305296771/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (58662124623/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (137719673441/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (334831/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (144927592977/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (13001800663/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (38673179/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (7535972401/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((-1),[(2,7,8)]), ((-1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,5,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,5,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,3,5,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨8,0,3,5,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨8,2,4,5,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨9,0,1,2,5⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨9,0,5,7,8⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 3 2 5 8 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 4 2 3 8 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 4 2 5 8 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 0 8 1 2 3 5

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 2 4 0 3 7 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 2 4 5 7 8 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 5 0 3 8 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 3 7 0 2 5 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 3 7 2 5 8 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 3 8 0 2 5 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 5 9 0 2 4 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 5 9 0 2 4 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 7 8 0 2 3 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 7 8 0 3 4 5

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 7 9 0 3 4 5

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 7 9 0 3 5 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 7 9 2 3 5 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (0,3,4,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,3,7,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (0,5,7,8)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (0,5,8,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,4,5,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (2,4,7,9)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (5,7,8,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def terms41 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms44 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation46 : Relation := .fan (0,3,8) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (0,5,7) 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨0,3,5,7,8⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   clause41_holds S hbox hs,
   clause42_holds S hbox hs,
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 12],⟨areaIndex (2,7,8),false,(231671/1000000)⟩⟩, .regular ⟨.polynomial 1,[11, 39, 37],⟨areaIndex (3,5,8),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 28, 15],⟨areaIndex (2,8,9),false,(459521/1000000)⟩⟩, .regular ⟨.polynomial 3,[51, 36, 50, 37, 10],⟨areaIndex (0,1,9),true,(23583/250000)⟩⟩,
   .regular ⟨.polynomial 3,[52, 37, 51, 38, 15],⟨areaIndex (1,2,5),true,(77979/500000)⟩⟩, .regular ⟨.polynomial 4,[0, 36, 39, 37, 6],⟨areaIndex (1,2,3),true,(47531/500000)⟩⟩,
   .regular ⟨.polynomial 5,[9, 3, 37, 32, 31],⟨areaIndex (2,3,8),false,(9757/15625)⟩⟩, .regular ⟨.polynomial 6,[52, 28, 46, 39, 17],⟨areaIndex (2,3,7),true,(98813/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[53, 26, 46, 39, 1],⟨areaIndex (0,3,9),true,(9331/62500)⟩⟩, .regular ⟨.polynomial 8,[41, 31, 40, 33, 13],⟨areaIndex (3,5,9),true,(27799/250000)⟩⟩,
   .regular ⟨.polynomial 9,[54, 26, 47, 38, 19],⟨areaIndex (2,4,8),true,(152073/1000000)⟩⟩, .regular ⟨.polynomial 10,[54, 24, 46, 37, 12],⟨areaIndex (0,5,8),true,(147419/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(147419/1000000)⟩, ⟨areaIndex (2,4,8),true,(152073/1000000)⟩, ⟨areaIndex (3,5,9),true,(27799/250000)⟩,
   ⟨areaIndex (0,3,9),true,(9331/62500)⟩, ⟨areaIndex (2,3,7),true,(98813/1000000)⟩, ⟨areaIndex (2,3,8),false,(9757/15625)⟩,
   ⟨areaIndex (1,2,3),true,(47531/500000)⟩, ⟨areaIndex (1,2,5),true,(77979/500000)⟩, ⟨areaIndex (0,1,9),true,(23583/250000)⟩,
   ⟨areaIndex (2,8,9),false,(459521/1000000)⟩, ⟨areaIndex (3,5,8),false,(508137/1000000)⟩, ⟨areaIndex (2,7,8),false,(231671/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[44, 25, 38, 2, 13],⟨areaIndex (3,5,8),true,(122647/500000)⟩⟩, .regular ⟨.polynomial 12,[5, 28, 40, 33, 12],⟨areaIndex (3,5,7),true,(30333/200000)⟩⟩,
   .regular ⟨.polynomial 13,[52, 27, 2, 32, 12],⟨areaIndex (0,8,9),true,(234131/1000000)⟩⟩, .regular ⟨.polynomial 14,[4, 28, 41, 31, 12],⟨areaIndex (4,5,8),true,(148797/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[12, 41, 51, 50, 21],⟨areaIndex (0,2,9),true,(135917/1000000)⟩⟩, .regular ⟨.polynomial 16,[52, 29, 2, 31, 17],⟨areaIndex (0,7,9),true,(181287/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[44, 9, 31, 63, 43, 56, 28],⟨areaIndex (2,8,9),true,(156107/500000)⟩⟩, .regular ⟨.polynomial 18,[37, 63, 0, 60, 50, 56, 12],⟨areaIndex (0,4,9),true,(65227/200000)⟩⟩,
   .regular ⟨.polynomial 19,[46, 0, 33, 64, 45, 57, 17],⟨areaIndex (0,4,5),true,(88253/200000)⟩⟩, .regular ⟨.polynomial 20,[15, 9, 53, 67, 16, 59, 27],⟨areaIndex (0,2,8),true,(1541/12500)⟩⟩,
   .regular ⟨.polynomial 21,[61, 11, 42, 66, 60, 51, 26],⟨areaIndex (0,7,8),true,(28887/250000)⟩⟩, .regular ⟨.polynomial 22,[35, 53, 36, 52, 37, 12, 25],⟨areaIndex (5,7,8),true,(28069/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(28069/250000)⟩, ⟨areaIndex (0,7,8),true,(28887/250000)⟩, ⟨areaIndex (0,2,8),true,(1541/12500)⟩,
   ⟨areaIndex (0,4,5),true,(88253/200000)⟩, ⟨areaIndex (0,4,9),true,(65227/200000)⟩, ⟨areaIndex (2,8,9),true,(156107/500000)⟩,
   ⟨areaIndex (0,7,9),true,(181287/1000000)⟩, ⟨areaIndex (0,2,9),true,(135917/1000000)⟩, ⟨areaIndex (4,5,8),true,(148797/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(234131/1000000)⟩, ⟨areaIndex (3,5,7),true,(30333/200000)⟩, ⟨areaIndex (3,5,8),true,(122647/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[62, 49, 42, 67, 15, 50, 27],⟨areaIndex (0,8,9),true,(276067/1000000)⟩⟩, .regular ⟨.polynomial 24,[68, 44, 50, 64, 8, 11, 33],⟨areaIndex (2,3,7),true,(59367/500000)⟩⟩,
   .regular ⟨.polynomial 25,[52, 45, 39, 0, 51, 46, 23],⟨areaIndex (3,5,7),true,(115683/500000)⟩⟩, .regular ⟨.polynomial 26,[70, 45, 52, 65, 10, 14, 35],⟨areaIndex (2,3,8),true,(323819/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[72, 42, 57, 63, 70, 45, 29],⟨areaIndex (0,4,7),true,(36219/250000)⟩⟩, .regular ⟨.polynomial 28,[73, 42, 66, 54, 7, 46, 37],⟨areaIndex (2,4,8),true,(107607/500000)⟩⟩,
   .regular ⟨.polynomial 29,[75, 42, 61, 7, 13, 50, 29],⟨areaIndex (0,3,9),true,(197751/1000000)⟩⟩, .regular ⟨.polynomial 30,[72, 7, 55, 8, 10, 51, 41],⟨areaIndex (4,7,8),true,(47213/500000)⟩⟩,
   .regular ⟨.polynomial 31,[73, 46, 56, 14, 11, 51, 42],⟨areaIndex (4,7,9),true,(47631/500000)⟩⟩, .regular ⟨.polynomial 32,[73, 45, 21, 52, 71, 47, 31],⟨areaIndex (0,7,9),true,(10253/50000)⟩⟩,
   .regular ⟨.polynomial 33,[66, 46, 60, 53, 6, 48, 32],⟨areaIndex (2,7,9),true,(203303/1000000)⟩⟩, .regular ⟨.polynomial 34,[74, 6, 58],⟨areaIndex (0,3,4),true,(82719/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(82719/250000)⟩, ⟨areaIndex (2,7,9),true,(203303/1000000)⟩, ⟨areaIndex (0,7,9),true,(10253/50000)⟩,
   ⟨areaIndex (4,7,9),true,(47631/500000)⟩, ⟨areaIndex (4,7,8),true,(47213/500000)⟩, ⟨areaIndex (0,3,9),true,(197751/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(107607/500000)⟩, ⟨areaIndex (0,4,7),true,(36219/250000)⟩, ⟨areaIndex (2,3,8),true,(323819/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(115683/500000)⟩, ⟨areaIndex (2,3,7),true,(59367/500000)⟩, ⟨areaIndex (0,8,9),true,(276067/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[75, 13, 56],⟨areaIndex (0,3,8),true,(75387/250000)⟩⟩, .regular ⟨.polynomial 36,[25, 14, 13],⟨areaIndex (0,5,7),true,(375243/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[26, 46, 51],⟨areaIndex (0,8,9),false,(226859/500000)⟩⟩, .regular ⟨.polynomial 37,[27, 14, 52],⟨areaIndex (0,5,9),true,(351243/500000)⟩⟩,
   .regular ⟨.polynomial 38,[10, 66, 24],⟨areaIndex (2,4,5),true,(457011/1000000)⟩⟩, .regular ⟨.polynomial 39,[70, 6, 8],⟨areaIndex (2,4,9),true,(78313/200000)⟩⟩,
   .regular ⟨.polynomial 40,[18, 56, 54],⟨areaIndex (5,8,9),true,(74569/250000)⟩⟩, .regular ⟨.polynomial 41,[2],⟨areaIndex (2,4,9),false,(542989/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[2],⟨areaIndex (2,4,5),false,(121687/200000)⟩⟩, .regular ⟨.polynomial 42,[70],⟨areaIndex (4,5,9),false,(153/500)⟩⟩,
   .support 43 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [27, 7] ⟨areaIndex (0,2,9),true,(173741/1000000)⟩, .regular ⟨.polynomial 44,[26],⟨areaIndex (0,2,5),true,(88253/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(88253/200000)⟩, ⟨areaIndex (0,2,9),true,(173741/1000000)⟩, ⟨areaIndex (4,5,9),false,(153/500)⟩,
   ⟨areaIndex (2,4,5),false,(121687/200000)⟩, ⟨areaIndex (2,4,9),false,(542989/1000000)⟩, ⟨areaIndex (5,8,9),true,(74569/250000)⟩,
   ⟨areaIndex (2,4,9),true,(78313/200000)⟩, ⟨areaIndex (2,4,5),true,(457011/1000000)⟩, ⟨areaIndex (0,5,9),true,(351243/500000)⟩,
   ⟨areaIndex (0,8,9),false,(226859/500000)⟩, ⟨areaIndex (0,5,7),true,(375243/1000000)⟩, ⟨areaIndex (0,3,8),true,(75387/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 45,[7],⟨areaIndex (2,3,4),false,(542989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[59, 22, 11, 88, 94, 81],⟨areaIndex (2,3,7),true,(34181/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, false⟩,[60, 37, 38, 13, 95, 2],⟨areaIndex (0,2,8),true,(7663/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[61, 38, 39, 14, 4, 82, 76],⟨areaIndex (2,8,9),true,(160707/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[60, 66, 18, 14, 16, 76, 74],⟨areaIndex (3,4,7),true,(23627/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,0,5, false⟩,[61, 10, 28, 41, 61],⟨areaIndex (0,5,8),false,(152897/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,5, false⟩,[62, 11, 29, 42, 33, 71],⟨areaIndex (4,5,8),true,(17261/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[6, 2, 84, 5, 4, 18, 92],⟨areaIndex (0,7,8),true,(30033/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, false⟩,[11, 1, 82, 26, 12, 10],⟨areaIndex (4,8,9),false,(188083/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,5,9, false⟩,[12, 2, 83, 27, 58, 74],⟨areaIndex (5,8,9),false,(6082/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,3, true⟩,[59, 15, 6, 84, 103, 68, 27],⟨areaIndex (0,3,8),false,(89341/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[60, 16, 7, 85, 11, 19],⟨areaIndex (0,5,8),true,(47371/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(47371/200000)⟩, ⟨areaIndex (0,3,8),false,(89341/250000)⟩, ⟨areaIndex (5,8,9),false,(6082/15625)⟩,
   ⟨areaIndex (4,8,9),false,(188083/500000)⟩, ⟨areaIndex (0,7,8),true,(30033/200000)⟩, ⟨areaIndex (4,5,8),true,(17261/100000)⟩,
   ⟨areaIndex (0,5,8),false,(152897/500000)⟩, ⟨areaIndex (3,4,7),true,(23627/200000)⟩, ⟨areaIndex (2,8,9),true,(160707/500000)⟩,
   ⟨areaIndex (0,2,8),true,(7663/40000)⟩, ⟨areaIndex (2,3,7),true,(34181/250000)⟩, ⟨areaIndex (2,3,4),false,(542989/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,0,9, true⟩,[61, 17, 8, 86, 13, 68],⟨areaIndex (0,8,9),false,(201831/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[62, 18, 9, 87, 20, 78],⟨areaIndex (4,5,8),true,(89669/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,5,8, false⟩,[5, 74, 29, 30, 0, 19],⟨areaIndex (5,7,8),true,(119211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,8,9), 7,0,5, false⟩,[5, 75, 77, 0, 9, 71],⟨areaIndex (0,5,7),false,(53263/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,8,9), 7,0,8, false⟩,[6, 76, 78, 1, 4, 3],⟨areaIndex (0,7,8),false,(30837/200000)⟩⟩, .regular ⟨.polynomial 46,[104, 9, 85],⟨areaIndex (0,3,8),true,(67233/200000)⟩⟩,
   .regular ⟨.polynomial 46,[7, 10, 86],⟨areaIndex (0,3,7),false,(114199/1000000)⟩⟩, .regular ⟨.polynomial 47,[7, 11, 4],⟨areaIndex (0,5,7),true,(506231/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[4, 12, 5],⟨areaIndex (0,5,8),false,(131627/500000)⟩⟩, .regular ⟨.polynomial 48,[79, 4, 2, 0, 1],⟨areaIndex (0,3,8),false,(163727/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(163727/500000)⟩, ⟨areaIndex (0,5,8),false,(131627/500000)⟩, ⟨areaIndex (0,5,7),true,(506231/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(114199/1000000)⟩, ⟨areaIndex (0,3,8),true,(67233/200000)⟩, ⟨areaIndex (0,7,8),false,(30837/200000)⟩,
   ⟨areaIndex (0,5,7),false,(53263/100000)⟩, ⟨areaIndex (5,7,8),true,(119211/1000000)⟩, ⟨areaIndex (4,5,8),true,(89669/500000)⟩,
   ⟨areaIndex (0,8,9),false,(201831/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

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
  exact false_of_endpoints (l := 4) (u := 0)
    (index := areaIndex (0,3,8)) (low := (67233/200000))
    (high := (163727/500000)) hb6
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmpmppStage0
