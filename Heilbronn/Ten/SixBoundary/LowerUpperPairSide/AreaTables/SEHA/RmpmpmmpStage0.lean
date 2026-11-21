module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmpmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((11673/62500),(294311/500000)), ((57179/500000),(294831/1000000)), ((93/250),(881577/1000000)), ((210017/500000),(907/1000)), ((57179/500000),(294831/1000000)), ((37809/62500),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((8241/15625),(876721/1000000)), ((270047/1000000),(23477/31250)), ((273591/1000000),(607791/1000000)), ((213731/500000),(742923/1000000)), ((71/100),(1)), ((121217/1000000),(65407/125000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false,
   Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(107787580511/250000000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,4,9),false,(47675795147/62500000000)⟩,
   ⟨areaIndex (2,3,9),false,(123367931/250000000)⟩, ⟨areaIndex (2,3,4),false,(430840647/500000000)⟩, ⟨areaIndex (1,4,9),false,(442821/500000)⟩,
   ⟨areaIndex (1,3,4),false,(442821/500000)⟩, ⟨areaIndex (0,4,9),false,(832558466881/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(785783/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(70538231/125000000)⟩, ⟨areaIndex (0,1,4),false,(294831/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(347/500)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(705169/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(55086562669/250000000000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,9),true,(113278813119/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(54014772757/500000000000)⟩, ⟨areaIndex (0,1,4),true,(57179/500000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,8,9) true false
      [((1),[10, 13]), ((-1),[10]), ((-1),[4, 13]), ((-1),[11, 12]), ((1),[4, 11]), ((1),[12])] (107787580511/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (47675795147/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (123367931/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (430840647/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (442821/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (442821/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (832558466881/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (785783/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (70538231/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (294831/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (705169/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (55086562669/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (113278813119/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (54014772757/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (57179/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,4,9)]), ((-1),[(2,7,8)]), ((-1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,1,3) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (4,8,9) 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,3,4,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,3,4,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,1,3,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨7,3,4,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨8,0,2,7,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨8,1,3,4,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨8,2,3,7,9⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨9,1,2,3,8⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨9,2,4,7,8⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 0 3 1 2 4 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 0 3 2 4 8 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 0 3 2 7 8 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 0 3 4 7 8 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 1 3 2 4 8 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 2 4 0 1 3 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 2 4 1 3 8 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 3 7 1 2 4 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 3 7 2 4 8 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 7 8 0 1 4 9

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 7 8 0 2 4 9

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (0,1,3,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (0,3,4,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,3,7,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (1,4,8,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (2,3,4,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,3,7,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (2,4,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (2,4,8,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (3,4,8,9)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (4,7,8,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def terms43 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation45 : Relation := .fan (0,3,4) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (0,3,9) 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (0,4,7) 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (1,3,8) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (1,4,9) 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (2,4,7) 8

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (2,4,9) 7

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .fan (3,8,9) 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨1,2,3,8,9⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨4,0,1,2,9⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨7,0,1,2,4⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨7,0,2,8,9⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨7,1,2,3,8⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨7,2,3,8,9⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨8,1,3,7,9⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨9,1,4,7,8⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 0 3 1 4 8 9

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 0 3 1 7 8 9

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 1 2 4 7 8 9

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 2 4 0 7 8 9

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 2 4 3 7 8 9

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 3 7 1 2 8 9

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 4 8 0 1 2 3

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 4 8 0 1 3 7

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 8 9 0 1 2 3

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 8 9 0 1 2 7

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (0,1,2,3)

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .affine (0,2,3,7)

def clause72 : Clause := [(relation72.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   clause43_holds S hbox hs,
   clause44_holds S hs,
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 11],⟨areaIndex (2,7,8),false,(162963/1000000)⟩⟩, .regular ⟨.polynomial 1,[38, 34, 27],⟨areaIndex (0,1,3),true,(294029/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 23, 20],⟨areaIndex (3,4,8),false,(244841/500000)⟩⟩, .regular ⟨.polynomial 3,[5, 21, 15],⟨areaIndex (2,8,9),false,(390813/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 17, 15],⟨areaIndex (4,7,8),false,(245151/1000000)⟩⟩, .regular ⟨.polynomial 5,[44, 22, 39, 33, 14],⟨areaIndex (1,2,4),true,(4709/31250)⟩⟩,
   .regular ⟨.polynomial 6,[41, 24, 40, 27, 10],⟨areaIndex (0,2,8),true,(101457/1000000)⟩⟩, .regular ⟨.polynomial 7,[1, 27, 35, 30, 9],⟨areaIndex (1,2,3),true,(51491/500000)⟩⟩,
   .regular ⟨.polynomial 8,[29, 25, 28, 26, 12],⟨areaIndex (2,8,9),true,(29343/125000)⟩⟩, .regular ⟨.polynomial 9,[39, 36, 19, 10, 14],⟨areaIndex (0,3,4),true,(64309/200000)⟩⟩,
   .regular ⟨.polynomial 10,[44, 22, 40, 28, 12],⟨areaIndex (0,4,8),true,(82601/500000)⟩⟩, .regular ⟨.polynomial 11,[5, 23, 35, 29, 13],⟨areaIndex (1,4,8),true,(34931/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(34931/250000)⟩, ⟨areaIndex (0,4,8),true,(82601/500000)⟩, ⟨areaIndex (0,3,4),true,(64309/200000)⟩,
   ⟨areaIndex (2,8,9),true,(29343/125000)⟩, ⟨areaIndex (1,2,3),true,(51491/500000)⟩, ⟨areaIndex (0,2,8),true,(101457/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(4709/31250)⟩, ⟨areaIndex (4,7,8),false,(245151/1000000)⟩, ⟨areaIndex (2,8,9),false,(390813/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(244841/500000)⟩, ⟨areaIndex (0,1,3),true,(294029/1000000)⟩, ⟨areaIndex (2,7,8),false,(162963/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[34, 26, 31, 28, 11],⟨areaIndex (3,4,7),true,(212293/1000000)⟩⟩, .regular ⟨.polynomial 13,[0, 24, 29, 26, 8],⟨areaIndex (3,7,9),true,(23163/200000)⟩⟩,
   .regular ⟨.polynomial 14,[7, 25, 43, 5, 13],⟨areaIndex (0,8,9),true,(191863/1000000)⟩⟩, .regular ⟨.polynomial 15,[40, 27, 3, 30, 12],⟨areaIndex (1,8,9),true,(238571/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[37, 28, 34, 31, 12],⟨areaIndex (3,4,8),true,(265569/1000000)⟩⟩, .regular ⟨.polynomial 17,[38, 28, 8, 33, 16],⟨areaIndex (3,8,9),true,(4581/15625)⟩⟩,
   .regular ⟨.polynomial 18,[54, 35, 48, 46, 23],⟨areaIndex (0,2,9),true,(80821/500000)⟩⟩, .regular ⟨.polynomial 19,[49, 30, 4, 32, 19],⟨areaIndex (0,7,9),true,(95541/500000)⟩⟩,
   .regular ⟨.polynomial 20,[48, 2, 4, 40, 16],⟨areaIndex (1,3,9),true,(126539/1000000)⟩⟩, .regular ⟨.polynomial 21,[38, 32, 12, 34, 21],⟨areaIndex (2,7,9),true,(200331/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 53, 39, 20, 50, 12, 27],⟨areaIndex (0,2,3),true,(7791/25000)⟩⟩, .regular ⟨.polynomial 23,[41, 54, 35, 0, 40, 55, 19],⟨areaIndex (0,3,4),true,(454019/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(454019/1000000)⟩, ⟨areaIndex (0,2,3),true,(7791/25000)⟩, ⟨areaIndex (2,7,9),true,(200331/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(126539/1000000)⟩, ⟨areaIndex (0,7,9),true,(95541/500000)⟩, ⟨areaIndex (0,2,9),true,(80821/500000)⟩,
   ⟨areaIndex (3,8,9),true,(4581/15625)⟩, ⟨areaIndex (3,4,8),true,(265569/1000000)⟩, ⟨areaIndex (1,8,9),true,(238571/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(191863/1000000)⟩, ⟨areaIndex (3,7,9),true,(23163/200000)⟩, ⟨areaIndex (3,4,7),true,(212293/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[35, 1, 15, 57, 2, 56, 23],⟨areaIndex (0,3,9),true,(53267/125000)⟩⟩, .regular ⟨.polynomial 25,[36, 1, 37, 58, 38, 57, 33],⟨areaIndex (4,7,8),true,(48881/500000)⟩⟩,
   .regular ⟨.polynomial 26,[44, 5, 38, 18, 43, 51, 32],⟨areaIndex (2,8,9),true,(264357/1000000)⟩⟩, .regular ⟨.polynomial 27,[25, 46, 53, 61, 60, 21, 31],⟨areaIndex (0,1,7),true,(135247/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[53, 45, 10, 22, 7, 46, 32],⟨areaIndex (1,8,9),true,(57927/200000)⟩⟩, .regular ⟨.polynomial 29,[23, 15, 46, 55, 57, 16, 34],⟨areaIndex (2,3,7),true,(114873/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[48, 16, 42, 0, 47, 46, 26],⟨areaIndex (3,4,7),true,(54943/200000)⟩⟩, .regular ⟨.polynomial 31,[69, 42, 55, 60, 67, 5, 38],⟨areaIndex (1,7,8),true,(51799/500000)⟩⟩,
   .regular ⟨.polynomial 32,[66, 43, 49, 61, 13, 6, 39],⟨areaIndex (2,7,8),true,(30279/250000)⟩⟩, .regular ⟨.polynomial 32,[40, 32, 67, 44, 50, 62, 7],⟨areaIndex (0,2,9),false,(259007/500000)⟩⟩,
   .regular ⟨.polynomial 33,[6, 67, 60],⟨areaIndex (0,1,3),true,(321247/1000000)⟩⟩, .regular ⟨.polynomial 34,[67, 24, 18],⟨areaIndex (0,3,4),true,(523771/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(523771/1000000)⟩, ⟨areaIndex (0,1,3),true,(321247/1000000)⟩, ⟨areaIndex (0,2,9),false,(259007/500000)⟩,
   ⟨areaIndex (2,7,8),true,(30279/250000)⟩, ⟨areaIndex (1,7,8),true,(51799/500000)⟩, ⟨areaIndex (3,4,7),true,(54943/200000)⟩,
   ⟨areaIndex (2,3,7),true,(114873/1000000)⟩, ⟨areaIndex (1,8,9),true,(57927/200000)⟩, ⟨areaIndex (0,1,7),true,(135247/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(264357/1000000)⟩, ⟨areaIndex (4,7,8),true,(48881/500000)⟩, ⟨areaIndex (0,3,9),true,(53267/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[62, 4, 52],⟨areaIndex (1,3,8),true,(144799/500000)⟩⟩, .regular ⟨.polynomial 36,[25, 8, 49],⟨areaIndex (1,4,9),true,(708359/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[42, 41, 55],⟨areaIndex (3,4,9),false,(330577/500000)⟩⟩, .regular ⟨.polynomial 38,[9, 6, 55],⟨areaIndex (2,3,8),true,(328989/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[58, 7, 14],⟨areaIndex (2,4,7),true,(155939/500000)⟩⟩, .regular ⟨.polynomial 40,[59, 43, 14],⟨areaIndex (4,8,9),false,(25341/62500)⟩⟩,
   .regular ⟨.polynomial 41,[25, 24, 0],⟨areaIndex (3,4,9),true,(153297/1000000)⟩⟩, .regular ⟨.polynomial 42,[17, 56, 54],⟨areaIndex (4,8,9),true,(141881/500000)⟩⟩,
   .regular ⟨.polynomial 43,[8],⟨areaIndex (0,1,3),false,(476229/1000000)⟩⟩, .regular ⟨.polynomial 43,[10],⟨areaIndex (0,3,4),false,(678753/1000000)⟩⟩,
   .support 44 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [21, 1] ⟨areaIndex (1,3,9),true,(2847/12500)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[2, 73, 80, 19, 57, 1],⟨areaIndex (0,4,7),false,(47123/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(47123/100000)⟩, ⟨areaIndex (1,3,9),true,(2847/12500)⟩, ⟨areaIndex (0,3,4),false,(678753/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(476229/1000000)⟩, ⟨areaIndex (4,8,9),true,(141881/500000)⟩, ⟨areaIndex (3,4,9),true,(153297/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(25341/62500)⟩, ⟨areaIndex (2,4,7),true,(155939/500000)⟩, ⟨areaIndex (2,3,8),true,(328989/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(330577/500000)⟩, ⟨areaIndex (1,4,9),true,(708359/1000000)⟩, ⟨areaIndex (1,3,8),true,(144799/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[3, 74, 81, 20, 86, 54],⟨areaIndex (1,4,7),false,(258703/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,9, true⟩,[4, 75, 82, 21, 24, 2],⟨areaIndex (3,7,9),true,(25539/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[2, 24, 79, 39, 80, 30],⟨areaIndex (0,8,9),true,(203953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,4, false⟩,[3, 25, 80, 40, 89, 2],⟨areaIndex (1,4,8),false,(284227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[59, 8, 1, 41, 91, 46, 80],⟨areaIndex (1,2,8),true,(107131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[59, 36, 41, 16, 81, 73, 70],⟨areaIndex (2,8,9),true,(144761/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[58, 23, 13, 24, 93, 19, 92],⟨areaIndex (0,1,7),true,(178459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,9, false⟩,[59, 38, 73, 15, 57, 12],⟨areaIndex (4,8,9),false,(186349/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[58, 12, 2, 74, 90, 86],⟨areaIndex (0,4,8),true,(83289/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[59, 13, 3, 75, 51, 19],⟨areaIndex (1,4,8),true,(8901/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[60, 14, 4, 76, 86, 63],⟨areaIndex (1,8,9),false,(206809/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,9, true⟩,[61, 15, 5, 77, 61],⟨areaIndex (2,8,9),false,(386051/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(386051/1000000)⟩, ⟨areaIndex (1,8,9),false,(206809/500000)⟩, ⟨areaIndex (1,4,8),true,(8901/62500)⟩,
   ⟨areaIndex (0,4,8),true,(83289/500000)⟩, ⟨areaIndex (4,8,9),false,(186349/500000)⟩, ⟨areaIndex (0,1,7),true,(178459/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(144761/500000)⟩, ⟨areaIndex (1,2,8),true,(107131/1000000)⟩, ⟨areaIndex (1,4,8),false,(284227/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(203953/1000000)⟩, ⟨areaIndex (3,7,9),true,(25539/200000)⟩, ⟨areaIndex (1,4,7),false,(258703/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,3,4, false⟩,[62, 16, 6, 78, 83, 17],⟨areaIndex (3,4,8),true,(276853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,3,9, false⟩,[63, 17, 7, 79, 64, 22],⟨areaIndex (3,8,9),false,(129543/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,8, true⟩,[0, 73, 12, 78, 25, 33],⟨areaIndex (1,7,8),true,(103959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,8, false⟩,[1, 74, 13, 79, 2, 19],⟨areaIndex (4,7,8),true,(100617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[8, 75, 77, 0, 94, 13],⟨areaIndex (0,7,9),true,(224067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[9, 76, 78, 1, 59, 12, 93],⟨areaIndex (1,2,7),true,(110921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,4, false⟩,[10, 77, 79, 2, 14, 71],⟨areaIndex (1,4,7),false,(20583/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,8, false⟩,[11, 78, 80, 3, 9, 8],⟨areaIndex (1,7,8),false,(171659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,9, false⟩,[12, 79, 81, 4, 85, 14],⟨areaIndex (2,7,9),true,(12271/50000)⟩⟩, .regular ⟨.polynomial 0,[36, 80],⟨areaIndex (2,4,9),true,(360483/500000)⟩⟩,
   .regular ⟨.polynomial 1,[15, 103, 96],⟨areaIndex (0,1,3),true,(364459/1000000)⟩⟩, .regular ⟨.polynomial 45,[103, 14, 10],⟨areaIndex (0,3,4),true,(536431/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(536431/1000000)⟩, ⟨areaIndex (0,1,3),true,(364459/1000000)⟩, ⟨areaIndex (2,4,9),true,(360483/500000)⟩,
   ⟨areaIndex (2,7,9),true,(12271/50000)⟩, ⟨areaIndex (1,7,8),false,(171659/1000000)⟩, ⟨areaIndex (1,4,7),false,(20583/40000)⟩,
   ⟨areaIndex (1,2,7),true,(110921/1000000)⟩, ⟨areaIndex (0,7,9),true,(224067/1000000)⟩, ⟨areaIndex (4,7,8),true,(100617/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(103959/1000000)⟩, ⟨areaIndex (3,8,9),false,(129543/250000)⟩, ⟨areaIndex (3,4,8),true,(276853/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[26, 104, 15],⟨areaIndex (3,4,8),false,(16767/40000)⟩⟩, .regular ⟨.polynomial 46,[106, 8, 23],⟨areaIndex (0,3,9),true,(222381/500000)⟩⟩,
   .regular ⟨.polynomial 47,[17, 103, 10],⟨areaIndex (0,4,7),true,(72039/200000)⟩⟩, .regular ⟨.polynomial 48,[101, 12, 91],⟨areaIndex (1,3,8),true,(289959/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[18, 47, 32],⟨areaIndex (1,4,9),true,(715813/1000000)⟩⟩, .regular ⟨.polynomial 50,[95, 44, 13],⟨areaIndex (2,4,7),true,(314733/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[80, 9, 91],⟨areaIndex (2,4,7),false,(424393/1000000)⟩⟩, .regular ⟨.polynomial 52,[95, 29, 90],⟨areaIndex (3,8,9),true,(62739/200000)⟩⟩,
   .regular ⟨.polynomial 4,[16, 93, 91],⟨areaIndex (4,8,9),true,(286617/1000000)⟩⟩, .regular ⟨.polynomial 53,[28, 34, 109, 5, 22],⟨areaIndex (1,2,3),true,(124187/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[121, 12, 116, 110, 48],⟨areaIndex (1,2,4),true,(33799/200000)⟩⟩, .regular ⟨.polynomial 54,[121, 13, 113, 0, 88],⟨areaIndex (0,2,4),true,(2819/12500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(2819/12500)⟩, ⟨areaIndex (1,2,4),true,(33799/200000)⟩, ⟨areaIndex (1,2,3),true,(124187/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(286617/1000000)⟩, ⟨areaIndex (3,8,9),true,(62739/200000)⟩, ⟨areaIndex (2,4,7),false,(424393/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(314733/1000000)⟩, ⟨areaIndex (1,4,9),true,(715813/1000000)⟩, ⟨areaIndex (1,3,8),true,(289959/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(72039/200000)⟩, ⟨areaIndex (0,3,9),true,(222381/500000)⟩, ⟨areaIndex (3,4,8),false,(16767/40000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 10,[0, 3, 114, 102, 86],⟨areaIndex (0,4,8),true,(84673/500000)⟩⟩, .regular ⟨.polynomial 11,[2, 4, 8, 103, 87],⟨areaIndex (1,4,8),true,(150767/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[31, 8, 11, 20, 19],⟨areaIndex (0,2,7),true,(37359/200000)⟩⟩, .regular ⟨.polynomial 56,[0, 98, 116, 18, 86],⟨areaIndex (0,7,9),true,(246657/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[22, 104, 114, 55, 20],⟨areaIndex (2,3,7),true,(125711/1000000)⟩⟩, .regular ⟨.polynomial 58,[0, 100, 20, 105, 88],⟨areaIndex (3,7,9),true,(211797/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[14, 9, 4, 10, 17],⟨areaIndex (1,8,9),true,(77773/250000)⟩⟩, .regular ⟨.polynomial 59,[15, 102, 0, 107, 23],⟨areaIndex (3,8,9),true,(5088/15625)⟩⟩,
   .regular ⟨.polynomial 16,[52, 11, 110, 0, 19],⟨areaIndex (2,8,9),true,(297197/1000000)⟩⟩, .regular ⟨.polynomial 16,[53, 12, 111, 1, 33],⟨areaIndex (3,4,8),true,(322697/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[54, 105, 1, 110, 93],⟨areaIndex (3,8,9),true,(44669/125000)⟩⟩, .regular ⟨.polynomial 60,[18, 106, 4, 108, 39],⟨areaIndex (1,7,9),true,(51249/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(51249/200000)⟩, ⟨areaIndex (3,8,9),true,(44669/125000)⟩, ⟨areaIndex (3,4,8),true,(322697/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(297197/1000000)⟩, ⟨areaIndex (3,8,9),true,(5088/15625)⟩, ⟨areaIndex (1,8,9),true,(77773/250000)⟩,
   ⟨areaIndex (3,7,9),true,(211797/1000000)⟩, ⟨areaIndex (2,3,7),true,(125711/1000000)⟩, ⟨areaIndex (0,7,9),true,(246657/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(37359/200000)⟩, ⟨areaIndex (1,4,8),true,(150767/1000000)⟩, ⟨areaIndex (0,4,8),true,(84673/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 22,[13, 22, 26, 25, 124, 24, 101],⟨areaIndex (0,2,3),true,(437889/1000000)⟩⟩, .regular ⟨.polynomial 61,[38, 51, 16, 26, 20, 129, 11],⟨areaIndex (0,3,9),false,(90963/125000)⟩⟩,
   .regular ⟨.polynomial 61,[12, 24, 17, 27, 21, 130, 52],⟨areaIndex (1,8,9),true,(350769/1000000)⟩⟩, .regular ⟨.polynomial 62,[110, 28, 0, 132, 3, 131, 31],⟨areaIndex (0,3,9),true,(131579/250000)⟩⟩,
   .regular ⟨.polynomial 23,[40, 54, 118, 0, 30, 132, 3],⟨areaIndex (4,8,9),false,(333501/1000000)⟩⟩, .regular ⟨.polynomial 23,[41, 55, 119, 1, 31, 133, 20],⟨areaIndex (0,2,3),false,(509517/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[120, 2, 21, 5, 32, 134, 56],⟨areaIndex (2,8,9),true,(88951/250000)⟩⟩, .regular ⟨.polynomial 23,[121, 3, 22, 6, 33, 135, 43],⟨areaIndex (0,3,4),true,(312787/500000)⟩⟩,
   .regular ⟨.polynomial 25,[115, 0, 23, 137, 117, 136, 6],⟨areaIndex (4,7,8),true,(64231/500000)⟩⟩, .regular ⟨.polynomial 63,[0, 133, 116, 22, 118, 52, 4],⟨areaIndex (1,2,7),true,(112823/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[135, 36, 117, 22, 18, 124, 27],⟨areaIndex (0,8,9),true,(261461/1000000)⟩⟩, .regular ⟨.polynomial 28,[31, 37, 12, 24, 60, 125, 48],⟨areaIndex (2,3,4),true,(175659/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(175659/250000)⟩, ⟨areaIndex (0,8,9),true,(261461/1000000)⟩, ⟨areaIndex (1,2,7),true,(112823/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(64231/500000)⟩, ⟨areaIndex (0,3,4),true,(312787/500000)⟩, ⟨areaIndex (2,8,9),true,(88951/250000)⟩,
   ⟨areaIndex (0,2,3),false,(509517/1000000)⟩, ⟨areaIndex (4,8,9),false,(333501/1000000)⟩, ⟨areaIndex (0,3,9),true,(131579/250000)⟩,
   ⟨areaIndex (1,8,9),true,(350769/1000000)⟩, ⟨areaIndex (0,3,9),false,(90963/125000)⟩, ⟨areaIndex (0,2,3),true,(437889/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 65,[124, 38, 119, 0, 18, 126, 29],⟨areaIndex (3,8,9),true,(2867/8000)⟩⟩, .regular ⟨.polynomial 66,[56, 19, 6, 135, 137, 125, 50],⟨areaIndex (2,3,7),true,(19471/125000)⟩⟩,
   .regular ⟨.polynomial 67,[149, 16, 28, 25, 39, 128, 8],⟨areaIndex (1,4,8),true,(166699/1000000)⟩⟩, .regular ⟨.polynomial 68,[40, 6, 137, 26, 144, 0, 38],⟨areaIndex (0,1,7),true,(186249/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[10, 53, 151, 3, 41, 9, 5],⟨areaIndex (1,2,3),false,(2853/15625)⟩⟩, .regular ⟨.polynomial 69,[11, 54, 152, 4, 31, 6, 10],⟨areaIndex (0,1,3),false,(203689/500000)⟩⟩,
   .regular ⟨.polynomial 70,[153, 125, 8, 7, 2, 11, 55],⟨areaIndex (0,2,7),true,(50489/200000)⟩⟩, .regular ⟨.polynomial 71,[154, 1, 2],⟨areaIndex (0,2,3),false,(49697/100000)⟩⟩,
   .regular ⟨.polynomial 72,[1, 149, 6],⟨areaIndex (0,2,3),true,(501213/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(501213/1000000)⟩, ⟨areaIndex (0,2,3),false,(49697/100000)⟩, ⟨areaIndex (0,2,7),true,(50489/200000)⟩,
   ⟨areaIndex (0,1,3),false,(203689/500000)⟩, ⟨areaIndex (1,2,3),false,(2853/15625)⟩, ⟨areaIndex (0,1,7),true,(186249/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(166699/1000000)⟩, ⟨areaIndex (2,3,7),true,(19471/125000)⟩, ⟨areaIndex (3,8,9),true,(2867/8000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (0,2,3)) (low := (501213/1000000))
    (high := (49697/100000)) hb10
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmmpStage0
