module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmpmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmmmStage0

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
   Bracket.fact (2,4,8) false, Bracket.fact (4,7,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false,
   Bracket.fact (5,7,9) false, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,4,9),false,(47675795147/62500000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (2,3,4),false,(430840647/500000000)⟩, ⟨areaIndex (1,3,5),false,(494682353/500000000)⟩, ⟨areaIndex (1,3,4),false,(442821/500000)⟩,
   ⟨areaIndex (0,1,4),false,(294831/1000000)⟩, ⟨areaIndex (0,1,3),false,(341244852059/500000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(57179/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,4,9),true,(415169/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(57179/500000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(705169/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,9),true,(74888376257/250000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(55086562669/250000000000)⟩, ⟨areaIndex (0,1,7),true,(54014772757/500000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(57179/500000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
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
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (494682353/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (294831/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (341244852059/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (57179/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (415169/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (57179/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (705169/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (74888376257/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (55086562669/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (57179/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,4) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,3,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 3 0 2 4 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 2 4 5 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 4 3 5 7 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 4 1 3 5 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 4 3 5 7 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 4 9 0 1 3 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 4 9 1 3 7 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 5 7 2 3 4 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,1,3,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,2,3,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,3,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,3,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,3,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (2,5,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def terms23 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (0,3,5) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,5,7) 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 0 3 2 4 7 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 1 3 0 2 4 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 4 8 1 2 3 5

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 5 7 0 2 4 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 7 8 2 3 4 5

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,4,7,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (1,4,7,8)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (2,3,7,8)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (2,4,7,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def terms39 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation40 : Relation := .fan (2,3,4) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 0 3 1 4 7 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 0 8 1 2 3 4

def clause43 : Clause := [(relation43.index facts false).getD []]

def terms44 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation45 : Relation := .fan (0,3,4) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 0 3 2 4 5 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 2 7 0 1 3 4

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 4 8 0 2 3 5

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (0,2,3) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def terms54 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation55 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (3,4,7,9)

def clause56 : Clause := [(relation56.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   clause23_holds S hbox hs,
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   clause44_holds S hs,
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   clause54_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[47, 44, 31],⟨areaIndex (0,1,3),true,(294029/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 32, 18],⟨areaIndex (1,4,7),false,(349821/500000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 27, 19],⟨areaIndex (2,4,7),false,(337841/500000)⟩⟩, .regular ⟨.polynomial 3,[5, 28, 19],⟨areaIndex (2,5,7),false,(194851/250000)⟩⟩,
   .regular ⟨.polynomial 4,[54, 46, 52, 50, 10],⟨areaIndex (0,2,5),true,(2471/25000)⟩⟩, .regular ⟨.polynomial 5,[55, 38, 54, 40, 12],⟨areaIndex (1,2,4),true,(111673/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[56, 38, 54, 41, 13],⟨areaIndex (1,2,5),true,(107241/1000000)⟩⟩, .regular ⟨.polynomial 7,[1, 30, 41, 33, 8],⟨areaIndex (1,2,3),true,(3929/40000)⟩⟩,
   .regular ⟨.polynomial 8,[53, 39, 52, 40, 15],⟨areaIndex (3,5,7),true,(66293/500000)⟩⟩, .regular ⟨.polynomial 9,[55, 40, 30, 8, 50, 1, 14],⟨areaIndex (0,2,7),true,(36677/250000)⟩⟩,
   .regular ⟨.polynomial 10,[32, 40, 22, 2, 30, 42, 15],⟨areaIndex (2,5,8),true,(7451/62500)⟩⟩, .regular ⟨.polynomial 11,[2, 39, 19, 44, 26, 40, 9],⟨areaIndex (3,5,8),true,(126559/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(126559/1000000)⟩, ⟨areaIndex (2,5,8),true,(7451/62500)⟩, ⟨areaIndex (0,2,7),true,(36677/250000)⟩,
   ⟨areaIndex (3,5,7),true,(66293/500000)⟩, ⟨areaIndex (1,2,3),true,(3929/40000)⟩, ⟨areaIndex (1,2,5),true,(107241/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(111673/1000000)⟩, ⟨areaIndex (0,2,5),true,(2471/25000)⟩, ⟨areaIndex (2,5,7),false,(194851/250000)⟩,
   ⟨areaIndex (2,4,7),false,(337841/500000)⟩, ⟨areaIndex (1,4,7),false,(349821/500000)⟩, ⟨areaIndex (0,1,3),true,(294029/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[44, 32, 0, 6, 42, 34, 15],⟨areaIndex (1,5,8),true,(128331/1000000)⟩⟩, .regular ⟨.polynomial 13,[4, 33, 21, 39, 28, 35, 10],⟨areaIndex (3,5,8),true,(12951/100000)⟩⟩,
   .regular ⟨.polynomial 14,[13, 24, 45, 53, 58, 41, 14],⟨areaIndex (0,1,7),true,(67589/500000)⟩⟩, .regular ⟨.polynomial 15,[46, 24, 30, 42, 45, 25, 15],⟨areaIndex (1,7,8),true,(21097/200000)⟩⟩,
   .regular ⟨.polynomial 16,[42, 24, 36, 7, 40, 29, 12],⟨areaIndex (3,4,8),true,(1649/12500)⟩⟩, .regular ⟨.polynomial 17,[2, 61, 48],⟨areaIndex (0,1,3),true,(160589/500000)⟩⟩,
   .regular ⟨.polynomial 18,[8, 62, 43],⟨areaIndex (0,2,3),true,(83177/250000)⟩⟩, .regular ⟨.polynomial 19,[62, 59, 2],⟨areaIndex (0,3,4),true,(1987/6250)⟩⟩,
   .regular ⟨.polynomial 20,[63, 57, 6],⟨areaIndex (0,3,5),true,(31551/100000)⟩⟩, .regular ⟨.polynomial 21,[52, 5, 36],⟨areaIndex (1,3,8),true,(58297/200000)⟩⟩,
   .regular ⟨.polynomial 22,[11, 41, 30],⟨areaIndex (2,5,7),true,(4769/15625)⟩⟩, .regular ⟨.polynomial 23,[3],⟨areaIndex (0,1,3),false,(4263/6250)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(4263/6250)⟩, ⟨areaIndex (2,5,7),true,(4769/15625)⟩, ⟨areaIndex (1,3,8),true,(58297/200000)⟩,
   ⟨areaIndex (0,3,5),true,(31551/100000)⟩, ⟨areaIndex (0,3,4),true,(1987/6250)⟩, ⟨areaIndex (0,2,3),true,(83177/250000)⟩,
   ⟨areaIndex (0,1,3),true,(160589/500000)⟩, ⟨areaIndex (3,4,8),true,(1649/12500)⟩, ⟨areaIndex (1,7,8),true,(21097/200000)⟩,
   ⟨areaIndex (0,1,7),true,(67589/500000)⟩, ⟨areaIndex (3,5,8),true,(12951/100000)⟩, ⟨areaIndex (1,5,8),true,(128331/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[6],⟨areaIndex (0,3,4),false,(339411/500000)⟩⟩, .regular ⟨.polynomial 24,[43],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 25,[52],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[3, 58, 71, 12, 75, 31],⟨areaIndex (1,5,7),false,(70689/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[4, 59, 72, 13, 74, 22, 31],⟨areaIndex (2,4,7),false,(116287/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[5, 60, 73, 14, 24, 22, 3],⟨areaIndex (2,5,7),false,(631567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[6, 61, 74, 15, 10, 63],⟨areaIndex (3,4,7),true,(27899/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[7, 62, 75, 16, 10, 63],⟨areaIndex (3,5,7),true,(34411/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[4, 40, 16, 19, 65, 50, 1],⟨areaIndex (3,4,8),true,(181979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[36, 0, 53, 57, 26, 65, 62],⟨areaIndex (1,5,8),true,(172873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[37, 1, 54, 58, 37],⟨areaIndex (2,3,8),false,(586703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[9, 3, 12, 60, 85, 17, 83],⟨areaIndex (0,1,7),true,(21223/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(21223/125000)⟩, ⟨areaIndex (2,3,8),false,(586703/1000000)⟩, ⟨areaIndex (1,5,8),true,(172873/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(181979/1000000)⟩, ⟨areaIndex (3,5,7),true,(34411/250000)⟩, ⟨areaIndex (3,4,7),true,(27899/200000)⟩,
   ⟨areaIndex (2,5,7),false,(631567/1000000)⟩, ⟨areaIndex (2,4,7),false,(116287/200000)⟩, ⟨areaIndex (1,5,7),false,(70689/100000)⟩,
   ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,3,4),false,(339411/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[1, 51, 55, 61, 58, 54, 48],⟨areaIndex (4,5,7),true,(19277/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[8, 48, 56, 57, 32, 79, 75],⟨areaIndex (0,5,8),true,(30921/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[8, 46, 57, 27, 64, 56, 7],⟨areaIndex (3,4,8),true,(7611/40000)⟩⟩, .regular ⟨.polynomial 0,[3, 83, 70],⟨areaIndex (0,1,3),true,(44473/125000)⟩⟩,
   .regular ⟨.polynomial 26,[83, 2, 26],⟨areaIndex (0,3,5),true,(173097/500000)⟩⟩, .regular ⟨.polynomial 27,[3, 77, 49],⟨areaIndex (0,5,7),true,(77421/250000)⟩⟩,
   .regular ⟨.polynomial 5,[92, 75, 91, 34, 18],⟨areaIndex (1,2,4),true,(14077/125000)⟩⟩, .regular ⟨.polynomial 6,[93, 75, 91, 35, 19],⟨areaIndex (1,2,5),true,(54009/500000)⟩⟩,
   .regular ⟨.polynomial 7,[1, 67, 78, 70, 45],⟨areaIndex (1,2,3),true,(4917/50000)⟩⟩, .regular ⟨.polynomial 8,[4, 76, 89, 77, 21],⟨areaIndex (3,5,7),true,(141827/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[92, 64, 88, 72, 21],⟨areaIndex (2,4,5),true,(125267/1000000)⟩⟩, .regular ⟨.polynomial 29,[93, 59, 89, 67, 20],⟨areaIndex (0,4,8),true,(1488/15625)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(1488/15625)⟩, ⟨areaIndex (2,4,5),true,(125267/1000000)⟩, ⟨areaIndex (3,5,7),true,(141827/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(4917/50000)⟩, ⟨areaIndex (1,2,5),true,(54009/500000)⟩, ⟨areaIndex (1,2,4),true,(14077/125000)⟩,
   ⟨areaIndex (0,5,7),true,(77421/250000)⟩, ⟨areaIndex (0,3,5),true,(173097/500000)⟩, ⟨areaIndex (0,1,3),true,(44473/125000)⟩,
   ⟨areaIndex (3,4,8),true,(7611/40000)⟩, ⟨areaIndex (0,5,8),true,(30921/250000)⟩, ⟨areaIndex (4,5,7),true,(19277/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[69, 91, 59, 29, 68, 92, 23],⟨areaIndex (2,7,8),true,(48273/500000)⟩⟩, .regular ⟨.polynomial 9,[95, 80, 70, 9, 90, 4, 54],⟨areaIndex (0,2,7),true,(83099/500000)⟩⟩,
   .regular ⟨.polynomial 31,[96, 28, 70, 10, 2, 5, 55],⟨areaIndex (0,2,8),true,(24091/200000)⟩⟩, .regular ⟨.polynomial 10,[4, 29, 63, 6, 71, 83, 56],⟨areaIndex (2,5,8),true,(12443/100000)⟩⟩,
   .regular ⟨.polynomial 13,[6, 72, 60, 78, 67, 5, 23],⟨areaIndex (3,5,8),true,(76863/500000)⟩⟩, .regular ⟨.polynomial 32,[8, 65, 85, 73, 9, 14, 27],⟨areaIndex (1,4,8),true,(103903/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[85, 63, 69, 81, 32, 64, 54],⟨areaIndex (1,7,8),true,(53579/500000)⟩⟩, .regular ⟨.polynomial 33,[101, 63, 75, 13, 4, 18, 25],⟨areaIndex (0,4,8),true,(96431/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[82, 64, 74, 7, 9, 71, 30],⟨areaIndex (4,7,8),true,(93903/1000000)⟩⟩, .regular ⟨.polynomial 18,[7, 101, 82],⟨areaIndex (0,2,3),true,(176099/500000)⟩⟩,
   .regular ⟨.polynomial 19,[101, 2, 19],⟨areaIndex (0,3,4),true,(189853/500000)⟩⟩, .regular ⟨.polynomial 20,[102, 21, 6],⟨areaIndex (0,3,5),true,(37041/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(37041/100000)⟩, ⟨areaIndex (0,3,4),true,(189853/500000)⟩, ⟨areaIndex (0,2,3),true,(176099/500000)⟩,
   ⟨areaIndex (4,7,8),true,(93903/1000000)⟩, ⟨areaIndex (0,4,8),true,(96431/1000000)⟩, ⟨areaIndex (1,7,8),true,(53579/500000)⟩,
   ⟨areaIndex (1,4,8),true,(103903/1000000)⟩, ⟨areaIndex (3,5,8),true,(76863/500000)⟩, ⟨areaIndex (2,5,8),true,(12443/100000)⟩,
   ⟨areaIndex (0,2,8),true,(24091/200000)⟩, ⟨areaIndex (0,2,7),true,(83099/500000)⟩, ⟨areaIndex (2,7,8),true,(48273/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 35,[4, 96, 3],⟨areaIndex (0,4,7),true,(141667/500000)⟩⟩, .regular ⟨.polynomial 21,[92, 6, 76],⟨areaIndex (1,3,8),true,(146579/500000)⟩⟩,
   .regular ⟨.polynomial 36,[8, 7, 5],⟨areaIndex (1,4,7),true,(76241/250000)⟩⟩, .regular ⟨.polynomial 37,[88, 14, 78],⟨areaIndex (2,3,8),true,(141273/500000)⟩⟩,
   .regular ⟨.polynomial 38,[84, 15, 7],⟨areaIndex (2,4,7),true,(283449/1000000)⟩⟩, .regular ⟨.polynomial 22,[13, 16, 73],⟨areaIndex (2,5,7),true,(39247/125000)⟩⟩,
   .regular ⟨.polynomial 23,[7],⟨areaIndex (0,1,3),false,(310147/500000)⟩⟩, .regular ⟨.polynomial 23,[27],⟨areaIndex (0,3,4),false,(80527/125000)⟩⟩,
   .support 39 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [26, 38] ⟨areaIndex (0,2,5),true,(23699/200000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[2, 100, 113, 33, 117, 73],⟨areaIndex (1,5,7),false,(678753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[3, 101, 114, 34, 116, 27, 73],⟨areaIndex (2,4,7),false,(553379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[4, 102, 115, 35, 2, 27, 45],⟨areaIndex (2,5,7),false,(601069/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(601069/1000000)⟩, ⟨areaIndex (2,4,7),false,(553379/1000000)⟩, ⟨areaIndex (1,5,7),false,(678753/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(23699/200000)⟩, ⟨areaIndex (0,3,4),false,(80527/125000)⟩, ⟨areaIndex (0,1,3),false,(310147/500000)⟩,
   ⟨areaIndex (2,5,7),true,(39247/125000)⟩, ⟨areaIndex (2,4,7),true,(283449/1000000)⟩, ⟨areaIndex (2,3,8),true,(141273/500000)⟩,
   ⟨areaIndex (1,4,7),true,(76241/250000)⟩, ⟨areaIndex (1,3,8),true,(146579/500000)⟩, ⟨areaIndex (0,4,7),true,(141667/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[5, 103, 116, 36, 13, 105],⟨areaIndex (3,4,7),true,(81327/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 104, 117, 37, 13, 105],⟨areaIndex (3,5,7),true,(31917/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[4, 82, 19, 40, 107, 92, 1],⟨areaIndex (3,4,8),true,(194617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[78, 0, 95, 11, 78],⟨areaIndex (2,3,8),false,(114813/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[50, 2, 10, 101, 126, 36, 124],⟨areaIndex (0,1,7),true,(183967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[51, 24, 25, 13, 127, 37, 125],⟨areaIndex (0,1,8),true,(2581/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[2, 93, 29, 103, 31, 96, 90],⟨areaIndex (4,5,7),true,(98227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[8, 22, 30, 99, 10, 121, 37],⟨areaIndex (0,5,8),true,(133741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[8, 88, 31, 28, 106, 98, 7],⟨areaIndex (3,4,8),true,(25051/125000)⟩⟩, .regular ⟨.polynomial 0,[4, 125, 112],⟨areaIndex (0,1,3),true,(369967/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[125, 2, 29],⟨areaIndex (0,3,5),true,(380467/1000000)⟩⟩, .regular ⟨.polynomial 27,[3, 119, 91],⟨areaIndex (0,5,7),true,(319741/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(319741/1000000)⟩, ⟨areaIndex (0,3,5),true,(380467/1000000)⟩, ⟨areaIndex (0,1,3),true,(369967/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(25051/125000)⟩, ⟨areaIndex (0,5,8),true,(133741/1000000)⟩, ⟨areaIndex (4,5,7),true,(98227/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(2581/20000)⟩, ⟨areaIndex (0,1,7),true,(183967/1000000)⟩, ⟨areaIndex (2,3,8),false,(114813/200000)⟩,
   ⟨areaIndex (3,4,8),true,(194617/1000000)⟩, ⟨areaIndex (3,5,7),true,(31917/200000)⟩, ⟨areaIndex (3,4,7),true,(81327/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 40,[87, 104, 3],⟨areaIndex (2,3,8),false,(284137/500000)⟩⟩, .regular ⟨.polynomial 5,[135, 118, 134, 40, 18],⟨areaIndex (1,2,4),true,(24771/200000)⟩⟩,
   .regular ⟨.polynomial 6,[136, 118, 134, 41, 19],⟨areaIndex (1,2,5),true,(59397/500000)⟩⟩, .regular ⟨.polynomial 7,[1, 110, 121, 113, 88],⟨areaIndex (1,2,3),true,(9971/100000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 119, 132, 120, 21],⟨areaIndex (3,5,7),true,(161093/1000000)⟩⟩, .regular ⟨.polynomial 28,[135, 107, 131, 115, 21],⟨areaIndex (2,4,5),true,(32999/250000)⟩⟩,
   .regular ⟨.polynomial 41,[4, 9, 123, 110, 93],⟨areaIndex (1,4,8),true,(104913/1000000)⟩⟩, .regular ⟨.polynomial 42,[28, 134, 34, 9, 0, 135, 23],⟨areaIndex (1,7,8),true,(56549/500000)⟩⟩,
   .regular ⟨.polynomial 30,[27, 135, 35, 34, 112, 136, 24],⟨areaIndex (2,7,8),true,(52841/500000)⟩⟩, .regular ⟨.polynomial 43,[5, 37, 119, 15, 7, 136, 98],⟨areaIndex (0,2,8),true,(124987/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[140, 125, 29, 12, 33, 6, 99],⟨areaIndex (0,2,7),true,(34689/200000)⟩⟩, .regular ⟨.polynomial 10,[5, 33, 107, 7, 115, 127, 100],⟨areaIndex (2,5,8),true,(63519/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(63519/500000)⟩, ⟨areaIndex (0,2,7),true,(34689/200000)⟩, ⟨areaIndex (0,2,8),true,(124987/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(52841/500000)⟩, ⟨areaIndex (1,7,8),true,(56549/500000)⟩, ⟨areaIndex (1,4,8),true,(104913/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(32999/250000)⟩, ⟨areaIndex (3,5,7),true,(161093/1000000)⟩, ⟨areaIndex (1,2,3),true,(9971/100000)⟩,
   ⟨areaIndex (1,2,5),true,(59397/500000)⟩, ⟨areaIndex (1,2,4),true,(24771/200000)⟩, ⟨areaIndex (2,3,8),false,(284137/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 13,[7, 116, 104, 122, 111, 6, 25],⟨areaIndex (3,5,8),true,(2592/15625)⟩⟩, .regular ⟨.polynomial 32,[9, 109, 129, 117, 10, 16, 71],⟨areaIndex (1,4,8),true,(6727/62500)⟩⟩,
   .regular ⟨.polynomial 33,[144, 106, 118, 14, 4, 19, 26],⟨areaIndex (0,4,8),true,(10399/100000)⟩⟩, .regular ⟨.polynomial 34,[125, 107, 117, 6, 9, 114, 73],⟨areaIndex (4,7,8),true,(9553/100000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 144, 125],⟨areaIndex (0,2,3),true,(71889/200000)⟩⟩, .regular ⟨.polynomial 19,[144, 2, 20],⟨areaIndex (0,3,4),true,(198699/500000)⟩⟩,
   .regular ⟨.polynomial 20,[145, 22, 5],⟨areaIndex (0,3,5),true,(392629/1000000)⟩⟩, .regular ⟨.polynomial 36,[5, 11, 3],⟨areaIndex (1,4,7),true,(15813/50000)⟩⟩,
   .regular ⟨.polynomial 37,[129, 11, 119],⟨areaIndex (2,3,8),true,(145841/500000)⟩⟩, .regular ⟨.polynomial 38,[125, 12, 5],⟨areaIndex (2,4,7),true,(73553/250000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 13, 114],⟨areaIndex (2,5,7),true,(8143/25000)⟩⟩, .regular ⟨.polynomial 23,[5],⟨areaIndex (0,1,3),false,(301301/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(301301/500000)⟩, ⟨areaIndex (2,5,7),true,(8143/25000)⟩, ⟨areaIndex (2,4,7),true,(73553/250000)⟩,
   ⟨areaIndex (2,3,8),true,(145841/500000)⟩, ⟨areaIndex (1,4,7),true,(15813/50000)⟩, ⟨areaIndex (0,3,5),true,(392629/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(198699/500000)⟩, ⟨areaIndex (0,2,3),true,(71889/200000)⟩, ⟨areaIndex (4,7,8),true,(9553/100000)⟩,
   ⟨areaIndex (0,4,8),true,(10399/100000)⟩, ⟨areaIndex (1,4,8),true,(6727/62500)⟩, ⟨areaIndex (3,5,8),true,(2592/15625)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 23,[26],⟨areaIndex (0,3,4),false,(630033/1000000)⟩⟩, .support 39 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [25, 37] ⟨areaIndex (0,2,5),true,(211/1600)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[2, 141, 154, 33, 156, 24, 113],⟨areaIndex (2,4,7),false,(542593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[3, 142, 155, 34, 1, 24, 85],⟨areaIndex (2,5,7),false,(588359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[4, 143, 156, 35, 10, 145],⟨areaIndex (3,4,7),true,(170159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[5, 144, 157, 36, 10, 145],⟨areaIndex (3,5,7),true,(1677/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[88, 0, 7, 139, 164, 32, 162],⟨areaIndex (0,1,7),true,(192463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[89, 18, 19, 10, 165, 33, 163],⟨areaIndex (0,1,8),true,(131793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[31, 131, 23, 141, 26, 134, 128],⟨areaIndex (4,5,7),true,(99381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[6, 17, 24, 137, 7, 159, 33],⟨areaIndex (0,5,8),true,(138707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[6, 126, 25, 22, 144, 136, 5],⟨areaIndex (3,4,8),true,(102329/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[119, 129, 133, 6, 31, 33, 153],⟨areaIndex (1,2,7),true,(98033/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(98033/1000000)⟩, ⟨areaIndex (3,4,8),true,(102329/500000)⟩, ⟨areaIndex (0,5,8),true,(138707/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(99381/1000000)⟩, ⟨areaIndex (0,1,8),true,(131793/1000000)⟩, ⟨areaIndex (0,1,7),true,(192463/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(1677/10000)⟩, ⟨areaIndex (3,4,7),true,(170159/1000000)⟩, ⟨areaIndex (2,5,7),false,(588359/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(542593/1000000)⟩, ⟨areaIndex (0,2,5),true,(211/1600)⟩, ⟨areaIndex (0,3,4),false,(630033/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 44,[135, 20],⟨areaIndex (2,3,4),true,(34769/50000)⟩⟩, .regular ⟨.polynomial 0,[6, 165, 152],⟨areaIndex (0,1,3),true,(378463/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[165, 23, 3],⟨areaIndex (0,3,4),true,(25103/62500)⟩⟩, .regular ⟨.polynomial 26,[166, 5, 26],⟨areaIndex (0,3,5),true,(79519/200000)⟩⟩,
   .regular ⟨.polynomial 27,[6, 160, 132],⟨areaIndex (0,5,7),true,(324707/1000000)⟩⟩, .regular ⟨.polynomial 5,[175, 158, 174, 37, 17],⟨areaIndex (1,2,4),true,(127751/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[176, 158, 174, 38, 18],⟨areaIndex (1,2,5),true,(122493/1000000)⟩⟩, .regular ⟨.polynomial 7,[1, 150, 161, 6, 128],⟨areaIndex (1,2,3),true,(100353/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 159, 172, 160, 20],⟨areaIndex (3,5,7),true,(84233/500000)⟩⟩, .regular ⟨.polynomial 28,[175, 147, 171, 8, 20],⟨areaIndex (2,4,5),true,(135171/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[26, 173, 30, 8, 32, 174, 21],⟨areaIndex (1,7,8),true,(29989/250000)⟩⟩, .regular ⟨.polynomial 46,[1, 174, 143, 30, 151, 7, 22],⟨areaIndex (2,5,8),true,(1317/10000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(1317/10000)⟩, ⟨areaIndex (1,7,8),true,(29989/250000)⟩, ⟨areaIndex (2,4,5),true,(135171/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(84233/500000)⟩, ⟨areaIndex (1,2,3),true,(100353/1000000)⟩, ⟨areaIndex (1,2,5),true,(122493/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(127751/1000000)⟩, ⟨areaIndex (0,5,7),true,(324707/1000000)⟩, ⟨areaIndex (0,3,5),true,(79519/200000)⟩,
   ⟨areaIndex (0,3,4),true,(25103/62500)⟩, ⟨areaIndex (0,1,3),true,(378463/1000000)⟩, ⟨areaIndex (2,3,4),true,(34769/50000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 30,[26, 175, 32, 31, 152, 176, 23],⟨areaIndex (2,7,8),true,(55829/500000)⟩⟩, .regular ⟨.polynomial 43,[5, 34, 12, 17, 7, 176, 138],⟨areaIndex (0,2,8),true,(64339/500000)⟩⟩,
   .regular ⟨.polynomial 13,[5, 154, 142, 13, 149, 4, 23],⟨areaIndex (3,5,8),true,(17123/100000)⟩⟩, .regular ⟨.polynomial 47,[13, 29, 12, 15, 184, 160, 140],⟨areaIndex (0,2,7),true,(182193/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 148, 168, 156, 9, 17, 110],⟨areaIndex (1,4,8),true,(109089/1000000)⟩⟩, .regular ⟨.polynomial 33,[183, 145, 157, 12, 3, 20, 25],⟨areaIndex (0,4,8),true,(10789/100000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 146, 156, 5, 8, 153, 112],⟨areaIndex (4,7,8),true,(9661/100000)⟩⟩, .regular ⟨.polynomial 18,[3, 183, 164],⟨areaIndex (0,2,3),true,(368193/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[183, 2, 21],⟨areaIndex (0,3,4),true,(101387/250000)⟩⟩, .regular ⟨.polynomial 20,[184, 23, 6],⟨areaIndex (0,3,5),true,(402937/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[5, 11, 3],⟨areaIndex (1,4,7),true,(65131/200000)⟩⟩, .regular ⟨.polynomial 38,[163, 10, 4],⟨areaIndex (2,4,7),true,(75317/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(75317/250000)⟩, ⟨areaIndex (1,4,7),true,(65131/200000)⟩, ⟨areaIndex (0,3,5),true,(402937/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(101387/250000)⟩, ⟨areaIndex (0,2,3),true,(368193/1000000)⟩, ⟨areaIndex (4,7,8),true,(9661/100000)⟩,
   ⟨areaIndex (0,4,8),true,(10789/100000)⟩, ⟨areaIndex (1,4,8),true,(109089/1000000)⟩, ⟨areaIndex (0,2,7),true,(182193/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(17123/100000)⟩, ⟨areaIndex (0,2,8),true,(64339/500000)⟩, ⟨areaIndex (2,7,8),true,(55829/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 22,[12, 11, 152],⟨areaIndex (2,5,7),true,(168179/500000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (0,1,3),false,(148613/250000)⟩⟩,
   .regular ⟨.polynomial 23,[24],⟨areaIndex (0,3,4),false,(621537/1000000)⟩⟩, .support 39 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [22, 35] ⟨areaIndex (0,2,5),true,(137957/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[2, 179, 192, 33, 194, 22, 151],⟨areaIndex (2,4,7),false,(537609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[3, 180, 193, 34, 1, 22, 123],⟨areaIndex (2,5,7),false,(29123/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[4, 181, 194, 35, 9, 183],⟨areaIndex (3,4,7),true,(173767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[5, 182, 195, 36, 9, 183],⟨areaIndex (3,5,7),true,(42903/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[126, 0, 7, 177, 202, 30, 200],⟨areaIndex (0,1,7),true,(198863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[4, 14, 20, 173, 5, 195, 28],⟨areaIndex (0,5,8),true,(141161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 162, 21, 22, 33, 172, 3],⟨areaIndex (3,4,8),true,(103721/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[155, 165, 169, 4, 27, 29, 189],⟨areaIndex (1,2,7),true,(49321/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(49321/500000)⟩, ⟨areaIndex (3,4,8),true,(103721/500000)⟩, ⟨areaIndex (0,5,8),true,(141161/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(198863/1000000)⟩, ⟨areaIndex (3,5,7),true,(42903/250000)⟩, ⟨areaIndex (3,4,7),true,(173767/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(29123/50000)⟩, ⟨areaIndex (2,4,7),false,(537609/1000000)⟩, ⟨areaIndex (0,2,5),true,(137957/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(621537/1000000)⟩, ⟨areaIndex (0,1,3),false,(148613/250000)⟩, ⟨areaIndex (2,5,7),true,(168179/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 44,[171, 17],⟨areaIndex (2,3,4),true,(34823/50000)⟩⟩, .regular ⟨.polynomial 0,[4, 201, 188],⟨areaIndex (0,1,3),true,(384863/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[201, 20, 3],⟨areaIndex (0,3,4),true,(102083/250000)⟩⟩, .regular ⟨.polynomial 26,[202, 5, 24],⟨areaIndex (0,3,5),true,(405391/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[6, 196, 168],⟨areaIndex (0,5,7),true,(327161/1000000)⟩⟩, .regular ⟨.polynomial 5,[211, 194, 210, 33, 15],⟨areaIndex (1,2,4),true,(64813/500000)⟩⟩,
   .regular ⟨.polynomial 6,[212, 194, 210, 34, 16],⟨areaIndex (1,2,5),true,(124273/1000000)⟩⟩, .regular ⟨.polynomial 7,[1, 186, 197, 6, 164],⟨areaIndex (1,2,3),true,(50357/500000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 195, 208, 196, 18],⟨areaIndex (3,5,7),true,(34399/200000)⟩⟩, .regular ⟨.polynomial 48,[214, 183, 207, 198, 18],⟨areaIndex (1,4,5),true,(981/8000)⟩⟩,
   .regular ⟨.polynomial 28,[212, 184, 208, 9, 19],⟨areaIndex (2,4,5),true,(6859/50000)⟩⟩, .regular ⟨.polynomial 42,[24, 210, 28, 9, 30, 211, 20],⟨areaIndex (1,7,8),true,(15609/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(15609/125000)⟩, ⟨areaIndex (2,4,5),true,(6859/50000)⟩, ⟨areaIndex (1,4,5),true,(981/8000)⟩,
   ⟨areaIndex (3,5,7),true,(34399/200000)⟩, ⟨areaIndex (1,2,3),true,(50357/500000)⟩, ⟨areaIndex (1,2,5),true,(124273/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(64813/500000)⟩, ⟨areaIndex (0,5,7),true,(327161/1000000)⟩, ⟨areaIndex (0,3,5),true,(405391/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(102083/250000)⟩, ⟨areaIndex (0,1,3),true,(384863/1000000)⟩, ⟨areaIndex (2,3,4),true,(34823/50000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 46,[1, 211, 180, 28, 188, 8, 21],⟨areaIndex (2,5,8),true,(34069/250000)⟩⟩, .regular ⟨.polynomial 30,[25, 212, 30, 29, 189, 213, 22],⟨areaIndex (2,7,8),true,(1816/15625)⟩⟩,
   .regular ⟨.polynomial 13,[5, 190, 178, 13, 185, 3, 21],⟨areaIndex (3,5,8),true,(86981/500000)⟩⟩, .regular ⟨.polynomial 47,[13, 27, 12, 15, 220, 196, 176],⟨areaIndex (0,2,7),true,(94203/500000)⟩⟩,
   .regular ⟨.polynomial 49,[32, 184, 12, 192, 24, 17, 146],⟨areaIndex (0,4,8),true,(13859/125000)⟩⟩, .regular ⟨.polynomial 32,[9, 185, 205, 193, 10, 18, 147],⟨areaIndex (1,4,8),true,(109909/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 182, 192, 4, 7, 189, 148],⟨areaIndex (4,7,8),true,(19479/200000)⟩⟩, .regular ⟨.polynomial 19,[218, 2, 20],⟨areaIndex (0,3,4),true,(205657/500000)⟩⟩,
   .regular ⟨.polynomial 20,[219, 22, 5],⟨areaIndex (0,3,5),true,(408123/1000000)⟩⟩, .regular ⟨.polynomial 36,[3, 9, 2],⟨areaIndex (1,4,7),true,(20761/62500)⟩⟩,
   .regular ⟨.polynomial 38,[198, 8, 3],⟨areaIndex (2,4,7),true,(306619/1000000)⟩⟩, .regular ⟨.polynomial 22,[10, 9, 187],⟨areaIndex (2,5,7),true,(691/2000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(691/2000)⟩, ⟨areaIndex (2,4,7),true,(306619/1000000)⟩, ⟨areaIndex (1,4,7),true,(20761/62500)⟩,
   ⟨areaIndex (0,3,5),true,(408123/1000000)⟩, ⟨areaIndex (0,3,4),true,(205657/500000)⟩, ⟨areaIndex (4,7,8),true,(19479/200000)⟩,
   ⟨areaIndex (1,4,8),true,(109909/1000000)⟩, ⟨areaIndex (0,4,8),true,(13859/125000)⟩, ⟨areaIndex (0,2,7),true,(94203/500000)⟩,
   ⟨areaIndex (3,5,8),true,(86981/500000)⟩, ⟨areaIndex (2,7,8),true,(1816/15625)⟩, ⟨areaIndex (2,5,8),true,(34069/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 23,[4],⟨areaIndex (0,1,3),false,(294343/500000)⟩⟩, .regular ⟨.polynomial 23,[23],⟨areaIndex (0,3,4),false,(615137/1000000)⟩⟩,
   .support 39 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [21, 32] ⟨areaIndex (0,2,5),true,(140887/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[2, 214, 227, 30, 229, 21, 186],⟨areaIndex (2,4,7),false,(534139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[3, 215, 228, 31, 1, 21, 158],⟨areaIndex (2,5,7),false,(578537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[4, 216, 229, 32, 9, 218],⟨areaIndex (3,4,7),true,(8819/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[5, 217, 230, 33, 9, 218],⟨areaIndex (3,5,7),true,(5441/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[192, 1, 9, 218, 23, 30],⟨areaIndex (2,3,7),true,(93191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[162, 1, 8, 0, 238, 30, 236],⟨areaIndex (0,1,7),true,(102089/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[5, 14, 19, 209, 6, 231, 28],⟨areaIndex (0,5,8),true,(142501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[5, 198, 20, 21, 33, 208, 4],⟨areaIndex (3,4,8),true,(104823/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[191, 201, 205, 5, 27, 29, 225],⟨areaIndex (1,2,7),true,(98941/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(98941/1000000)⟩, ⟨areaIndex (3,4,8),true,(104823/500000)⟩, ⟨areaIndex (0,5,8),true,(142501/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(102089/500000)⟩, ⟨areaIndex (2,3,7),true,(93191/1000000)⟩, ⟨areaIndex (3,5,7),true,(5441/31250)⟩,
   ⟨areaIndex (3,4,7),true,(8819/50000)⟩, ⟨areaIndex (2,5,7),false,(578537/1000000)⟩, ⟨areaIndex (2,4,7),false,(534139/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(140887/1000000)⟩, ⟨areaIndex (0,3,4),false,(615137/1000000)⟩, ⟨areaIndex (0,1,3),false,(294343/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 44,[207, 17],⟨areaIndex (2,3,4),true,(139449/200000)⟩⟩, .regular ⟨.polynomial 0,[4, 237, 224],⟨areaIndex (0,1,3),true,(195089/500000)⟩⟩,
   .regular ⟨.polynomial 50,[22, 238, 6],⟨areaIndex (0,2,3),true,(374597/1000000)⟩⟩, .regular ⟨.polynomial 45,[238, 22, 4],⟨areaIndex (0,3,4),true,(206759/500000)⟩⟩,
   .regular ⟨.polynomial 26,[239, 6, 25],⟨areaIndex (0,3,5),true,(409463/1000000)⟩⟩, .regular ⟨.polynomial 27,[7, 233, 205],⟨areaIndex (0,5,7),true,(328501/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[248, 231, 247, 34, 17],⟨areaIndex (1,2,4),true,(65483/500000)⟩⟩, .regular ⟨.polynomial 6,[249, 231, 247, 35, 18],⟨areaIndex (1,2,5),true,(31387/250000)⟩⟩,
   .regular ⟨.polynomial 51,[6, 34, 248, 233, 204],⟨areaIndex (0,1,4),true,(22929/200000)⟩⟩, .regular ⟨.polynomial 7,[2, 224, 235, 8, 202],⟨areaIndex (1,2,3),true,(100973/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[6, 233, 246, 235, 21],⟨areaIndex (3,4,7),true,(176729/1000000)⟩⟩, .regular ⟨.polynomial 8,[6, 234, 247, 235, 22],⟨areaIndex (3,5,7),true,(174323/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(174323/1000000)⟩, ⟨areaIndex (3,4,7),true,(176729/1000000)⟩, ⟨areaIndex (1,2,3),true,(100973/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(22929/200000)⟩, ⟨areaIndex (1,2,5),true,(31387/250000)⟩, ⟨areaIndex (1,2,4),true,(65483/500000)⟩,
   ⟨areaIndex (0,5,7),true,(328501/1000000)⟩, ⟨areaIndex (0,3,5),true,(409463/1000000)⟩, ⟨areaIndex (0,3,4),true,(206759/500000)⟩,
   ⟨areaIndex (0,2,3),true,(374597/1000000)⟩, ⟨areaIndex (0,1,3),true,(195089/500000)⟩, ⟨areaIndex (2,3,4),true,(139449/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 53,[2, 1, 235, 11, 209],⟨areaIndex (2,3,7),true,(18673/200000)⟩⟩, .regular ⟨.polynomial 48,[4, 223, 247, 238, 23],⟨areaIndex (1,4,5),true,(15493/125000)⟩⟩,
   .regular ⟨.polynomial 28,[252, 224, 248, 13, 24],⟨areaIndex (2,4,5),true,(69363/500000)⟩⟩, .regular ⟨.polynomial 42,[29, 250, 32, 13, 33, 251, 25],⟨areaIndex (1,7,8),true,(64307/500000)⟩⟩,
   .regular ⟨.polynomial 46,[1, 251, 220, 13, 228, 11, 26],⟨areaIndex (2,5,8),true,(17439/125000)⟩⟩, .regular ⟨.polynomial 30,[30, 252, 34, 14, 229, 253, 27],⟨areaIndex (2,7,8),true,(59863/500000)⟩⟩,
   .regular ⟨.polynomial 13,[6, 230, 218, 17, 225, 3, 26],⟨areaIndex (3,5,8),true,(5497/31250)⟩⟩, .regular ⟨.polynomial 47,[17, 32, 15, 19, 10, 6, 216],⟨areaIndex (0,2,7),true,(96683/500000)⟩⟩,
   .regular ⟨.polynomial 49,[17, 224, 15, 232, 29, 21, 186],⟨areaIndex (0,4,8),true,(112959/1000000)⟩⟩, .regular ⟨.polynomial 32,[11, 225, 245, 233, 13, 22, 187],⟨areaIndex (1,4,8),true,(27633/250000)⟩⟩,
   .regular ⟨.polynomial 34,[21, 222, 232, 4, 7, 229, 188],⟨areaIndex (4,7,8),true,(97993/1000000)⟩⟩, .regular ⟨.polynomial 19,[258, 2, 24],⟨areaIndex (0,3,4),true,(83121/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(83121/200000)⟩, ⟨areaIndex (4,7,8),true,(97993/1000000)⟩, ⟨areaIndex (1,4,8),true,(27633/250000)⟩,
   ⟨areaIndex (0,4,8),true,(112959/1000000)⟩, ⟨areaIndex (0,2,7),true,(96683/500000)⟩, ⟨areaIndex (3,5,8),true,(5497/31250)⟩,
   ⟨areaIndex (2,7,8),true,(59863/500000)⟩, ⟨areaIndex (2,5,8),true,(17439/125000)⟩, ⟨areaIndex (1,7,8),true,(64307/500000)⟩,
   ⟨areaIndex (2,4,5),true,(69363/500000)⟩, ⟨areaIndex (1,4,5),true,(15493/125000)⟩, ⟨areaIndex (2,3,7),true,(18673/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 20,[259, 26, 5],⟨areaIndex (0,3,5),true,(82281/200000)⟩⟩, .regular ⟨.polynomial 36,[3, 9, 2],⟨areaIndex (1,4,7),true,(337139/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[238, 8, 3],⟨areaIndex (2,4,7),true,(310719/1000000)⟩⟩, .regular ⟨.polynomial 22,[10, 9, 227],⟨areaIndex (2,5,7),true,(176119/500000)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (0,1,3),false,(116879/200000)⟩⟩, .regular ⟨.polynomial 23,[27],⟨areaIndex (0,3,4),false,(304911/500000)⟩⟩,
   .regular ⟨.polynomial 54,[21],⟨areaIndex (1,3,4),false,(177071/200000)⟩⟩, .support 39 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [25, 38] ⟨areaIndex (0,2,5),true,(142723/1000000)⟩,
   .regular ⟨.polynomial 25,[17],⟨areaIndex (2,3,4),false,(430637/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[4, 256, 269, 36, 271, 26, 0],⟨areaIndex (2,4,7),false,(531243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[5, 257, 270, 37, 2, 26, 200],⟨areaIndex (2,5,7),false,(57563/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[6, 258, 271, 38, 11, 260],⟨areaIndex (3,4,7),true,(89179/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(89179/500000)⟩, ⟨areaIndex (2,5,7),false,(57563/100000)⟩, ⟨areaIndex (2,4,7),false,(531243/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(430637/500000)⟩, ⟨areaIndex (0,2,5),true,(142723/1000000)⟩, ⟨areaIndex (1,3,4),false,(177071/200000)⟩,
   ⟨areaIndex (0,3,4),false,(304911/500000)⟩, ⟨areaIndex (0,1,3),false,(116879/200000)⟩, ⟨areaIndex (2,5,7),true,(176119/500000)⟩,
   ⟨areaIndex (2,4,7),true,(310719/1000000)⟩, ⟨areaIndex (1,4,7),true,(337139/1000000)⟩, ⟨areaIndex (0,3,5),true,(82281/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[7, 259, 272, 39, 11, 260],⟨areaIndex (3,5,7),true,(21989/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[6, 1, 11, 260, 27, 36],⟨areaIndex (2,3,7),true,(93581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[204, 1, 10, 0, 280, 36, 278],⟨areaIndex (0,1,7),true,(20841/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[5, 16, 21, 251, 7, 273, 33],⟨areaIndex (0,5,8),true,(71699/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[5, 240, 22, 23, 39, 250, 4],⟨areaIndex (3,4,8),true,(21131/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[233, 243, 247, 5, 31, 34, 267],⟨areaIndex (1,2,7),true,(24789/250000)⟩⟩,
   .regular ⟨.polynomial 44,[249, 19],⟨areaIndex (2,3,4),true,(697843/1000000)⟩⟩, .regular ⟨.polynomial 0,[4, 279, 266],⟨areaIndex (0,1,3),true,(39441/100000)⟩⟩,
   .regular ⟨.polynomial 50,[24, 280, 6],⟨areaIndex (0,2,3),true,(379947/1000000)⟩⟩, .regular ⟨.polynomial 45,[280, 24, 4],⟨areaIndex (0,3,4),true,(417269/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[281, 6, 27],⟨areaIndex (0,3,5),true,(206151/500000)⟩⟩, .regular ⟨.polynomial 27,[7, 275, 247],⟨areaIndex (0,5,7),true,(164699/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(164699/500000)⟩, ⟨areaIndex (0,3,5),true,(206151/500000)⟩, ⟨areaIndex (0,3,4),true,(417269/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(379947/1000000)⟩, ⟨areaIndex (0,1,3),true,(39441/100000)⟩, ⟨areaIndex (2,3,4),true,(697843/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(24789/250000)⟩, ⟨areaIndex (3,4,8),true,(21131/100000)⟩, ⟨areaIndex (0,5,8),true,(71699/500000)⟩,
   ⟨areaIndex (0,1,7),true,(20841/100000)⟩, ⟨areaIndex (2,3,7),true,(93581/1000000)⟩, ⟨areaIndex (3,5,7),true,(21989/125000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 5,[290, 273, 39, 38, 19],⟨areaIndex (1,2,4),true,(33007/250000)⟩⟩, .regular ⟨.polynomial 6,[291, 273, 289, 39, 20],⟨areaIndex (1,2,5),true,(126511/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[6, 36, 290, 275, 246],⟨areaIndex (0,1,4),true,(23139/200000)⟩⟩, .regular ⟨.polynomial 7,[2, 266, 277, 8, 244],⟨areaIndex (1,2,3),true,(4047/40000)⟩⟩,
   .regular ⟨.polynomial 52,[6, 275, 288, 277, 23],⟨areaIndex (3,4,7),true,(178623/1000000)⟩⟩, .regular ⟨.polynomial 8,[6, 276, 289, 277, 24],⟨areaIndex (3,5,7),true,(35211/200000)⟩⟩,
   .regular ⟨.polynomial 53,[2, 1, 277, 11, 23],⟨areaIndex (2,3,7),true,(18743/200000)⟩⟩, .regular ⟨.polynomial 48,[4, 265, 289, 280, 25],⟨areaIndex (1,4,5),true,(1956/15625)⟩⟩,
   .regular ⟨.polynomial 28,[294, 266, 290, 13, 26],⟨areaIndex (2,4,5),true,(140027/1000000)⟩⟩, .regular ⟨.polynomial 42,[31, 292, 34, 13, 35, 293, 27],⟨areaIndex (1,7,8),true,(131649/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[1, 293, 262, 13, 270, 11, 28],⟨areaIndex (2,5,8),true,(5687/40000)⟩⟩, .regular ⟨.polynomial 30,[32, 294, 36, 14, 271, 295, 29],⟨areaIndex (2,7,8),true,(61311/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(61311/500000)⟩, ⟨areaIndex (2,5,8),true,(5687/40000)⟩, ⟨areaIndex (1,7,8),true,(131649/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(140027/1000000)⟩, ⟨areaIndex (1,4,5),true,(1956/15625)⟩, ⟨areaIndex (2,3,7),true,(18743/200000)⟩,
   ⟨areaIndex (3,5,7),true,(35211/200000)⟩, ⟨areaIndex (3,4,7),true,(178623/1000000)⟩, ⟨areaIndex (1,2,3),true,(4047/40000)⟩,
   ⟨areaIndex (0,1,4),true,(23139/200000)⟩, ⟨areaIndex (1,2,5),true,(126511/1000000)⟩, ⟨areaIndex (1,2,4),true,(33007/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 13,[6, 272, 260, 17, 267, 3, 26],⟨areaIndex (3,5,8),true,(88749/500000)⟩⟩, .regular ⟨.polynomial 47,[17, 34, 15, 19, 10, 6, 30],⟨areaIndex (0,2,7),true,(98699/500000)⟩⟩,
   .regular ⟨.polynomial 49,[17, 266, 15, 274, 30, 21, 228],⟨areaIndex (0,4,8),true,(22897/200000)⟩⟩, .regular ⟨.polynomial 32,[11, 267, 287, 275, 13, 22, 229],⟨areaIndex (1,4,8),true,(3469/31250)⟩⟩,
   .regular ⟨.polynomial 34,[21, 264, 274, 4, 7, 271, 230],⟨areaIndex (4,7,8),true,(24621/250000)⟩⟩, .regular ⟨.polynomial 19,[300, 2, 24],⟨areaIndex (0,3,4),true,(83759/200000)⟩⟩,
   .regular ⟨.polynomial 20,[301, 26, 5],⟨areaIndex (0,3,5),true,(51737/125000)⟩⟩, .regular ⟨.polynomial 36,[3, 9, 2],⟨areaIndex (1,4,7),true,(341141/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[280, 8, 3],⟨areaIndex (2,4,7),true,(157053/500000)⟩⟩, .regular ⟨.polynomial 22,[10, 9, 269],⟨areaIndex (2,5,7),true,(357797/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (0,1,3),false,(116241/200000)⟩⟩, .regular ⟨.polynomial 23,[27],⟨areaIndex (0,3,4),false,(60559/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(60559/100000)⟩, ⟨areaIndex (0,1,3),false,(116241/200000)⟩, ⟨areaIndex (2,5,7),true,(357797/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(157053/500000)⟩, ⟨areaIndex (1,4,7),true,(341141/1000000)⟩, ⟨areaIndex (0,3,5),true,(51737/125000)⟩,
   ⟨areaIndex (0,3,4),true,(83759/200000)⟩, ⟨areaIndex (4,7,8),true,(24621/250000)⟩, ⟨areaIndex (1,4,8),true,(3469/31250)⟩,
   ⟨areaIndex (0,4,8),true,(22897/200000)⟩, ⟨areaIndex (0,2,7),true,(98699/500000)⟩, ⟨areaIndex (3,5,8),true,(88749/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 54,[21],⟨areaIndex (1,3,4),false,(176861/200000)⟩⟩, .support 39 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [25, 38] ⟨areaIndex (0,2,5),true,(144049/1000000)⟩,
   .regular ⟨.polynomial 25,[17],⟨areaIndex (2,3,4),false,(859973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[4, 298, 311, 36, 313, 26, 0],⟨areaIndex (2,4,7),false,(528377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[5, 299, 312, 37, 2, 26, 242],⟨areaIndex (2,5,7),false,(114689/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[6, 300, 313, 38, 11, 302],⟨areaIndex (3,4,7),true,(22481/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[7, 301, 314, 39, 11, 302],⟨areaIndex (3,5,7),true,(177277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[6, 1, 11, 302, 27, 36],⟨areaIndex (2,3,7),true,(93967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[246, 1, 10, 0, 322, 36, 320],⟨areaIndex (0,1,7),true,(211901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[5, 16, 21, 293, 7, 315, 33],⟨areaIndex (0,5,8),true,(144123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[5, 282, 22, 23, 39, 292, 4],⟨areaIndex (3,4,8),true,(13289/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[275, 285, 289, 5, 31, 34, 309],⟨areaIndex (1,2,7),true,(3973/40000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(3973/40000)⟩, ⟨areaIndex (3,4,8),true,(13289/62500)⟩, ⟨areaIndex (0,5,8),true,(144123/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(211901/1000000)⟩, ⟨areaIndex (2,3,7),true,(93967/1000000)⟩, ⟨areaIndex (3,5,7),true,(177277/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(22481/125000)⟩, ⟨areaIndex (2,5,7),false,(114689/200000)⟩, ⟨areaIndex (2,4,7),false,(528377/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(859973/1000000)⟩, ⟨areaIndex (0,2,5),true,(144049/1000000)⟩, ⟨areaIndex (1,3,4),false,(176861/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 44,[291, 19],⟨areaIndex (2,3,4),true,(349167/500000)⟩⟩, .regular ⟨.polynomial 0,[4, 321, 308],⟨areaIndex (0,1,3),true,(397901/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[24, 322, 6],⟨areaIndex (0,2,3),true,(76873/200000)⟩⟩, .regular ⟨.polynomial 45,[322, 24, 4],⟨areaIndex (0,3,4),true,(420109/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[323, 6, 27],⟨areaIndex (0,3,5),true,(414621/1000000)⟩⟩, .regular ⟨.polynomial 27,[7, 317, 289],⟨areaIndex (0,5,7),true,(330123/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[332, 315, 39, 38, 19],⟨areaIndex (1,2,4),true,(5319/40000)⟩⟩, .regular ⟨.polynomial 6,[333, 315, 331, 39, 20],⟨areaIndex (1,2,5),true,(127237/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[6, 36, 332, 317, 288],⟨areaIndex (0,1,4),true,(116631/1000000)⟩⟩, .regular ⟨.polynomial 7,[2, 308, 319, 8, 286],⟨areaIndex (1,2,3),true,(2027/20000)⟩⟩,
   .regular ⟨.polynomial 52,[6, 317, 330, 319, 23],⟨areaIndex (3,4,7),true,(90029/500000)⟩⟩, .regular ⟨.polynomial 8,[6, 318, 331, 319, 24],⟨areaIndex (3,5,7),true,(177393/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(177393/1000000)⟩, ⟨areaIndex (3,4,7),true,(90029/500000)⟩, ⟨areaIndex (1,2,3),true,(2027/20000)⟩,
   ⟨areaIndex (0,1,4),true,(116631/1000000)⟩, ⟨areaIndex (1,2,5),true,(127237/1000000)⟩, ⟨areaIndex (1,2,4),true,(5319/40000)⟩,
   ⟨areaIndex (0,5,7),true,(330123/1000000)⟩, ⟨areaIndex (0,3,5),true,(414621/1000000)⟩, ⟨areaIndex (0,3,4),true,(420109/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(76873/200000)⟩, ⟨areaIndex (0,1,3),true,(397901/1000000)⟩, ⟨areaIndex (2,3,4),true,(349167/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 53,[2, 1, 319, 11, 23],⟨areaIndex (2,3,7),true,(47039/500000)⟩⟩, .regular ⟨.polynomial 48,[4, 307, 331, 322, 25],⟨areaIndex (1,4,5),true,(126203/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[336, 308, 332, 13, 26],⟨areaIndex (2,4,5),true,(141081/1000000)⟩⟩, .regular ⟨.polynomial 42,[31, 334, 34, 13, 35, 335, 27],⟨areaIndex (1,7,8),true,(2096/15625)⟩⟩,
   .regular ⟨.polynomial 46,[1, 335, 304, 13, 312, 11, 28],⟨areaIndex (2,5,8),true,(28873/200000)⟩⟩, .regular ⟨.polynomial 30,[32, 336, 36, 14, 313, 337, 29],⟨areaIndex (2,7,8),true,(62513/500000)⟩⟩,
   .regular ⟨.polynomial 13,[6, 314, 302, 17, 309, 3, 26],⟨areaIndex (3,5,8),true,(178969/1000000)⟩⟩, .regular ⟨.polynomial 47,[17, 34, 15, 19, 10, 6, 30],⟨areaIndex (0,2,7),true,(200929/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[17, 308, 15, 316, 30, 21, 270],⟨areaIndex (0,4,8),true,(115693/1000000)⟩⟩, .regular ⟨.polynomial 32,[11, 309, 329, 317, 13, 22, 271],⟨areaIndex (1,4,8),true,(111379/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[21, 306, 316, 4, 7, 313, 272],⟨areaIndex (4,7,8),true,(98889/1000000)⟩⟩, .regular ⟨.polynomial 19,[342, 2, 24],⟨areaIndex (0,3,4),true,(421317/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(421317/1000000)⟩, ⟨areaIndex (4,7,8),true,(98889/1000000)⟩, ⟨areaIndex (1,4,8),true,(111379/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(115693/1000000)⟩, ⟨areaIndex (0,2,7),true,(200929/1000000)⟩, ⟨areaIndex (3,5,8),true,(178969/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(62513/500000)⟩, ⟨areaIndex (2,5,8),true,(28873/200000)⟩, ⟨areaIndex (1,7,8),true,(2096/15625)⟩,
   ⟨areaIndex (2,4,5),true,(141081/1000000)⟩, ⟨areaIndex (1,4,5),true,(126203/1000000)⟩, ⟨areaIndex (2,3,7),true,(47039/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 20,[343, 26, 5],⟨areaIndex (0,3,5),true,(104023/250000)⟩⟩, .regular ⟨.polynomial 36,[3, 9, 2],⟨areaIndex (1,4,7),true,(86103/250000)⟩⟩,
   .regular ⟨.polynomial 38,[322, 8, 3],⟨areaIndex (2,4,7),true,(63383/200000)⟩⟩, .regular ⟨.polynomial 22,[10, 9, 311],⟨areaIndex (2,5,7),true,(362391/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (0,1,3),false,(578683/1000000)⟩⟩, .regular ⟨.polynomial 23,[27],⟨areaIndex (0,3,4),false,(602099/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[21],⟨areaIndex (1,3,4),false,(883369/1000000)⟩⟩, .support 39 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [25, 38] ⟨areaIndex (0,2,5),true,(145071/1000000)⟩,
   .regular ⟨.polynomial 25,[17],⟨areaIndex (2,3,4),false,(858919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[4, 340, 353, 36, 355, 26, 0],⟨areaIndex (2,4,7),false,(32879/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[5, 341, 354, 37, 2, 26, 284],⟨areaIndex (2,5,7),false,(57171/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[6, 342, 355, 38, 11, 344],⟨areaIndex (3,4,7),true,(181037/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(181037/1000000)⟩, ⟨areaIndex (2,5,7),false,(57171/100000)⟩, ⟨areaIndex (2,4,7),false,(32879/62500)⟩,
   ⟨areaIndex (2,3,4),false,(858919/1000000)⟩, ⟨areaIndex (0,2,5),true,(145071/1000000)⟩, ⟨areaIndex (1,3,4),false,(883369/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(602099/1000000)⟩, ⟨areaIndex (0,1,3),false,(578683/1000000)⟩, ⟨areaIndex (2,5,7),true,(362391/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(63383/200000)⟩, ⟨areaIndex (1,4,7),true,(86103/250000)⟩, ⟨areaIndex (0,3,5),true,(104023/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[7, 343, 356, 39, 11, 344],⟨areaIndex (3,5,7),true,(89201/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[6, 1, 11, 344, 27, 36],⟨areaIndex (2,3,7),true,(9429/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[288, 1, 10, 0, 364, 36, 362],⟨areaIndex (0,1,7),true,(107411/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[5, 16, 21, 335, 7, 357, 33],⟨areaIndex (0,5,8),true,(144707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[5, 324, 22, 23, 39, 334, 4],⟨areaIndex (3,4,8),true,(2137/10000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[317, 327, 331, 5, 31, 34, 351],⟨areaIndex (1,2,7),true,(3979/40000)⟩⟩,
   .regular ⟨.polynomial 44,[333, 19],⟨areaIndex (2,3,4),true,(698739/1000000)⟩⟩, .regular ⟨.polynomial 0,[4, 363, 350],⟨areaIndex (0,1,3),true,(200411/500000)⟩⟩,
   .regular ⟨.polynomial 50,[24, 364, 6],⟨areaIndex (0,2,3),true,(388219/1000000)⟩⟩, .regular ⟨.polynomial 45,[364, 24, 4],⟨areaIndex (0,3,4),true,(422393/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[365, 6, 27],⟨areaIndex (0,3,5),true,(104169/250000)⟩⟩, .regular ⟨.polynomial 27,[7, 359, 331],⟨areaIndex (0,5,7),true,(330707/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(330707/1000000)⟩, ⟨areaIndex (0,3,5),true,(104169/250000)⟩, ⟨areaIndex (0,3,4),true,(422393/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(388219/1000000)⟩, ⟨areaIndex (0,1,3),true,(200411/500000)⟩, ⟨areaIndex (2,3,4),true,(698739/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(3979/40000)⟩, ⟨areaIndex (3,4,8),true,(2137/10000)⟩, ⟨areaIndex (0,5,8),true,(144707/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(107411/500000)⟩, ⟨areaIndex (2,3,7),true,(9429/100000)⟩, ⟨areaIndex (3,5,7),true,(89201/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 5,[374, 357, 39, 38, 19],⟨areaIndex (1,2,4),true,(66877/500000)⟩⟩, .regular ⟨.polynomial 6,[375, 357, 373, 39, 20],⟨areaIndex (1,2,5),true,(6391/50000)⟩⟩,
   .regular ⟨.polynomial 51,[6, 36, 374, 359, 330],⟨areaIndex (0,1,4),true,(58707/500000)⟩⟩, .regular ⟨.polynomial 7,[2, 350, 361, 8, 328],⟨areaIndex (1,2,3),true,(20299/200000)⟩⟩,
   .regular ⟨.polynomial 52,[6, 359, 372, 361, 23],⟨areaIndex (3,4,7),true,(18121/100000)⟩⟩, .regular ⟨.polynomial 8,[6, 360, 373, 361, 24],⟨areaIndex (3,5,7),true,(2789/15625)⟩⟩,
   .regular ⟨.polynomial 53,[2, 1, 361, 11, 23],⟨areaIndex (2,3,7),true,(47191/500000)⟩⟩, .regular ⟨.polynomial 48,[4, 349, 373, 364, 25],⟨areaIndex (1,4,5),true,(25411/200000)⟩⟩,
   .regular ⟨.polynomial 28,[378, 350, 374, 13, 26],⟨areaIndex (2,4,5),true,(141961/1000000)⟩⟩, .regular ⟨.polynomial 42,[31, 376, 34, 13, 35, 377, 27],⟨areaIndex (1,7,8),true,(17029/125000)⟩⟩,
   .regular ⟨.polynomial 46,[1, 377, 346, 13, 354, 11, 28],⟨areaIndex (2,5,8),true,(146251/1000000)⟩⟩, .regular ⟨.polynomial 30,[32, 378, 36, 14, 355, 379, 29],⟨areaIndex (2,7,8),true,(31769/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(31769/250000)⟩, ⟨areaIndex (2,5,8),true,(146251/1000000)⟩, ⟨areaIndex (1,7,8),true,(17029/125000)⟩,
   ⟨areaIndex (2,4,5),true,(141961/1000000)⟩, ⟨areaIndex (1,4,5),true,(25411/200000)⟩, ⟨areaIndex (2,3,7),true,(47191/500000)⟩,
   ⟨areaIndex (3,5,7),true,(2789/15625)⟩, ⟨areaIndex (3,4,7),true,(18121/100000)⟩, ⟨areaIndex (1,2,3),true,(20299/200000)⟩,
   ⟨areaIndex (0,1,4),true,(58707/500000)⟩, ⟨areaIndex (1,2,5),true,(6391/50000)⟩, ⟨areaIndex (1,2,4),true,(66877/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 13,[6, 356, 344, 17, 351, 3, 26],⟨areaIndex (3,5,8),true,(90089/500000)⟩⟩, .regular ⟨.polynomial 47,[17, 34, 15, 19, 10, 6, 30],⟨areaIndex (0,2,7),true,(203907/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[17, 350, 15, 358, 30, 21, 312],⟨areaIndex (0,4,8),true,(116711/1000000)⟩⟩, .regular ⟨.polynomial 32,[11, 351, 371, 359, 13, 22, 313],⟨areaIndex (1,4,8),true,(55841/500000)⟩⟩,
   .regular ⟨.polynomial 34,[21, 348, 358, 4, 7, 355, 314],⟨areaIndex (4,7,8),true,(99231/1000000)⟩⟩, .regular ⟨.polynomial 19,[384, 2, 24],⟨areaIndex (0,3,4),true,(423411/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[385, 26, 5],⟨areaIndex (0,3,5),true,(83577/200000)⟩⟩, .regular ⟨.polynomial 36,[3, 9, 2],⟨areaIndex (1,4,7),true,(69429/200000)⟩⟩,
   .regular ⟨.polynomial 38,[364, 8, 3],⟨areaIndex (2,4,7),true,(319307/1000000)⟩⟩, .regular ⟨.polynomial 22,[10, 9, 353],⟨areaIndex (2,5,7),true,(366327/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (0,1,3),false,(576589/1000000)⟩⟩, .regular ⟨.polynomial 23,[27],⟨areaIndex (0,3,4),false,(299589/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(299589/500000)⟩, ⟨areaIndex (0,1,3),false,(576589/1000000)⟩, ⟨areaIndex (2,5,7),true,(366327/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(319307/1000000)⟩, ⟨areaIndex (1,4,7),true,(69429/200000)⟩, ⟨areaIndex (0,3,5),true,(83577/200000)⟩,
   ⟨areaIndex (0,3,4),true,(423411/1000000)⟩, ⟨areaIndex (4,7,8),true,(99231/1000000)⟩, ⟨areaIndex (1,4,8),true,(55841/500000)⟩,
   ⟨areaIndex (0,4,8),true,(116711/1000000)⟩, ⟨areaIndex (0,2,7),true,(203907/1000000)⟩, ⟨areaIndex (3,5,8),true,(90089/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 54,[21],⟨areaIndex (1,3,4),false,(441293/500000)⟩⟩, .support 39 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [25, 38] ⟨areaIndex (0,2,5),true,(145889/1000000)⟩,
   .regular ⟨.polynomial 25,[17],⟨areaIndex (2,3,4),false,(858039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[4, 382, 395, 36, 397, 26, 0],⟨areaIndex (2,4,7),false,(524133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[5, 383, 396, 37, 2, 26, 326],⟨areaIndex (2,5,7),false,(570267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[6, 384, 397, 38, 11, 386],⟨areaIndex (3,4,7),true,(11377/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[7, 385, 398, 39, 11, 386],⟨areaIndex (3,5,7),true,(179339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[6, 1, 11, 386, 27, 36],⟨areaIndex (2,3,7),true,(591/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[330, 1, 10, 0, 406, 36, 404],⟨areaIndex (0,1,7),true,(8693/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[5, 16, 21, 377, 7, 399, 33],⟨areaIndex (0,5,8),true,(14519/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[5, 366, 22, 23, 39, 376, 4],⟨areaIndex (3,4,8),true,(107309/500000)⟩⟩, .regular ⟨.polynomial 44,[374, 18],⟨areaIndex (2,3,4),true,(699081/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(699081/1000000)⟩, ⟨areaIndex (3,4,8),true,(107309/500000)⟩, ⟨areaIndex (0,5,8),true,(14519/100000)⟩,
   ⟨areaIndex (0,1,7),true,(8693/40000)⟩, ⟨areaIndex (2,3,7),true,(591/6250)⟩, ⟨areaIndex (3,5,7),true,(179339/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(11377/62500)⟩, ⟨areaIndex (2,5,7),false,(570267/1000000)⟩, ⟨areaIndex (2,4,7),false,(524133/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(858039/1000000)⟩, ⟨areaIndex (0,2,5),true,(145889/1000000)⟩, ⟨areaIndex (1,3,4),false,(441293/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 0,[3, 404, 391],⟨areaIndex (0,1,3),true,(16133/40000)⟩⟩, .regular ⟨.polynomial 50,[23, 405, 5],⟨areaIndex (0,2,3),true,(391467/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[405, 23, 3],⟨areaIndex (0,3,4),true,(424329/1000000)⟩⟩, .regular ⟨.polynomial 26,[406, 5, 26],⟨areaIndex (0,3,5),true,(6537/15625)⟩⟩,
   .regular ⟨.polynomial 27,[6, 400, 372],⟨areaIndex (0,5,7),true,(33119/100000)⟩⟩, .regular ⟨.polynomial 6,[415, 397, 413, 37, 18],⟨areaIndex (1,2,5),true,(32077/250000)⟩⟩,
   .regular ⟨.polynomial 51,[5, 34, 414, 399, 370],⟨areaIndex (0,1,4),true,(118081/1000000)⟩⟩, .regular ⟨.polynomial 52,[4, 398, 411, 400, 20],⟨areaIndex (3,4,7),true,(9109/50000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 399, 412, 400, 21],⟨areaIndex (3,5,7),true,(179417/1000000)⟩⟩, .regular ⟨.polynomial 55,[21, 343, 7, 387, 9],⟨areaIndex (0,3,5),false,(725307/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[416, 388, 412, 10, 22],⟨areaIndex (2,4,5),true,(71353/500000)⟩⟩, .regular ⟨.polynomial 42,[27, 414, 30, 10, 31, 415, 23],⟨areaIndex (1,7,8),true,(138011/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(138011/1000000)⟩, ⟨areaIndex (2,4,5),true,(71353/500000)⟩, ⟨areaIndex (0,3,5),false,(725307/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(179417/1000000)⟩, ⟨areaIndex (3,4,7),true,(9109/50000)⟩, ⟨areaIndex (0,1,4),true,(118081/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(32077/250000)⟩, ⟨areaIndex (0,5,7),true,(33119/100000)⟩, ⟨areaIndex (0,3,5),true,(6537/15625)⟩,
   ⟨areaIndex (0,3,4),true,(424329/1000000)⟩, ⟨areaIndex (0,2,3),true,(391467/1000000)⟩, ⟨areaIndex (0,1,3),true,(16133/40000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 46,[1, 415, 384, 10, 392, 8, 24],⟨areaIndex (2,5,8),true,(73923/500000)⟩⟩, .regular ⟨.polynomial 30,[28, 416, 32, 11, 393, 417, 25],⟨areaIndex (2,7,8),true,(64413/500000)⟩⟩,
   .regular ⟨.polynomial 13,[5, 394, 382, 14, 389, 3, 22],⟨areaIndex (3,5,8),true,(90599/500000)⟩⟩, .regular ⟨.polynomial 49,[13, 387, 11, 395, 25, 16, 349],⟨areaIndex (0,4,8),true,(117557/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[16, 384, 394, 2, 5, 391, 350],⟨areaIndex (4,7,8),true,(49761/500000)⟩⟩, .regular ⟨.polynomial 19,[420, 1, 18],⟨areaIndex (0,3,4),true,(17007/40000)⟩⟩,
   .regular ⟨.polynomial 20,[421, 20, 3],⟨areaIndex (0,3,5),true,(104847/250000)⟩⟩, .regular ⟨.polynomial 21,[410, 7, 394],⟨areaIndex (1,3,8),true,(324011/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[12, 394, 390],⟨areaIndex (3,4,9),true,(18409/50000)⟩⟩, .regular ⟨.polynomial 23,[3],⟨areaIndex (0,1,3),false,(22993/40000)⟩⟩,
   .regular ⟨.polynomial 23,[21],⟨areaIndex (0,3,4),false,(23867/40000)⟩⟩, .regular ⟨.polynomial 54,[16],⟨areaIndex (1,3,4),false,(881919/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(881919/1000000)⟩, ⟨areaIndex (0,3,4),false,(23867/40000)⟩, ⟨areaIndex (0,1,3),false,(22993/40000)⟩,
   ⟨areaIndex (3,4,9),true,(18409/50000)⟩, ⟨areaIndex (1,3,8),true,(324011/1000000)⟩, ⟨areaIndex (0,3,5),true,(104847/250000)⟩,
   ⟨areaIndex (0,3,4),true,(17007/40000)⟩, ⟨areaIndex (4,7,8),true,(49761/500000)⟩, ⟨areaIndex (0,4,8),true,(117557/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(90599/500000)⟩, ⟨areaIndex (2,7,8),true,(64413/500000)⟩, ⟨areaIndex (2,5,8),true,(73923/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.support 39 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [19, 31] ⟨areaIndex (0,2,5),true,(146569/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[3, 416, 429, 28, 391, 2],⟨areaIndex (0,4,7),false,(225653/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[4, 417, 430, 29, 19, 2],⟨areaIndex (1,4,7),false,(577447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[5, 418, 431, 30, 2, 21, 361],⟨areaIndex (2,5,7),false,(142261/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[6, 419, 432, 31, 10, 421],⟨areaIndex (3,4,7),true,(45719/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,4, false⟩,[3, 12, 425, 13, 22, 2],⟨areaIndex (1,4,8),false,(76269/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 398, 16, 17, 30, 408, 1],⟨areaIndex (3,4,8),true,(53851/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(53851/250000)⟩, ⟨areaIndex (1,4,8),false,(76269/250000)⟩, ⟨areaIndex (3,4,7),true,(45719/250000)⟩,
   ⟨areaIndex (2,5,7),false,(142261/250000)⟩, ⟨areaIndex (1,4,7),false,(577447/1000000)⟩, ⟨areaIndex (0,4,7),false,(225653/500000)⟩,
   ⟨areaIndex (0,2,5),true,(146569/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(16133/40000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(104847/250000)⟩,
   ⟨areaIndex (0,3,5),false,(725307/1000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(324011/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(577447/1000000)⟩, ⟨areaIndex (1,4,8),false,(76269/250000)⟩, ⟨areaIndex (2,3,4),true,(699081/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(45719/250000)⟩, ⟨areaIndex (3,4,8),true,(53851/250000)⟩,
   ⟨areaIndex (3,4,9),true,(18409/50000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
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
  have hsub : exported.all (state32.contains) = true := by decide +kernel
  intro e he
  exact hb33 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmmmStage0
