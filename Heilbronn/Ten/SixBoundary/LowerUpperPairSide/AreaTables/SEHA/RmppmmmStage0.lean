module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmppmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(617403/1000000)), ((21139/200000),(201211/500000)), ((476241/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((79249/250000),(440047/500000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((460447/1000000),(881851/1000000)), ((193439/1000000),(683183/1000000)), ((21133/200000),(126203/200000)), ((331203/1000000),(856579/1000000)), ((71/100),(1)), ((119863/1000000),(116797/200000))]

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
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (4,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(141146929887/250000000000)⟩, ⟨areaIndex (2,5,7),false,(730969755103/1000000000000)⟩,
   ⟨areaIndex (2,4,5),false,(880678211537/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(955709587/1000000000)⟩, ⟨areaIndex (2,3,4),false,(133638843/200000000)⟩,
   ⟨areaIndex (1,4,5),false,(440047/500000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,5),false,(387301646439/500000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(366971601967/500000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(25107430433/250000000000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(79249/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(75584531853/200000000000)⟩, ⟨areaIndex (0,2,3),true,(175705210859/500000000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (141146929887/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (730969755103/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (880678211537/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (955709587/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (133638843/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (440047/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (387301646439/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (366971601967/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (25107430433/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (79249/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (75584531853/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (175705210859/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 2 3 4 7 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 8 1 2 3 5

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 3 4 5 7 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 3 5 0 2 4 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 3 5 2 4 7 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 7 9 0 2 3 4

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 7 9 1 2 3 5

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 7 9 2 3 4 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (1,3,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,3,4,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,4,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def terms18 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (0,2,3) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (1,2,3) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,5,7) 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 2 5 0 3 4 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 4 7 2 3 5 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 4 8 0 1 3 5

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 4 8 0 2 3 5

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,3,7,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (1,2,3,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,4,5,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,3,5) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨3,0,4,5,9⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 7 9 0 2 3 5

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (3,5,7,9)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (3,8,9) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   clause18_holds S hbox hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[48, 34, 46, 36, 12],⟨areaIndex (1,2,5),true,(28037/250000)⟩⟩, .regular ⟨.polynomial 1,[0, 27, 36, 29, 9],⟨areaIndex (2,5,9),true,(27007/250000)⟩⟩,
   .regular ⟨.polynomial 2,[36, 29, 35, 30, 10],⟨areaIndex (3,5,7),true,(34843/200000)⟩⟩, .regular ⟨.polynomial 3,[37, 21, 35, 23, 3],⟨areaIndex (1,3,4),true,(59893/250000)⟩⟩,
   .regular ⟨.polynomial 4,[47, 24, 43, 33, 7],⟨areaIndex (0,3,4),true,(16037/125000)⟩⟩, .regular ⟨.polynomial 5,[30, 23, 29, 25, 10],⟨areaIndex (4,5,9),true,(145303/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[34, 19, 28, 3, 8],⟨areaIndex (3,5,8),true,(110461/1000000)⟩⟩, .regular ⟨.polynomial 7,[26, 49, 21, 51, 24, 50, 8],⟨areaIndex (0,2,7),true,(4233/31250)⟩⟩,
   .regular ⟨.polynomial 8,[44, 45, 36, 53, 7, 48, 15],⟨areaIndex (0,2,8),true,(637/6250)⟩⟩, .regular ⟨.polynomial 9,[25, 35, 23, 37, 3, 36, 14],⟨areaIndex (5,7,9),true,(130793/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[53, 3, 48, 38, 1, 30, 21],⟨areaIndex (2,4,8),true,(32883/250000)⟩⟩, .regular ⟨.polynomial 11,[25, 39, 32, 31, 35, 8, 11],⟨areaIndex (2,4,7),true,(27451/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(27451/250000)⟩, ⟨areaIndex (2,4,8),true,(32883/250000)⟩, ⟨areaIndex (5,7,9),true,(130793/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(637/6250)⟩, ⟨areaIndex (0,2,7),true,(4233/31250)⟩, ⟨areaIndex (3,5,8),true,(110461/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(145303/1000000)⟩, ⟨areaIndex (0,3,4),true,(16037/125000)⟩, ⟨areaIndex (1,3,4),true,(59893/250000)⟩,
   ⟨areaIndex (3,5,7),true,(34843/200000)⟩, ⟨areaIndex (2,5,9),true,(27007/250000)⟩, ⟨areaIndex (1,2,5),true,(28037/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[56, 26, 7, 33, 55, 29, 17],⟨areaIndex (0,7,9),true,(23873/200000)⟩⟩, .regular ⟨.polynomial 13,[49, 3, 47, 34, 12, 30, 17],⟨areaIndex (1,7,9),true,(108071/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[34, 35, 39, 31, 42, 28, 19],⟨areaIndex (5,7,9),true,(30731/200000)⟩⟩, .regular ⟨.polynomial 15,[48, 1, 32],⟨areaIndex (1,3,9),true,(294071/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[43, 4, 35],⟨areaIndex (2,3,4),true,(73951/250000)⟩⟩, .regular ⟨.polynomial 17,[6, 39, 32],⟨areaIndex (2,4,5),true,(79383/250000)⟩⟩,
   .regular ⟨.polynomial 18,[38],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 19,[55],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 20,[59],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 21,[41],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 22,[5],⟨areaIndex (2,4,5),false,(176049/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[33, 40, 10, 64, 71, 59, 58],⟨areaIndex (1,2,7),true,(24241/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(24241/200000)⟩, ⟨areaIndex (2,4,5),false,(176049/250000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(79383/250000)⟩, ⟨areaIndex (2,3,4),true,(73951/250000)⟩, ⟨areaIndex (1,3,9),true,(294071/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(30731/200000)⟩, ⟨areaIndex (1,7,9),true,(108071/1000000)⟩, ⟨areaIndex (0,7,9),true,(23873/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[33, 39, 61, 62, 71, 20, 58],⟨areaIndex (1,3,8),true,(115829/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[34, 40, 62, 63, 69, 8, 53],⟨areaIndex (2,3,8),true,(21893/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[35, 41, 63, 64, 18, 14, 49],⟨areaIndex (2,7,8),true,(133197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[36, 42, 64, 65, 68, 46, 24],⟨areaIndex (3,7,8),true,(411/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[36, 55, 61, 4, 8, 6],⟨areaIndex (2,5,7),false,(313263/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[37, 56, 62, 5, 60, 11, 49],⟨areaIndex (4,5,7),true,(148013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[37, 23, 60, 5, 65, 56, 28],⟨areaIndex (2,8,9),true,(19303/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 44, 4, 53, 14, 51, 50],⟨areaIndex (3,4,8),true,(123103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 45, 5, 54, 60, 29],⟨areaIndex (3,5,8),true,(1031/8000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[34, 47, 50, 52, 77, 76, 75],⟨areaIndex (0,2,7),true,(91249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[35, 48, 51, 53, 8, 23, 3],⟨areaIndex (2,7,8),true,(28817/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[16, 20, 52, 32, 71, 15, 70],⟨areaIndex (1,2,7),true,(37821/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(37821/250000)⟩, ⟨areaIndex (2,7,8),true,(28817/200000)⟩, ⟨areaIndex (0,2,7),true,(91249/500000)⟩,
   ⟨areaIndex (3,5,8),true,(1031/8000)⟩, ⟨areaIndex (3,4,8),true,(123103/1000000)⟩, ⟨areaIndex (2,8,9),true,(19303/200000)⟩,
   ⟨areaIndex (4,5,7),true,(148013/1000000)⟩, ⟨areaIndex (2,5,7),false,(313263/500000)⟩, ⟨areaIndex (3,7,8),true,(411/4000)⟩,
   ⟨areaIndex (2,7,8),true,(133197/1000000)⟩, ⟨areaIndex (2,3,8),true,(21893/62500)⟩, ⟨areaIndex (1,3,8),true,(115829/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 23,[8, 49],⟨areaIndex (2,3,5),true,(3513/5000)⟩⟩, .regular ⟨.polynomial 24,[3, 78, 64],⟨areaIndex (0,2,3),true,(184249/500000)⟩⟩,
   .regular ⟨.polynomial 25,[2, 71, 65],⟨areaIndex (1,2,3),true,(84321/250000)⟩⟩, .regular ⟨.polynomial 26,[61, 4, 52],⟨areaIndex (2,5,7),true,(66017/200000)⟩⟩,
   .regular ⟨.polynomial 27,[1, 0, 20, 67, 18],⟨areaIndex (1,2,7),true,(30271/200000)⟩⟩, .regular ⟨.polynomial 1,[21, 67, 76, 4, 49],⟨areaIndex (2,5,9),true,(6577/50000)⟩⟩,
   .regular ⟨.polynomial 2,[76, 69, 75, 5, 50],⟨areaIndex (3,5,7),true,(21921/125000)⟩⟩, .regular ⟨.polynomial 3,[77, 61, 27, 63, 24],⟨areaIndex (1,3,4),true,(124781/500000)⟩⟩,
   .regular ⟨.polynomial 4,[87, 64, 83, 27, 21],⟨areaIndex (0,3,4),true,(167107/1000000)⟩⟩, .regular ⟨.polynomial 28,[25, 12, 79, 67, 23],⟨areaIndex (1,5,8),true,(20357/200000)⟩⟩,
   .regular ⟨.polynomial 6,[9, 59, 68, 3, 17],⟨areaIndex (3,5,8),true,(130323/1000000)⟩⟩, .regular ⟨.polynomial 29,[2, 69, 15, 26, 85, 10, 24],⟨areaIndex (0,3,8),true,(163631/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(163631/1000000)⟩, ⟨areaIndex (3,5,8),true,(130323/1000000)⟩, ⟨areaIndex (1,5,8),true,(20357/200000)⟩,
   ⟨areaIndex (0,3,4),true,(167107/1000000)⟩, ⟨areaIndex (1,3,4),true,(124781/500000)⟩, ⟨areaIndex (3,5,7),true,(21921/125000)⟩,
   ⟨areaIndex (2,5,9),true,(6577/50000)⟩, ⟨areaIndex (1,2,7),true,(30271/200000)⟩, ⟨areaIndex (2,5,7),true,(66017/200000)⟩,
   ⟨areaIndex (1,2,3),true,(84321/250000)⟩, ⟨areaIndex (0,2,3),true,(184249/500000)⟩, ⟨areaIndex (2,3,5),true,(3513/5000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[11, 62, 6, 67, 74, 18, 29],⟨areaIndex (2,4,7),true,(116041/1000000)⟩⟩, .regular ⟨.polynomial 31,[96, 64, 83, 87, 95, 17, 60],⟨areaIndex (1,4,8),true,(47571/500000)⟩⟩,
   .regular ⟨.polynomial 32,[12, 65, 13, 88, 29, 18, 61],⟨areaIndex (2,4,8),true,(152201/1000000)⟩⟩, .regular ⟨.polynomial 12,[13, 65, 6, 72, 94, 68, 56],⟨areaIndex (0,7,9),true,(25429/200000)⟩⟩,
   .regular ⟨.polynomial 13,[13, 37, 86, 73, 32, 69, 30],⟨areaIndex (1,7,9),true,(147889/1000000)⟩⟩, .regular ⟨.polynomial 14,[73, 74, 35, 70, 16, 67, 58],⟨areaIndex (5,7,9),true,(77463/500000)⟩⟩,
   .regular ⟨.polynomial 33,[95, 2, 71],⟨areaIndex (0,3,9),true,(62629/200000)⟩⟩, .regular ⟨.polynomial 34,[14, 88, 82],⟨areaIndex (1,2,3),true,(67471/200000)⟩⟩,
   .regular ⟨.polynomial 15,[89, 3, 73],⟨areaIndex (1,3,9),true,(333889/1000000)⟩⟩, .regular ⟨.polynomial 35,[7, 11, 72],⟨areaIndex (1,4,5),true,(289927/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[85, 9, 77],⟨areaIndex (2,3,4),true,(302041/1000000)⟩⟩, .regular ⟨.polynomial 17,[8, 81, 74],⟨areaIndex (2,4,5),true,(338201/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(338201/1000000)⟩, ⟨areaIndex (2,3,4),true,(302041/1000000)⟩, ⟨areaIndex (1,4,5),true,(289927/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(333889/1000000)⟩, ⟨areaIndex (1,2,3),true,(67471/200000)⟩, ⟨areaIndex (0,3,9),true,(62629/200000)⟩,
   ⟨areaIndex (5,7,9),true,(77463/500000)⟩, ⟨areaIndex (1,7,9),true,(147889/1000000)⟩, ⟨areaIndex (0,7,9),true,(25429/200000)⟩,
   ⟨areaIndex (2,4,8),true,(152201/1000000)⟩, ⟨areaIndex (1,4,8),true,(47571/500000)⟩, ⟨areaIndex (2,4,7),true,(116041/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 19,[4],⟨areaIndex (1,2,5),true,(67471/200000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (2,4,5),false,(697959/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (2,3,4),false,(661799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[72, 78, 100, 101, 110, 19, 97],⟨areaIndex (1,3,8),true,(232857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[73, 79, 101, 102, 26, 5, 27],⟨areaIndex (2,3,8),true,(358111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[74, 80, 102, 103, 31, 16, 25],⟨areaIndex (2,7,8),true,(74859/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[75, 81, 103, 104, 107, 85, 23],⟨areaIndex (3,7,8),true,(102889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[75, 94, 100, 26, 6, 45],⟨areaIndex (2,5,7),false,(618707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[76, 95, 101, 27, 10, 8, 88],⟨areaIndex (4,5,7),true,(152247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[76, 22, 23, 5, 104, 95, 27],⟨areaIndex (2,8,9),true,(102063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 83, 4, 92, 11, 90, 89],⟨areaIndex (3,4,8),true,(124421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 84, 5, 93, 34, 28],⟨areaIndex (3,5,8),true,(13197/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(13197/100000)⟩, ⟨areaIndex (3,4,8),true,(124421/1000000)⟩, ⟨areaIndex (2,8,9),true,(102063/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(152247/1000000)⟩, ⟨areaIndex (2,5,7),false,(618707/1000000)⟩, ⟨areaIndex (3,7,8),true,(102889/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(74859/500000)⟩, ⟨areaIndex (2,3,8),true,(358111/1000000)⟩, ⟨areaIndex (1,3,8),true,(232857/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(661799/1000000)⟩, ⟨areaIndex (2,4,5),false,(697959/1000000)⟩, ⟨areaIndex (1,2,5),true,(67471/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[73, 86, 89, 91, 34, 115, 114],⟨areaIndex (0,2,7),true,(185313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[74, 87, 90, 92, 8, 22, 3],⟨areaIndex (2,7,8),true,(76249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[55, 20, 91, 31, 18, 13, 109],⟨areaIndex (1,2,7),true,(42491/250000)⟩⟩, .regular ⟨.polynomial 23,[8, 88],⟨areaIndex (2,3,5),true,(702739/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[3, 117, 103],⟨areaIndex (0,2,3),true,(371313/1000000)⟩⟩, .regular ⟨.polynomial 36,[29, 114, 5],⟨areaIndex (0,3,5),true,(388601/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[3, 111, 105],⟨areaIndex (1,2,3),true,(88991/250000)⟩⟩, .regular ⟨.polynomial 1,[18, 105, 114, 3, 87],⟨areaIndex (2,5,9),true,(69689/500000)⟩⟩,
   .regular ⟨.polynomial 37,[2, 98, 25, 100, 61],⟨areaIndex (0,3,4),true,(174737/1000000)⟩⟩, .regular ⟨.polynomial 2,[115, 108, 114, 5, 89],⟨areaIndex (3,5,7),true,(87693/500000)⟩⟩,
   .regular ⟨.polynomial 3,[116, 100, 25, 102, 63],⟨areaIndex (1,3,4),true,(127133/500000)⟩⟩, .regular ⟨.polynomial 28,[22, 11, 117, 105, 61],⟨areaIndex (1,5,8),true,(27807/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(27807/250000)⟩, ⟨areaIndex (1,3,4),true,(127133/500000)⟩, ⟨areaIndex (3,5,7),true,(87693/500000)⟩,
   ⟨areaIndex (0,3,4),true,(174737/1000000)⟩, ⟨areaIndex (2,5,9),true,(69689/500000)⟩, ⟨areaIndex (1,2,3),true,(88991/250000)⟩,
   ⟨areaIndex (0,3,5),true,(388601/1000000)⟩, ⟨areaIndex (0,2,3),true,(371313/1000000)⟩, ⟨areaIndex (2,3,5),true,(702739/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(42491/250000)⟩, ⟨areaIndex (2,7,8),true,(76249/500000)⟩, ⟨areaIndex (0,2,7),true,(185313/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 6,[8, 97, 106, 2, 16],⟨areaIndex (3,5,8),true,(65997/500000)⟩⟩, .regular ⟨.polynomial 29,[4, 107, 14, 64, 123, 9, 23],⟨areaIndex (0,3,8),true,(33331/200000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 100, 6, 105, 112, 17, 67],⟨areaIndex (2,4,7),true,(117483/1000000)⟩⟩, .regular ⟨.polynomial 31,[134, 102, 121, 125, 133, 16, 98],⟨areaIndex (1,4,8),true,(47641/500000)⟩⟩,
   .regular ⟨.polynomial 32,[11, 103, 12, 126, 67, 17, 99],⟨areaIndex (2,4,8),true,(152931/1000000)⟩⟩, .regular ⟨.polynomial 38,[12, 35, 11, 110, 68, 106, 67],⟨areaIndex (0,7,9),true,(131877/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[11, 36, 124, 111, 29, 107, 68],⟨areaIndex (1,7,9),true,(4923/31250)⟩⟩, .regular ⟨.polynomial 14,[111, 112, 31, 108, 15, 105, 28],⟨areaIndex (5,7,9),true,(39837/250000)⟩⟩,
   .regular ⟨.polynomial 33,[133, 2, 109],⟨areaIndex (0,3,9),true,(317877/1000000)⟩⟩, .regular ⟨.polynomial 15,[126, 2, 110],⟨areaIndex (1,3,9),true,(21471/62500)⟩⟩,
   .regular ⟨.polynomial 35,[6, 10, 109],⟨areaIndex (1,4,5),true,(29951/100000)⟩⟩, .regular ⟨.polynomial 16,[122, 8, 114],⟨areaIndex (2,3,4),true,(303483/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(303483/1000000)⟩, ⟨areaIndex (1,4,5),true,(29951/100000)⟩, ⟨areaIndex (1,3,9),true,(21471/62500)⟩,
   ⟨areaIndex (0,3,9),true,(317877/1000000)⟩, ⟨areaIndex (5,7,9),true,(39837/250000)⟩, ⟨areaIndex (1,7,9),true,(4923/31250)⟩,
   ⟨areaIndex (0,7,9),true,(131877/1000000)⟩, ⟨areaIndex (2,4,8),true,(152931/1000000)⟩, ⟨areaIndex (1,4,8),true,(47641/500000)⟩,
   ⟨areaIndex (2,4,7),true,(117483/1000000)⟩, ⟨areaIndex (0,3,8),true,(33331/200000)⟩, ⟨areaIndex (3,5,8),true,(65997/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 17,[7, 118, 111],⟨areaIndex (2,4,5),true,(338931/1000000)⟩⟩, .regular ⟨.polynomial 19,[18],⟨areaIndex (1,2,5),true,(88991/250000)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (2,4,5),false,(696517/1000000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (2,3,4),false,(661069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[109, 115, 137, 138, 147, 17, 134],⟨areaIndex (1,3,8),true,(116711/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[110, 116, 138, 139, 24, 5, 25],⟨areaIndex (2,3,8),true,(179781/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[111, 117, 139, 140, 143, 121, 20],⟨areaIndex (3,7,8),true,(102891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[111, 130, 136, 28, 5, 81],⟨areaIndex (2,5,7),false,(616213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[112, 131, 137, 29, 9, 7, 124],⟨areaIndex (4,5,7),true,(153629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[112, 20, 21, 4, 140, 131, 25],⟨areaIndex (2,8,9),true,(103933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 119, 32, 128, 10, 126, 125],⟨areaIndex (3,4,8),true,(62383/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 120, 33, 129, 31, 25],⟨areaIndex (3,5,8),true,(8283/62500)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(8283/62500)⟩, ⟨areaIndex (3,4,8),true,(62383/500000)⟩, ⟨areaIndex (2,8,9),true,(103933/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(153629/1000000)⟩, ⟨areaIndex (2,5,7),false,(616213/1000000)⟩, ⟨areaIndex (3,7,8),true,(102891/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(179781/500000)⟩, ⟨areaIndex (1,3,8),true,(116711/500000)⟩, ⟨areaIndex (2,3,4),false,(661069/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(696517/1000000)⟩, ⟨areaIndex (1,2,5),true,(88991/250000)⟩, ⟨areaIndex (2,4,5),true,(338931/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[109, 122, 125, 127, 31, 151, 150],⟨areaIndex (0,2,7),true,(185777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[110, 123, 126, 128, 7, 20, 3],⟨areaIndex (2,7,8),true,(154111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[91, 18, 127, 28, 31, 12, 145],⟨areaIndex (1,2,7),true,(177303/1000000)⟩⟩, .regular ⟨.polynomial 23,[8, 124],⟨areaIndex (2,3,5),true,(702741/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[3, 153, 139],⟨areaIndex (0,2,3),true,(371777/1000000)⟩⟩, .regular ⟨.polynomial 36,[27, 150, 5],⟨areaIndex (0,3,5),true,(392183/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[3, 147, 141],⟨areaIndex (1,2,3),true,(363303/1000000)⟩⟩, .regular ⟨.polynomial 1,[17, 141, 150, 3, 123],⟨areaIndex (2,5,9),true,(8867/62500)⟩⟩,
   .regular ⟨.polynomial 37,[2, 134, 23, 136, 97],⟨areaIndex (0,3,4),true,(35313/200000)⟩⟩, .regular ⟨.polynomial 2,[151, 144, 150, 5, 125],⟨areaIndex (3,5,7),true,(175387/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[152, 136, 24, 138, 99],⟨areaIndex (1,3,4),true,(127703/500000)⟩⟩, .regular ⟨.polynomial 28,[21, 11, 153, 141, 97],⟨areaIndex (1,5,8),true,(22831/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(22831/200000)⟩, ⟨areaIndex (1,3,4),true,(127703/500000)⟩, ⟨areaIndex (3,5,7),true,(175387/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(35313/200000)⟩, ⟨areaIndex (2,5,9),true,(8867/62500)⟩, ⟨areaIndex (1,2,3),true,(363303/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(392183/1000000)⟩, ⟨areaIndex (0,2,3),true,(371777/1000000)⟩, ⟨areaIndex (2,3,5),true,(702741/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(177303/1000000)⟩, ⟨areaIndex (2,7,8),true,(154111/1000000)⟩, ⟨areaIndex (0,2,7),true,(185777/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 29,[3, 142, 13, 99, 158, 8, 21],⟨areaIndex (0,3,8),true,(167383/1000000)⟩⟩, .regular ⟨.polynomial 30,[9, 135, 5, 140, 147, 16, 102],⟨areaIndex (2,4,7),true,(117941/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[169, 137, 156, 160, 168, 15, 133],⟨areaIndex (1,4,8),true,(47659/500000)⟩⟩, .regular ⟨.polynomial 32,[10, 138, 11, 161, 102, 16, 134],⟨areaIndex (2,4,8),true,(153089/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 32, 10, 145, 103, 141, 102],⟨areaIndex (0,7,9),true,(16767/125000)⟩⟩, .regular ⟨.polynomial 13,[10, 33, 159, 146, 27, 142, 103],⟨areaIndex (1,7,9),true,(162469/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[146, 147, 29, 143, 14, 140, 26],⟨areaIndex (5,7,9),true,(159627/1000000)⟩⟩, .regular ⟨.polynomial 33,[168, 2, 144],⟨areaIndex (0,3,9),true,(40017/125000)⟩⟩,
   .regular ⟨.polynomial 15,[161, 2, 145],⟨areaIndex (1,3,9),true,(348469/1000000)⟩⟩, .regular ⟨.polynomial 35,[6, 9, 144],⟨areaIndex (1,4,5),true,(302473/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[157, 8, 149],⟨areaIndex (2,3,4),true,(303941/1000000)⟩⟩, .regular ⟨.polynomial 17,[7, 153, 146],⟨areaIndex (2,4,5),true,(339089/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(339089/1000000)⟩, ⟨areaIndex (2,3,4),true,(303941/1000000)⟩, ⟨areaIndex (1,4,5),true,(302473/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(348469/1000000)⟩, ⟨areaIndex (0,3,9),true,(40017/125000)⟩, ⟨areaIndex (5,7,9),true,(159627/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(162469/1000000)⟩, ⟨areaIndex (0,7,9),true,(16767/125000)⟩, ⟨areaIndex (2,4,8),true,(153089/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(47659/500000)⟩, ⟨areaIndex (2,4,7),true,(117941/1000000)⟩, ⟨areaIndex (0,3,8),true,(167383/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 19,[17],⟨areaIndex (1,2,5),true,(363303/1000000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (2,4,5),false,(696059/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (2,3,4),false,(660911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[144, 150, 172, 173, 182, 16, 169],⟨areaIndex (1,3,8),true,(233559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[145, 151, 173, 174, 23, 5, 24],⟨areaIndex (2,3,8),true,(71993/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[145, 164, 170, 26, 4, 115],⟨areaIndex (2,5,7),false,(615229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[146, 165, 171, 27, 8, 6, 158],⟨areaIndex (4,5,7),true,(154047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[146, 31, 19, 3, 174, 165, 23],⟨areaIndex (2,8,9),true,(104527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 153, 30, 162, 9, 160, 159],⟨areaIndex (3,4,8),true,(62443/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 154, 31, 163, 29, 23],⟨areaIndex (3,5,8),true,(6637/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[143, 156, 159, 161, 29, 185, 184],⟨areaIndex (0,2,7),true,(185853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[144, 157, 160, 162, 6, 19, 3],⟨areaIndex (2,7,8),true,(77301/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(77301/500000)⟩, ⟨areaIndex (0,2,7),true,(185853/1000000)⟩, ⟨areaIndex (3,5,8),true,(6637/50000)⟩,
   ⟨areaIndex (3,4,8),true,(62443/500000)⟩, ⟨areaIndex (2,8,9),true,(104527/1000000)⟩, ⟨areaIndex (4,5,7),true,(154047/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(615229/1000000)⟩, ⟨areaIndex (2,3,8),true,(71993/200000)⟩, ⟨areaIndex (1,3,8),true,(233559/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(660911/1000000)⟩, ⟨areaIndex (2,4,5),false,(696059/1000000)⟩, ⟨areaIndex (1,2,5),true,(363303/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[125, 17, 161, 26, 29, 11, 179],⟨areaIndex (1,2,7),true,(22469/125000)⟩⟩, .regular ⟨.polynomial 24,[2, 186, 172],⟨areaIndex (0,2,3),true,(371853/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[25, 183, 4],⟨areaIndex (0,3,5),true,(393123/1000000)⟩⟩, .regular ⟨.polynomial 25,[2, 180, 174],⟨areaIndex (1,2,3),true,(45719/125000)⟩⟩,
   .regular ⟨.polynomial 1,[15, 174, 183, 36, 156],⟨areaIndex (2,5,9),true,(17857/125000)⟩⟩, .regular ⟨.polynomial 37,[2, 167, 21, 169, 130],⟨areaIndex (0,3,4),true,(88583/500000)⟩⟩,
   .regular ⟨.polynomial 3,[184, 168, 21, 170, 131],⟨areaIndex (1,3,4),true,(255989/1000000)⟩⟩, .regular ⟨.polynomial 28,[18, 9, 185, 173, 129],⟨areaIndex (1,5,8),true,(7207/62500)⟩⟩,
   .regular ⟨.polynomial 29,[2, 174, 11, 131, 190, 40, 18],⟨areaIndex (0,3,8),true,(167621/1000000)⟩⟩, .regular ⟨.polynomial 30,[41, 167, 4, 172, 179, 14, 134],⟨areaIndex (2,4,7),true,(118107/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[201, 169, 188, 192, 200, 13, 165],⟨areaIndex (1,4,8),true,(95331/1000000)⟩⟩, .regular ⟨.polynomial 32,[9, 170, 43, 193, 134, 14, 166],⟨areaIndex (2,4,8),true,(30627/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(30627/200000)⟩, ⟨areaIndex (1,4,8),true,(95331/1000000)⟩, ⟨areaIndex (2,4,7),true,(118107/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(167621/1000000)⟩, ⟨areaIndex (1,5,8),true,(7207/62500)⟩, ⟨areaIndex (1,3,4),true,(255989/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(88583/500000)⟩, ⟨areaIndex (2,5,9),true,(17857/125000)⟩, ⟨areaIndex (1,2,3),true,(45719/125000)⟩,
   ⟨areaIndex (0,3,5),true,(393123/1000000)⟩, ⟨areaIndex (0,2,3),true,(371853/1000000)⟩, ⟨areaIndex (1,2,7),true,(22469/125000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 38,[10, 29, 9, 177, 135, 173, 134],⟨areaIndex (0,7,9),true,(3359/25000)⟩⟩, .regular ⟨.polynomial 13,[9, 30, 191, 178, 24, 174, 135],⟨areaIndex (1,7,9),true,(40941/250000)⟩⟩,
   .regular ⟨.polynomial 14,[178, 179, 26, 175, 46, 172, 23],⟨areaIndex (5,7,9),true,(159687/1000000)⟩⟩, .regular ⟨.polynomial 33,[200, 2, 176],⟨areaIndex (0,3,9),true,(8009/25000)⟩⟩,
   .regular ⟨.polynomial 15,[193, 2, 177],⟨areaIndex (1,3,9),true,(87441/250000)⟩⟩, .regular ⟨.polynomial 35,[6, 9, 176],⟨areaIndex (1,4,5),true,(303643/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[189, 8, 181],⟨areaIndex (2,3,4),true,(304107/1000000)⟩⟩, .regular ⟨.polynomial 17,[7, 185, 178],⟨areaIndex (2,4,5),true,(67827/200000)⟩⟩,
   .regular ⟨.polynomial 19,[16],⟨areaIndex (1,2,5),true,(45719/125000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (2,4,5),false,(695893/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (2,3,4),false,(132173/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[176, 182, 204, 205, 214, 16, 201],⟨areaIndex (1,3,8),true,(233629/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(233629/1000000)⟩, ⟨areaIndex (2,3,4),false,(132173/200000)⟩, ⟨areaIndex (2,4,5),false,(695893/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(45719/125000)⟩, ⟨areaIndex (2,4,5),true,(67827/200000)⟩, ⟨areaIndex (2,3,4),true,(304107/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(303643/1000000)⟩, ⟨areaIndex (1,3,9),true,(87441/250000)⟩, ⟨areaIndex (0,3,9),true,(8009/25000)⟩,
   ⟨areaIndex (5,7,9),true,(159687/1000000)⟩, ⟨areaIndex (1,7,9),true,(40941/250000)⟩, ⟨areaIndex (0,7,9),true,(3359/25000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[177, 183, 205, 206, 22, 5, 56],⟨areaIndex (2,3,8),true,(360101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[177, 196, 202, 24, 4, 147],⟨areaIndex (2,5,7),false,(614901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[178, 197, 203, 25, 8, 6, 190],⟨areaIndex (4,5,7),true,(15421/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[178, 29, 19, 3, 206, 197, 22],⟨areaIndex (2,8,9),true,(104763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 185, 28, 194, 9, 192, 191],⟨areaIndex (3,4,8),true,(1952/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 186, 29, 195, 61, 55],⟨areaIndex (3,5,8),true,(132811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[175, 188, 191, 193, 28, 217, 216],⟨areaIndex (0,2,7),true,(92933/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[176, 189, 192, 194, 6, 19, 3],⟨areaIndex (2,7,8),true,(15479/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[157, 17, 193, 58, 28, 11, 211],⟨areaIndex (1,2,7),true,(90279/500000)⟩⟩, .regular ⟨.polynomial 24,[2, 218, 204],⟨areaIndex (0,2,3),true,(185933/500000)⟩⟩,
   .regular ⟨.polynomial 36,[25, 215, 4],⟨areaIndex (0,3,5),true,(49179/125000)⟩⟩, .regular ⟨.polynomial 25,[2, 212, 206],⟨areaIndex (1,2,3),true,(183279/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(183279/500000)⟩, ⟨areaIndex (0,3,5),true,(49179/125000)⟩, ⟨areaIndex (0,2,3),true,(185933/500000)⟩,
   ⟨areaIndex (1,2,7),true,(90279/500000)⟩, ⟨areaIndex (2,7,8),true,(15479/100000)⟩, ⟨areaIndex (0,2,7),true,(92933/500000)⟩,
   ⟨areaIndex (3,5,8),true,(132811/1000000)⟩, ⟨areaIndex (3,4,8),true,(1952/15625)⟩, ⟨areaIndex (2,8,9),true,(104763/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(15421/100000)⟩, ⟨areaIndex (2,5,7),false,(614901/1000000)⟩, ⟨areaIndex (2,3,8),true,(360101/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 1,[15, 206, 215, 68, 188],⟨areaIndex (2,5,9),true,(8949/62500)⟩⟩, .regular ⟨.polynomial 37,[2, 199, 21, 201, 162],⟨areaIndex (0,3,4),true,(88651/500000)⟩⟩,
   .regular ⟨.polynomial 3,[216, 200, 21, 202, 163],⟨areaIndex (1,3,4),true,(128071/500000)⟩⟩, .regular ⟨.polynomial 28,[18, 9, 217, 205, 161],⟨areaIndex (1,5,8),true,(115699/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[2, 206, 11, 163, 222, 72, 18],⟨areaIndex (0,3,8),true,(10481/62500)⟩⟩, .regular ⟨.polynomial 30,[73, 199, 4, 204, 211, 14, 166],⟨areaIndex (2,4,7),true,(23633/200000)⟩⟩,
   .regular ⟨.polynomial 31,[233, 201, 220, 224, 232, 13, 197],⟨areaIndex (1,4,8),true,(19067/200000)⟩⟩, .regular ⟨.polynomial 32,[9, 202, 75, 225, 166, 14, 198],⟨areaIndex (2,4,8),true,(3063/20000)⟩⟩,
   .regular ⟨.polynomial 38,[10, 29, 9, 209, 167, 205, 166],⟨areaIndex (0,7,9),true,(134419/1000000)⟩⟩, .regular ⟨.polynomial 13,[9, 30, 223, 210, 24, 206, 167],⟨areaIndex (1,7,9),true,(82091/500000)⟩⟩,
   .regular ⟨.polynomial 14,[210, 211, 26, 207, 78, 204, 23],⟨areaIndex (5,7,9),true,(31941/200000)⟩⟩, .regular ⟨.polynomial 33,[232, 2, 208],⟨areaIndex (0,3,9),true,(320419/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(320419/1000000)⟩, ⟨areaIndex (5,7,9),true,(31941/200000)⟩, ⟨areaIndex (1,7,9),true,(82091/500000)⟩,
   ⟨areaIndex (0,7,9),true,(134419/1000000)⟩, ⟨areaIndex (2,4,8),true,(3063/20000)⟩, ⟨areaIndex (1,4,8),true,(19067/200000)⟩,
   ⟨areaIndex (2,4,7),true,(23633/200000)⟩, ⟨areaIndex (0,3,8),true,(10481/62500)⟩, ⟨areaIndex (1,5,8),true,(115699/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(128071/500000)⟩, ⟨areaIndex (0,3,4),true,(88651/500000)⟩, ⟨areaIndex (2,5,9),true,(8949/62500)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 15,[225, 2, 209],⟨areaIndex (1,3,9),true,(175091/500000)⟩⟩, .regular ⟨.polynomial 35,[6, 9, 208],⟨areaIndex (1,4,5),true,(152017/500000)⟩⟩,
   .regular ⟨.polynomial 16,[221, 8, 213],⟨areaIndex (2,3,4),true,(60833/200000)⟩⟩, .regular ⟨.polynomial 17,[7, 217, 210],⟨areaIndex (2,4,5),true,(6783/20000)⟩⟩,
   .regular ⟨.polynomial 19,[16],⟨areaIndex (1,2,5),true,(183279/500000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (2,4,5),false,(139167/200000)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (2,3,4),false,(13217/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[208, 214, 236, 237, 246, 16, 233],⟨areaIndex (1,3,8),true,(233647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[209, 215, 237, 238, 22, 5, 88],⟨areaIndex (2,3,8),true,(180073/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[209, 228, 234, 24, 4, 179],⟨areaIndex (2,5,7),false,(614793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[210, 229, 235, 25, 8, 6, 222],⟨areaIndex (4,5,7),true,(30853/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[210, 29, 19, 3, 238, 229, 22],⟨areaIndex (2,8,9),true,(104841/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(104841/1000000)⟩, ⟨areaIndex (4,5,7),true,(30853/200000)⟩, ⟨areaIndex (2,5,7),false,(614793/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(180073/500000)⟩, ⟨areaIndex (1,3,8),true,(233647/1000000)⟩, ⟨areaIndex (2,3,4),false,(13217/20000)⟩,
   ⟨areaIndex (2,4,5),false,(139167/200000)⟩, ⟨areaIndex (1,2,5),true,(183279/500000)⟩, ⟨areaIndex (2,4,5),true,(6783/20000)⟩,
   ⟨areaIndex (2,3,4),true,(60833/200000)⟩, ⟨areaIndex (1,4,5),true,(152017/500000)⟩, ⟨areaIndex (1,3,9),true,(175091/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 217, 28, 226, 9, 224, 223],⟨areaIndex (3,4,8),true,(124943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 218, 29, 227, 93, 87],⟨areaIndex (3,5,8),true,(66417/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[207, 220, 223, 225, 28, 249, 248],⟨areaIndex (0,2,7),true,(46467/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[208, 221, 224, 226, 6, 19, 3],⟨areaIndex (2,7,8),true,(38713/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[189, 17, 225, 90, 28, 11, 243],⟨areaIndex (1,2,7),true,(180823/1000000)⟩⟩, .regular ⟨.polynomial 24,[2, 250, 236],⟨areaIndex (0,2,3),true,(92967/250000)⟩⟩,
   .regular ⟨.polynomial 36,[25, 247, 4],⟨areaIndex (0,3,5),true,(39353/100000)⟩⟩, .regular ⟨.polynomial 25,[2, 244, 238],⟨areaIndex (1,2,3),true,(366823/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[15, 238, 247, 100, 220],⟨areaIndex (2,5,9),true,(35823/250000)⟩⟩, .regular ⟨.polynomial 37,[2, 231, 21, 233, 194],⟨areaIndex (0,3,4),true,(177343/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[248, 232, 21, 234, 195],⟨areaIndex (1,3,4),true,(256191/1000000)⟩⟩, .regular ⟨.polynomial 28,[18, 9, 249, 237, 193],⟨areaIndex (1,5,8),true,(57913/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(57913/500000)⟩, ⟨areaIndex (1,3,4),true,(256191/1000000)⟩, ⟨areaIndex (0,3,4),true,(177343/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(35823/250000)⟩, ⟨areaIndex (1,2,3),true,(366823/1000000)⟩, ⟨areaIndex (0,3,5),true,(39353/100000)⟩,
   ⟨areaIndex (0,2,3),true,(92967/250000)⟩, ⟨areaIndex (1,2,7),true,(180823/1000000)⟩, ⟨areaIndex (2,7,8),true,(38713/250000)⟩,
   ⟨areaIndex (0,2,7),true,(46467/250000)⟩, ⟨areaIndex (3,5,8),true,(66417/500000)⟩, ⟨areaIndex (3,4,8),true,(124943/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 29,[2, 238, 11, 195, 254, 104, 18],⟨areaIndex (0,3,8),true,(83861/500000)⟩⟩, .regular ⟨.polynomial 30,[105, 231, 4, 236, 243, 14, 198],⟨areaIndex (2,4,7),true,(14773/125000)⟩⟩,
   .regular ⟨.polynomial 31,[265, 233, 252, 256, 264, 13, 229],⟨areaIndex (1,4,8),true,(95337/1000000)⟩⟩, .regular ⟨.polynomial 32,[9, 234, 107, 257, 198, 14, 230],⟨areaIndex (2,4,8),true,(30631/200000)⟩⟩,
   .regular ⟨.polynomial 38,[10, 29, 9, 241, 199, 237, 198],⟨areaIndex (0,7,9),true,(134437/1000000)⟩⟩, .regular ⟨.polynomial 13,[9, 30, 255, 242, 24, 238, 199],⟨areaIndex (1,7,9),true,(82159/500000)⟩⟩,
   .regular ⟨.polynomial 14,[242, 243, 26, 239, 110, 236, 23],⟨areaIndex (5,7,9),true,(15971/100000)⟩⟩, .regular ⟨.polynomial 33,[264, 2, 240],⟨areaIndex (0,3,9),true,(320437/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[257, 2, 241],⟨areaIndex (1,3,9),true,(175159/500000)⟩⟩, .regular ⟨.polynomial 35,[6, 9, 240],⟨areaIndex (1,4,5),true,(304163/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[253, 8, 245],⟨areaIndex (2,3,4),true,(38023/125000)⟩⟩, .regular ⟨.polynomial 17,[7, 249, 242],⟨areaIndex (2,4,5),true,(67831/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(67831/200000)⟩, ⟨areaIndex (2,3,4),true,(38023/125000)⟩, ⟨areaIndex (1,4,5),true,(304163/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(175159/500000)⟩, ⟨areaIndex (0,3,9),true,(320437/1000000)⟩, ⟨areaIndex (5,7,9),true,(15971/100000)⟩,
   ⟨areaIndex (1,7,9),true,(82159/500000)⟩, ⟨areaIndex (0,7,9),true,(134437/1000000)⟩, ⟨areaIndex (2,4,8),true,(30631/200000)⟩,
   ⟨areaIndex (1,4,8),true,(95337/1000000)⟩, ⟨areaIndex (2,4,7),true,(14773/125000)⟩, ⟨areaIndex (0,3,8),true,(83861/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 19,[16],⟨areaIndex (1,2,5),true,(366823/1000000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (2,4,5),false,(86977/125000)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (2,3,4),false,(132169/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[240, 246, 268, 269, 278, 16, 265],⟨areaIndex (1,3,8),true,(233653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[241, 247, 269, 270, 22, 5, 120],⟨areaIndex (2,3,8),true,(360161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[241, 260, 266, 24, 4, 211],⟨areaIndex (2,5,7),false,(307379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[242, 261, 267, 25, 8, 6, 254],⟨areaIndex (4,5,7),true,(154283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[242, 29, 19, 3, 270, 261, 22],⟨areaIndex (2,8,9),true,(104867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 249, 28, 258, 9, 256, 255],⟨areaIndex (3,4,8),true,(124947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 250, 29, 259, 125, 119],⟨areaIndex (3,5,8),true,(66421/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[239, 252, 255, 257, 5, 18, 2],⟨areaIndex (2,7,8),true,(154873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[220, 16, 256, 121, 27, 10, 274],⟨areaIndex (1,2,7),true,(18091/100000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(18091/100000)⟩, ⟨areaIndex (2,7,8),true,(154873/1000000)⟩, ⟨areaIndex (3,5,8),true,(66421/500000)⟩,
   ⟨areaIndex (3,4,8),true,(124947/1000000)⟩, ⟨areaIndex (2,8,9),true,(104867/1000000)⟩, ⟨areaIndex (4,5,7),true,(154283/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(307379/500000)⟩, ⟨areaIndex (2,3,8),true,(360161/1000000)⟩, ⟨areaIndex (1,3,8),true,(233653/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(132169/200000)⟩, ⟨areaIndex (2,4,5),false,(86977/125000)⟩, ⟨areaIndex (1,2,5),true,(366823/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 36,[23, 277, 2],⟨areaIndex (0,3,5),true,(98391/250000)⟩⟩, .regular ⟨.polynomial 25,[1, 274, 268],⟨areaIndex (1,2,3),true,(36691/100000)⟩⟩,
   .regular ⟨.polynomial 1,[13, 268, 277, 130, 250],⟨areaIndex (2,5,9),true,(143327/1000000)⟩⟩, .regular ⟨.polynomial 37,[2, 261, 19, 263, 224],⟨areaIndex (0,3,4),true,(177357/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[278, 262, 19, 264, 225],⟨areaIndex (1,3,4),true,(256207/1000000)⟩⟩, .regular ⟨.polynomial 28,[16, 7, 279, 267, 223],⟨areaIndex (1,5,8),true,(28967/250000)⟩⟩,
   .regular ⟨.polynomial 29,[2, 268, 9, 225, 284, 134, 16],⟨areaIndex (0,3,8),true,(16773/100000)⟩⟩, .regular ⟨.polynomial 30,[135, 261, 4, 266, 273, 12, 228],⟨areaIndex (2,4,7),true,(118191/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[38, 263, 136, 286, 227, 11, 259],⟨areaIndex (2,4,8),true,(38289/250000)⟩⟩, .regular ⟨.polynomial 38,[39, 26, 8, 270, 228, 266, 227],⟨areaIndex (0,7,9),true,(67221/500000)⟩⟩,
   .regular ⟨.polynomial 14,[270, 271, 22, 267, 138, 264, 19],⟨areaIndex (5,7,9),true,(4991/31250)⟩⟩, .regular ⟨.polynomial 33,[292, 1, 268],⟨areaIndex (0,3,9),true,(160221/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(160221/500000)⟩, ⟨areaIndex (5,7,9),true,(4991/31250)⟩, ⟨areaIndex (0,7,9),true,(67221/500000)⟩,
   ⟨areaIndex (2,4,8),true,(38289/250000)⟩, ⟨areaIndex (2,4,7),true,(118191/1000000)⟩, ⟨areaIndex (0,3,8),true,(16773/100000)⟩,
   ⟨areaIndex (1,5,8),true,(28967/250000)⟩, ⟨areaIndex (1,3,4),true,(256207/1000000)⟩, ⟨areaIndex (0,3,4),true,(177357/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(143327/1000000)⟩, ⟨areaIndex (1,2,3),true,(36691/100000)⟩, ⟨areaIndex (0,3,5),true,(98391/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 16,[279, 4, 271],⟨areaIndex (2,3,4),true,(304191/1000000)⟩⟩, .regular ⟨.polynomial 17,[4, 275, 268],⟨areaIndex (2,4,5),true,(84789/250000)⟩⟩,
   .regular ⟨.polynomial 19,[12],⟨areaIndex (1,2,5),true,(36691/100000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (2,4,5),false,(695809/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (2,3,4),false,(165211/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[266, 272, 294, 295, 304, 12, 291],⟨areaIndex (1,3,8),true,(46731/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[267, 273, 295, 296, 48, 5, 146],⟨areaIndex (2,3,8),true,(180083/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[267, 286, 292, 19, 4, 237],⟨areaIndex (2,5,7),false,(307373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[267, 22, 14, 2, 295, 286, 17],⟨areaIndex (2,8,9),true,(839/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 274, 22, 283, 8, 281, 280],⟨areaIndex (3,4,8),true,(124949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 275, 23, 284, 150, 144],⟨areaIndex (3,5,8),true,(33211/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[264, 277, 280, 282, 4, 14, 2],⟨areaIndex (2,7,8),true,(154879/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(154879/1000000)⟩, ⟨areaIndex (3,5,8),true,(33211/250000)⟩, ⟨areaIndex (3,4,8),true,(124949/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(839/8000)⟩, ⟨areaIndex (2,5,7),false,(307373/500000)⟩, ⟨areaIndex (2,3,8),true,(180083/500000)⟩,
   ⟨areaIndex (1,3,8),true,(46731/200000)⟩, ⟨areaIndex (2,3,4),false,(165211/250000)⟩, ⟨areaIndex (2,4,5),false,(695809/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(36691/100000)⟩, ⟨areaIndex (2,4,5),true,(84789/250000)⟩, ⟨areaIndex (2,3,4),true,(304191/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[245, 13, 281, 146, 22, 9, 299],⟨areaIndex (1,2,7),true,(180939/1000000)⟩⟩, .regular ⟨.polynomial 36,[18, 302, 2],⟨areaIndex (0,3,5),true,(196787/500000)⟩⟩,
   .regular ⟨.polynomial 25,[1, 299, 293],⟨areaIndex (1,2,3),true,(366939/1000000)⟩⟩, .regular ⟨.polynomial 37,[1, 285, 15, 287, 248],⟨areaIndex (0,3,4),true,(88681/500000)⟩⟩,
   .regular ⟨.polynomial 28,[13, 5, 302, 290, 246],⟨areaIndex (1,5,8),true,(57941/500000)⟩⟩, .regular ⟨.polynomial 29,[1, 291, 7, 248, 307, 157, 13],⟨areaIndex (0,3,8),true,(167733/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[60, 285, 158, 308, 249, 8, 281],⟨areaIndex (2,4,8),true,(153157/1000000)⟩⟩, .regular ⟨.polynomial 13,[4, 20, 305, 292, 16, 288, 249],⟨areaIndex (1,7,9),true,(82189/500000)⟩⟩,
   .regular ⟨.polynomial 14,[292, 293, 18, 289, 160, 286, 15],⟨areaIndex (5,7,9),true,(159713/1000000)⟩⟩, .regular ⟨.polynomial 35,[54, 4, 288],⟨areaIndex (1,4,5),true,(304219/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[3, 296, 289],⟨areaIndex (2,4,5),true,(339157/1000000)⟩⟩, .regular ⟨.polynomial 39,[157, 292, 2],⟨areaIndex (3,5,9),true,(4281/10000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(4281/10000)⟩, ⟨areaIndex (2,4,5),true,(339157/1000000)⟩, ⟨areaIndex (1,4,5),true,(304219/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(159713/1000000)⟩, ⟨areaIndex (1,7,9),true,(82189/500000)⟩, ⟨areaIndex (2,4,8),true,(153157/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(167733/1000000)⟩, ⟨areaIndex (1,5,8),true,(57941/500000)⟩, ⟨areaIndex (0,3,4),true,(88681/500000)⟩,
   ⟨areaIndex (1,2,3),true,(366939/1000000)⟩, ⟨areaIndex (0,3,5),true,(196787/500000)⟩, ⟨areaIndex (1,2,7),true,(180939/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 19,[9],⟨areaIndex (1,2,5),true,(366939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[285, 304, 310, 12, 0, 255],⟨areaIndex (2,5,7),false,(307371/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[286, 305, 311, 13, 4, 3, 298],⟨areaIndex (4,5,7),true,(154291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[285, 294, 10, 60, 7, 293, 6],⟨areaIndex (7,8,9),true,(107769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 293, 16, 302, 168, 162],⟨areaIndex (3,5,8),true,(26569/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[262, 8, 298, 163, 14, 4, 316],⟨areaIndex (1,2,7),true,(180949/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 319, 1],⟨areaIndex (0,3,5),true,(196789/500000)⟩⟩, .regular ⟨.polynomial 25,[1, 316, 310],⟨areaIndex (1,2,3),true,(366949/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[181, 301, 4],⟨areaIndex (3,8,9),true,(15183/50000)⟩⟩, .regular ⟨.polynomial 1,[8, 311, 320, 173, 293],⟨areaIndex (2,5,9),true,(143343/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[174, 300, 0, 305, 312, 7, 267],⟨areaIndex (2,4,7),true,(59097/500000)⟩⟩, .regular ⟨.polynomial 13,[3, 14, 321, 308, 10, 304, 265],⟨areaIndex (1,7,9),true,(164383/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(164383/1000000)⟩, ⟨areaIndex (2,4,7),true,(59097/500000)⟩, ⟨areaIndex (2,5,9),true,(143343/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(15183/50000)⟩, ⟨areaIndex (1,2,3),true,(366949/1000000)⟩, ⟨areaIndex (0,3,5),true,(196789/500000)⟩,
   ⟨areaIndex (1,2,7),true,(180949/1000000)⟩, ⟨areaIndex (3,5,8),true,(26569/200000)⟩, ⟨areaIndex (7,8,9),true,(107769/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(154291/1000000)⟩, ⟨areaIndex (2,5,7),false,(307371/500000)⟩, ⟨areaIndex (1,2,5),true,(366939/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 15,[321, 0, 305],⟨areaIndex (1,3,9),true,(350383/1000000)⟩⟩, .regular ⟨.polynomial 16,[316, 2, 308],⟨areaIndex (2,3,4),true,(152097/500000)⟩⟩,
   .regular ⟨.polynomial 19,[6],⟨areaIndex (1,2,5),true,(366949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[300, 306, 328, 329, 81, 1, 179],⟨areaIndex (2,3,8),true,(360169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[273, 19, 309, 174, 8, 1, 327],⟨areaIndex (1,2,7),true,(22619/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(22619/125000)⟩, ⟨areaIndex (2,3,8),true,(360169/1000000)⟩, ⟨areaIndex (1,2,5),true,(366949/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(152097/500000)⟩, ⟨areaIndex (1,3,9),true,(350383/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(196789/500000)⟩, ⟨areaIndex (0,3,8),true,(167733/1000000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(366949/1000000)⟩, ⟨areaIndex (1,2,7),true,(22619/125000)⟩,
   ⟨areaIndex (1,3,9),true,(350383/1000000)⟩, ⟨areaIndex (1,7,9),true,(164383/1000000)⟩, ⟨areaIndex (2,3,4),true,(152097/500000)⟩,
   ⟨areaIndex (2,3,8),true,(360169/1000000)⟩, ⟨areaIndex (2,4,7),true,(59097/500000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,9),true,(4281/10000)⟩, ⟨areaIndex (3,8,9),true,(15183/50000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state24.contains) = true := by decide +kernel
  intro e he
  exact hb25 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppmmmStage0
