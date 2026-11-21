module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLLLL-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllllStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(697543/2000000)), ((21139/200000),(142701/500000)), ((506891/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(142701/500000)), ((60893/100000),(160893/200000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((209057/500000),(182147/250000)), ((212863/1000000),(8246/15625)), ((504801/1000000),(352143/500000)), ((477173/1000000),(854507/1000000)), ((71/100),(1)), ((119863/1000000),(680741/2000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (2,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(135054947593/250000000000)⟩, ⟨areaIndex (2,3,4),false,(214248443/250000000)⟩, ⟨areaIndex (1,4,8),false,(598591/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(83372869407/100000000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,5),false,(62416991313/100000000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(342301/500000)⟩,
   ⟨areaIndex (0,3,5),false,(342301/500000)⟩, ⟨areaIndex (0,1,4),false,(142701/500000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(75152927271/400000000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(16627130593/100000000000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(9207142993/50000000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(304055590831/500000000000)⟩,
   ⟨areaIndex (1,3,4),true,(357299/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(262656541917/2000000000000)⟩,
   ⟨areaIndex (0,5,7),true,(108775911069/1000000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(491908969643/1000000000000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(183482634643/500000000000)⟩,
   ⟨areaIndex (0,2,3),true,(183156195209/500000000000)⟩, ⟨areaIndex (0,1,8),true,(98272842713/1000000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,8) false false
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (135054947593/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (214248443/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,8) false false
      [((-1),[4, 11]), ((1),[1, 11]), ((1),[10]), ((-1),[1])] (598591/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (83372869407/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (62416991313/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (342301/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (342301/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (142701/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (75152927271/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,5) true true
      [((-1),[4, 5]), ((1),[3, 4]), ((1),[5]), ((-1),[])] (16627130593/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (9207142993/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (304055590831/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (357299/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (262656541917/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (108775911069/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (491908969643/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (183482634643/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (183156195209/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (98272842713/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 3 0 5 7 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 3 2 4 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 3 2 5 7 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 4 0 3 5 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 7 1 3 4 5

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 7 1 3 4 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,2,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,3,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,2,3,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,4,7,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,5,7,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (3,4,7,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (3,5,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def terms22 : SignedPoly := [((1),[(3,5,7),(0,3,5)]), ((-1023/1000),[(3,5,7)]), ((-1023/1000),[(0,3,7)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 7) (c := 1) (d := 0) (e := 5) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms23 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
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

def relation26 : Relation := .fan (0,2,3) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,2,8) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,2,3) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,5,8) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (3,4,7) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,2,3,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def terms35 : SignedPoly := [((1),[(0,3,5),(3,5,7)]), ((-1023/1000),[(0,3,5)]), ((-1023/1000),[(0,5,7)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 7) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation36 : Relation := .fan (1,2,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 3 5 0 2 4 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (0,3,4) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (1,2,7,8)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 2 3 4 5 7 9

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (2,3,4,7)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (2,4,7,9)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 3 5 1 2 4 8

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 4 7 1 2 3 5

def clause46 : Clause := [(relation46.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[38, 35, 14],⟨areaIndex (0,3,5),true,(19833/62500)⟩⟩, .regular ⟨.polynomial 1,[37, 34, 12],⟨areaIndex (0,5,9),true,(11791/40000)⟩⟩,
   .regular ⟨.polynomial 2,[49, 39, 46, 43, 12],⟨areaIndex (0,2,5),true,(74941/500000)⟩⟩, .regular ⟨.polynomial 3,[44, 20, 43, 23, 3],⟨areaIndex (0,2,7),true,(27801/250000)⟩⟩,
   .regular ⟨.polynomial 4,[29, 24, 28, 25, 5],⟨areaIndex (2,5,7),true,(19059/200000)⟩⟩, .regular ⟨.polynomial 5,[31, 22, 28, 25, 5],⟨areaIndex (2,3,7),true,(135483/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[52, 20, 44, 35, 15],⟨areaIndex (1,3,8),true,(6617/62500)⟩⟩, .regular ⟨.polynomial 7,[49, 21, 45, 32, 16],⟨areaIndex (2,3,8),true,(72019/500000)⟩⟩,
   .regular ⟨.polynomial 8,[38, 22, 1, 23, 12],⟨areaIndex (3,4,8),true,(4033/40000)⟩⟩, .regular ⟨.polynomial 9,[20, 55, 42, 38, 7, 37, 12],⟨areaIndex (0,5,7),true,(35477/250000)⟩⟩,
   .regular ⟨.polynomial 10,[30, 3, 27, 40, 29, 38, 17],⟨areaIndex (4,7,8),true,(29467/200000)⟩⟩, .regular ⟨.polynomial 11,[6, 4, 28, 40, 29, 39, 18],⟨areaIndex (5,7,8),true,(26683/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(26683/200000)⟩, ⟨areaIndex (4,7,8),true,(29467/200000)⟩, ⟨areaIndex (0,5,7),true,(35477/250000)⟩,
   ⟨areaIndex (3,4,8),true,(4033/40000)⟩, ⟨areaIndex (2,3,8),true,(72019/500000)⟩, ⟨areaIndex (1,3,8),true,(6617/62500)⟩,
   ⟨areaIndex (2,3,7),true,(135483/1000000)⟩, ⟨areaIndex (2,5,7),true,(19059/200000)⟩, ⟨areaIndex (0,2,7),true,(27801/250000)⟩,
   ⟨areaIndex (0,2,5),true,(74941/500000)⟩, ⟨areaIndex (0,5,9),true,(11791/40000)⟩, ⟨areaIndex (0,3,5),true,(19833/62500)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[11, 31, 26, 53, 50, 33, 13],⟨areaIndex (0,5,8),true,(163113/1000000)⟩⟩, .regular ⟨.polynomial 13,[28, 45, 40, 7, 42, 33, 18],⟨areaIndex (2,5,7),true,(96541/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[44, 31, 5, 46, 7, 34, 16],⟨areaIndex (2,3,7),true,(4473/31250)⟩⟩, .regular ⟨.polynomial 15,[11, 49, 32],⟨areaIndex (0,2,8),true,(74301/250000)⟩⟩,
   .regular ⟨.polynomial 16,[54, 3, 30],⟨areaIndex (0,3,5),true,(349113/1000000)⟩⟩, .regular ⟨.polynomial 17,[49, 45, 2],⟨areaIndex (1,2,3),true,(20571/62500)⟩⟩,
   .regular ⟨.polynomial 18,[38, 35, 7],⟨areaIndex (2,4,8),true,(66667/200000)⟩⟩, .regular ⟨.polynomial 19,[5, 36, 7],⟨areaIndex (2,5,8),true,(80739/250000)⟩⟩,
   .regular ⟨.polynomial 20,[11, 33, 9],⟨areaIndex (3,4,7),true,(8529/25000)⟩⟩, .regular ⟨.polynomial 21,[35, 34, 9],⟨areaIndex (3,5,7),true,(63883/200000)⟩⟩,
   .support 22 ⟨areaIndex (3,5,7), areaIndex (0,3,5), areaIndex (0,3,7), (1023/1000)⟩ [0, 31] ⟨areaIndex (0,3,7),true,(105659/1000000)⟩, .regular ⟨.polynomial 23,[5],⟨areaIndex (1,2,5),true,(20571/62500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(20571/62500)⟩, ⟨areaIndex (0,3,7),true,(105659/1000000)⟩, ⟨areaIndex (3,5,7),true,(63883/200000)⟩,
   ⟨areaIndex (3,4,7),true,(8529/25000)⟩, ⟨areaIndex (2,5,8),true,(80739/250000)⟩, ⟨areaIndex (2,4,8),true,(66667/200000)⟩,
   ⟨areaIndex (1,2,3),true,(20571/62500)⟩, ⟨areaIndex (0,3,5),true,(349113/1000000)⟩, ⟨areaIndex (0,2,8),true,(74301/250000)⟩,
   ⟨areaIndex (2,3,7),true,(4473/31250)⟩, ⟨areaIndex (2,5,7),true,(96541/1000000)⟩, ⟨areaIndex (0,5,8),true,(163113/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[30],⟨areaIndex (1,2,3),false,(62417/100000)⟩⟩, .regular ⟨.polynomial 24,[40],⟨areaIndex (2,3,5),false,(833729/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[51],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 25,[53],⟨areaIndex (2,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 25,[49],⟨areaIndex (2,3,4),false,(407929/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[38, 43, 16, 67, 70, 0, 50],⟨areaIndex (2,4,8),false,(129833/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[38, 41, 63, 20, 77, 6, 61],⟨areaIndex (1,2,7),true,(125077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[6, 16, 59, 0, 74, 15, 69],⟨areaIndex (0,7,8),true,(24927/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[3, 11, 52, 17, 79, 78, 77],⟨areaIndex (0,1,7),true,(104147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[4, 12, 53, 18, 9, 62, 60],⟨areaIndex (1,5,7),true,(256399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 13, 54, 19, 59, 55],⟨areaIndex (2,5,7),true,(22283/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[6, 26, 16, 27, 82, 81, 80],⟨areaIndex (0,1,8),true,(31803/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(31803/250000)⟩, ⟨areaIndex (2,5,7),true,(22283/200000)⟩, ⟨areaIndex (1,5,7),true,(256399/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(104147/1000000)⟩, ⟨areaIndex (0,7,8),true,(24927/200000)⟩, ⟨areaIndex (1,2,7),true,(125077/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(129833/250000)⟩, ⟨areaIndex (2,3,4),false,(407929/500000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(833729/1000000)⟩, ⟨areaIndex (1,2,3),false,(62417/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[7, 27, 17, 28, 33, 19, 73],⟨areaIndex (0,5,8),true,(204669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,5, true⟩,[8, 28, 18, 29, 11, 52],⟨areaIndex (3,5,8),false,(63309/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[12, 52, 18, 30, 64, 53],⟨areaIndex (3,4,8),true,(106139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[9, 28, 56, 59, 80, 23],⟨areaIndex (0,2,7),true,(14867/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[10, 29, 57, 60, 66, 32],⟨areaIndex (2,3,7),true,(18759/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[11, 30, 58, 61, 15, 56, 3],⟨areaIndex (3,5,7),false,(281019/500000)⟩⟩,
   .regular ⟨.polynomial 26,[2, 19, 1],⟨areaIndex (0,2,3),true,(374667/1000000)⟩⟩, .regular ⟨.polynomial 27,[3, 11, 60],⟨areaIndex (0,2,8),true,(336571/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[82, 7, 58],⟨areaIndex (0,3,5),true,(390669/1000000)⟩⟩, .regular ⟨.polynomial 28,[14, 73, 4],⟨areaIndex (1,2,3),true,(368149/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[11, 63, 34],⟨areaIndex (2,5,8),true,(33783/100000)⟩⟩, .regular ⟨.polynomial 30,[8, 60, 36],⟨areaIndex (3,4,7),true,(173237/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(173237/500000)⟩, ⟨areaIndex (2,5,8),true,(33783/100000)⟩, ⟨areaIndex (1,2,3),true,(368149/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(390669/1000000)⟩, ⟨areaIndex (0,2,8),true,(336571/1000000)⟩, ⟨areaIndex (0,2,3),true,(374667/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(281019/500000)⟩, ⟨areaIndex (2,3,7),true,(18759/125000)⟩, ⟨areaIndex (0,2,7),true,(14867/125000)⟩,
   ⟨areaIndex (3,4,8),true,(106139/1000000)⟩, ⟨areaIndex (3,5,8),false,(63309/200000)⟩, ⟨areaIndex (0,5,8),true,(204669/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 3,[89, 65, 4, 68, 18],⟨areaIndex (0,2,7),true,(62993/500000)⟩⟩, .regular ⟨.polynomial 4,[74, 69, 8, 70, 20],⟨areaIndex (2,5,7),true,(112981/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[96, 2, 89, 78, 55],⟨areaIndex (0,3,7),true,(117501/1000000)⟩⟩, .regular ⟨.polynomial 7,[8, 65, 89, 76, 60],⟨areaIndex (2,3,8),true,(145173/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[78, 66, 0, 67, 26],⟨areaIndex (3,4,8),true,(21273/200000)⟩⟩, .regular ⟨.polynomial 33,[97, 78, 8, 29, 57],⟨areaIndex (0,2,5),true,(5791/25000)⟩⟩,
   .regular ⟨.polynomial 10,[74, 47, 71, 84, 35, 82, 29],⟨areaIndex (4,7,8),true,(85957/500000)⟩⟩, .regular ⟨.polynomial 11,[5, 48, 72, 84, 8, 83, 30],⟨areaIndex (5,7,8),true,(160107/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[11, 37, 70, 97, 94, 77, 27],⟨areaIndex (0,5,8),true,(55609/250000)⟩⟩, .regular ⟨.polynomial 34,[8, 6, 16],⟨areaIndex (0,2,3),true,(393559/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[9, 26, 75],⟨areaIndex (0,2,8),true,(343621/1000000)⟩⟩, .regular ⟨.polynomial 16,[97, 2, 73],⟨areaIndex (0,3,5),true,(102109/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(102109/250000)⟩, ⟨areaIndex (0,2,8),true,(343621/1000000)⟩, ⟨areaIndex (0,2,3),true,(393559/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(55609/250000)⟩, ⟨areaIndex (5,7,8),true,(160107/1000000)⟩, ⟨areaIndex (4,7,8),true,(85957/500000)⟩,
   ⟨areaIndex (0,2,5),true,(5791/25000)⟩, ⟨areaIndex (3,4,8),true,(21273/200000)⟩, ⟨areaIndex (2,3,8),true,(145173/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(117501/1000000)⟩, ⟨areaIndex (2,5,7),true,(112981/1000000)⟩, ⟨areaIndex (0,2,7),true,(62993/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 18,[80, 77, 5],⟨areaIndex (2,4,8),true,(178957/500000)⟩⟩, .regular ⟨.polynomial 19,[11, 78, 5],⟨areaIndex (2,5,8),true,(45761/125000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 75, 7],⟨areaIndex (3,4,7),true,(371279/1000000)⟩⟩, .support 35 ⟨areaIndex (0,3,5), areaIndex (3,5,7), areaIndex (0,5,7), (1023/1000)⟩ [3, 21] ⟨areaIndex (0,5,7),true,(4601/25000)⟩,
   .regular ⟨.polynomial 23,[18],⟨areaIndex (1,2,5),true,(368149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[74, 79, 8, 103, 32, 93, 31],⟨areaIndex (1,7,8),true,(116711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[75, 80, 9, 104, 8, 91],⟨areaIndex (2,3,8),true,(147739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[75, 78, 100, 3, 114, 2, 98],⟨areaIndex (1,2,7),true,(130377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[43, 27, 96, 0, 32, 9, 106],⟨areaIndex (0,7,8),true,(138567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[40, 6, 89, 28, 116, 115, 114],⟨areaIndex (0,1,7),true,(20851/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[41, 7, 90, 29, 5, 99, 97],⟨areaIndex (1,5,7),true,(141201/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[42, 8, 91, 30, 45, 86],⟨areaIndex (3,5,7),false,(554749/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(554749/1000000)⟩, ⟨areaIndex (1,5,7),true,(141201/500000)⟩, ⟨areaIndex (0,1,7),true,(20851/200000)⟩,
   ⟨areaIndex (0,7,8),true,(138567/1000000)⟩, ⟨areaIndex (1,2,7),true,(130377/1000000)⟩, ⟨areaIndex (2,3,8),true,(147739/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(116711/1000000)⟩, ⟨areaIndex (1,2,5),true,(368149/1000000)⟩, ⟨areaIndex (0,5,7),true,(4601/25000)⟩,
   ⟨areaIndex (3,4,7),true,(371279/1000000)⟩, ⟨areaIndex (2,5,8),true,(45761/125000)⟩, ⟨areaIndex (2,4,8),true,(178957/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[43, 19, 11, 5, 119, 118, 117],⟨areaIndex (0,1,8),true,(129627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[44, 20, 12, 6, 19, 13, 110],⟨areaIndex (0,5,8),true,(49891/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[48, 88, 12, 7, 100, 89],⟨areaIndex (3,4,8),true,(106877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[45, 20, 92, 95, 116, 16],⟨areaIndex (0,2,7),true,(127249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[46, 21, 93, 96, 102, 9],⟨areaIndex (2,3,7),true,(30147/200000)⟩⟩, .regular ⟨.polynomial 26,[1, 26, 0],⟨areaIndex (0,2,3),true,(79097/200000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 9, 95],⟨areaIndex (0,2,8),true,(11213/31250)⟩⟩, .regular ⟨.polynomial 0,[117, 5, 93],⟨areaIndex (0,3,5),true,(87091/200000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 108, 3],⟨areaIndex (1,2,3),true,(11691/31250)⟩⟩, .regular ⟨.polynomial 36,[13, 15, 98],⟨areaIndex (1,2,8),true,(42511/125000)⟩⟩,
   .regular ⟨.polynomial 30,[7, 95, 27],⟨areaIndex (3,4,7),true,(371791/1000000)⟩⟩, .regular ⟨.polynomial 3,[124, 100, 4, 103, 53],⟨areaIndex (0,2,7),true,(12997/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(12997/100000)⟩, ⟨areaIndex (3,4,7),true,(371791/1000000)⟩, ⟨areaIndex (1,2,8),true,(42511/125000)⟩,
   ⟨areaIndex (1,2,3),true,(11691/31250)⟩, ⟨areaIndex (0,3,5),true,(87091/200000)⟩, ⟨areaIndex (0,2,8),true,(11213/31250)⟩,
   ⟨areaIndex (0,2,3),true,(79097/200000)⟩, ⟨areaIndex (2,3,7),true,(30147/200000)⟩, ⟨areaIndex (0,2,7),true,(127249/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(106877/1000000)⟩, ⟨areaIndex (0,5,8),true,(49891/200000)⟩, ⟨areaIndex (0,1,8),true,(129627/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 37,[3, 105, 19, 110, 58],⟨areaIndex (1,2,4),true,(389077/1000000)⟩⟩, .regular ⟨.polynomial 38,[0, 102, 3, 105, 55],⟨areaIndex (1,2,7),true,(8161/62500)⟩⟩,
   .regular ⟨.polynomial 4,[111, 106, 9, 107, 57],⟨areaIndex (2,5,7),true,(11313/100000)⟩⟩, .regular ⟨.polynomial 31,[133, 4, 126, 115, 92],⟨areaIndex (0,3,7),true,(122349/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[10, 102, 126, 113, 97],⟨areaIndex (2,3,8),true,(148001/1000000)⟩⟩, .regular ⟨.polynomial 32,[115, 103, 0, 104, 63],⟨areaIndex (3,4,8),true,(106929/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[134, 115, 10, 25, 94],⟨areaIndex (0,2,5),true,(269697/1000000)⟩⟩, .regular ⟨.polynomial 10,[111, 84, 108, 121, 30, 119, 66],⟨areaIndex (4,7,8),true,(21947/125000)⟩⟩,
   .regular ⟨.polynomial 11,[5, 85, 109, 121, 30, 120, 67],⟨areaIndex (5,7,8),true,(82171/500000)⟩⟩, .regular ⟨.polynomial 12,[13, 32, 107, 134, 131, 114, 64],⟨areaIndex (0,5,8),true,(253853/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[124, 111, 4, 8, 87, 114, 96],⟨areaIndex (2,3,7),true,(150797/1000000)⟩⟩, .regular ⟨.polynomial 39,[136, 109, 34, 15, 16, 110, 69],⟨areaIndex (0,4,8),true,(29943/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(29943/100000)⟩, ⟨areaIndex (2,3,7),true,(150797/1000000)⟩, ⟨areaIndex (0,5,8),true,(253853/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(82171/500000)⟩, ⟨areaIndex (4,7,8),true,(21947/125000)⟩, ⟨areaIndex (0,2,5),true,(269697/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(106929/1000000)⟩, ⟨areaIndex (2,3,8),true,(148001/1000000)⟩, ⟨areaIndex (0,3,7),true,(122349/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(11313/100000)⟩, ⟨areaIndex (1,2,7),true,(8161/62500)⟩, ⟨areaIndex (1,2,4),true,(389077/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 34,[12, 8, 1],⟨areaIndex (0,2,3),true,(100779/250000)⟩⟩, .regular ⟨.polynomial 15,[13, 28, 114],⟨areaIndex (0,2,8),true,(361537/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[136, 4, 112],⟨areaIndex (0,3,5),true,(439853/1000000)⟩⟩, .regular ⟨.polynomial 17,[13, 127, 4],⟨areaIndex (1,2,3),true,(374373/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[120, 117, 8],⟨areaIndex (2,4,8),true,(45197/125000)⟩⟩, .regular ⟨.polynomial 19,[14, 118, 8],⟨areaIndex (2,5,8),true,(46309/125000)⟩⟩,
   .regular ⟨.polynomial 20,[12, 115, 10],⟨areaIndex (3,4,7),true,(75101/200000)⟩⟩, .support 35 ⟨areaIndex (0,3,5), areaIndex (3,5,7), areaIndex (0,5,7), (1023/1000)⟩ [4, 31] ⟨areaIndex (0,5,7),true,(20133/100000)⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (1,2,5),true,(374373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[114, 119, 11, 143, 35, 133, 34],⟨areaIndex (1,7,8),true,(60129/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[115, 120, 12, 144, 9, 131],⟨areaIndex (2,3,8),true,(74519/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[115, 118, 140, 3, 154, 2, 138],⟨areaIndex (1,2,7),true,(131223/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(131223/1000000)⟩, ⟨areaIndex (2,3,8),true,(74519/500000)⟩, ⟨areaIndex (1,7,8),true,(60129/500000)⟩,
   ⟨areaIndex (1,2,5),true,(374373/1000000)⟩, ⟨areaIndex (0,5,7),true,(20133/100000)⟩, ⟨areaIndex (3,4,7),true,(75101/200000)⟩,
   ⟨areaIndex (2,5,8),true,(46309/125000)⟩, ⟨areaIndex (2,4,8),true,(45197/125000)⟩, ⟨areaIndex (1,2,3),true,(374373/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(439853/1000000)⟩, ⟨areaIndex (0,2,8),true,(361537/1000000)⟩, ⟨areaIndex (0,2,3),true,(100779/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[83, 13, 136, 0, 35, 10, 146],⟨areaIndex (0,7,8),true,(7093/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[80, 6, 129, 14, 156, 155, 154],⟨areaIndex (0,1,7),true,(52133/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[81, 7, 130, 15, 5, 139, 137],⟨areaIndex (1,5,7),true,(143313/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[82, 8, 131, 16, 136, 132],⟨areaIndex (2,5,7),true,(14143/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[83, 22, 11, 5, 159, 158, 157],⟨areaIndex (0,1,8),true,(129999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[84, 23, 12, 6, 22, 14, 150],⟨areaIndex (0,5,8),true,(134939/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[88, 128, 12, 7, 140, 129],⟨areaIndex (3,4,8),true,(1674/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[85, 23, 132, 135, 156, 17],⟨areaIndex (0,2,7),true,(130457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[86, 24, 133, 136, 142, 9],⟨areaIndex (2,3,7),true,(18871/125000)⟩⟩, .regular ⟨.polynomial 26,[1, 29, 0],⟨areaIndex (0,2,3),true,(201887/500000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 9, 135],⟨areaIndex (0,2,8),true,(365317/1000000)⟩⟩, .regular ⟨.polynomial 40,[157, 23, 4],⟨areaIndex (0,3,4),true,(249783/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(249783/500000)⟩, ⟨areaIndex (0,2,8),true,(365317/1000000)⟩, ⟨areaIndex (0,2,3),true,(201887/500000)⟩,
   ⟨areaIndex (2,3,7),true,(18871/125000)⟩, ⟨areaIndex (0,2,7),true,(130457/1000000)⟩, ⟨areaIndex (3,4,8),true,(1674/15625)⟩,
   ⟨areaIndex (0,5,8),true,(134939/500000)⟩, ⟨areaIndex (0,1,8),true,(129999/1000000)⟩, ⟨areaIndex (2,5,7),true,(14143/125000)⟩,
   ⟨areaIndex (1,5,7),true,(143313/500000)⟩, ⟨areaIndex (0,1,7),true,(52133/500000)⟩, ⟨areaIndex (0,7,8),true,(7093/50000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 0,[158, 6, 134],⟨areaIndex (0,3,5),true,(227939/500000)⟩⟩, .regular ⟨.polynomial 28,[13, 149, 4],⟨areaIndex (1,2,3),true,(375191/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[14, 16, 139],⟨areaIndex (1,2,8),true,(344481/1000000)⟩⟩, .regular ⟨.polynomial 29,[11, 140, 30],⟨areaIndex (2,5,8),true,(185243/500000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 137, 32],⟨areaIndex (3,4,7),true,(11741/31250)⟩⟩, .regular ⟨.polynomial 3,[166, 142, 6, 145, 95],⟨areaIndex (0,2,7),true,(65567/500000)⟩⟩,
   .regular ⟨.polynomial 37,[4, 147, 21, 152, 100],⟨areaIndex (1,2,4),true,(394497/1000000)⟩⟩, .regular ⟨.polynomial 38,[0, 144, 4, 147, 97],⟨areaIndex (1,2,7),true,(132333/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[153, 148, 11, 149, 99],⟨areaIndex (2,5,7),true,(113183/1000000)⟩⟩, .regular ⟨.polynomial 31,[175, 4, 9, 157, 134],⟨areaIndex (0,3,7),true,(15487/125000)⟩⟩,
   .regular ⟨.polynomial 7,[12, 144, 168, 155, 139],⟨areaIndex (2,3,8),true,(149127/1000000)⟩⟩, .regular ⟨.polynomial 32,[157, 145, 0, 146, 105],⟨areaIndex (3,4,8),true,(53577/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(53577/500000)⟩, ⟨areaIndex (2,3,8),true,(149127/1000000)⟩, ⟨areaIndex (0,3,7),true,(15487/125000)⟩,
   ⟨areaIndex (2,5,7),true,(113183/1000000)⟩, ⟨areaIndex (1,2,7),true,(132333/1000000)⟩, ⟨areaIndex (1,2,4),true,(394497/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(65567/500000)⟩, ⟨areaIndex (3,4,7),true,(11741/31250)⟩, ⟨areaIndex (2,5,8),true,(185243/500000)⟩,
   ⟨areaIndex (1,2,8),true,(344481/1000000)⟩, ⟨areaIndex (1,2,3),true,(375191/1000000)⟩, ⟨areaIndex (0,3,5),true,(227939/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 33,[176, 157, 11, 27, 136],⟨areaIndex (0,2,5),true,(141059/500000)⟩⟩, .regular ⟨.polynomial 10,[153, 126, 150, 163, 32, 161, 108],⟨areaIndex (4,7,8),true,(88061/500000)⟩⟩,
   .regular ⟨.polynomial 11,[5, 127, 151, 163, 10, 162, 109],⟨areaIndex (5,7,8),true,(165007/1000000)⟩⟩, .regular ⟨.polynomial 14,[165, 152, 3, 7, 128, 155, 137],⟨areaIndex (2,3,7),true,(151161/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[177, 150, 35, 15, 17, 151, 110],⟨areaIndex (0,4,8),true,(38937/125000)⟩⟩, .regular ⟨.polynomial 34,[11, 7, 1],⟨areaIndex (0,2,3),true,(406191/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[12, 29, 155],⟨areaIndex (0,2,8),true,(182997/500000)⟩⟩, .regular ⟨.polynomial 17,[11, 167, 3],⟨areaIndex (1,2,3),true,(188247/500000)⟩⟩,
   .regular ⟨.polynomial 41,[12, 34, 157],⟨areaIndex (1,2,8),true,(345591/1000000)⟩⟩, .regular ⟨.polynomial 18,[161, 158, 7],⟨areaIndex (2,4,8),true,(181061/500000)⟩⟩,
   .regular ⟨.polynomial 19,[13, 159, 7],⟨areaIndex (2,5,8),true,(37119/100000)⟩⟩, .regular ⟨.polynomial 20,[11, 156, 9],⟨areaIndex (3,4,7),true,(94069/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(94069/250000)⟩, ⟨areaIndex (2,5,8),true,(37119/100000)⟩, ⟨areaIndex (2,4,8),true,(181061/500000)⟩,
   ⟨areaIndex (1,2,8),true,(345591/1000000)⟩, ⟨areaIndex (1,2,3),true,(188247/500000)⟩, ⟨areaIndex (0,2,8),true,(182997/500000)⟩,
   ⟨areaIndex (0,2,3),true,(406191/1000000)⟩, ⟨areaIndex (0,4,8),true,(38937/125000)⟩, ⟨areaIndex (2,3,7),true,(151161/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(165007/1000000)⟩, ⟨areaIndex (4,7,8),true,(88061/500000)⟩, ⟨areaIndex (0,2,5),true,(141059/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 23,[4],⟨areaIndex (1,2,5),true,(188247/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[154, 159, 31, 183, 35, 173, 34],⟨areaIndex (1,7,8),true,(120833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[155, 160, 32, 184, 8, 171],⟨areaIndex (2,3,8),true,(29891/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[122, 11, 175, 19, 34, 8, 185],⟨areaIndex (0,7,8),true,(28527/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[119, 4, 168, 12, 195, 194, 193],⟨areaIndex (0,1,7),true,(6517/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[120, 5, 169, 13, 4, 178, 176],⟨areaIndex (1,5,7),true,(143929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[121, 6, 170, 14, 175, 171],⟨areaIndex (2,5,7),true,(113227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[122, 19, 9, 4, 198, 197, 196],⟨areaIndex (0,1,8),true,(130057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[123, 20, 10, 5, 19, 31, 189],⟨areaIndex (0,5,8),true,(278903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[127, 167, 10, 6, 179, 168],⟨areaIndex (3,4,8),true,(107219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[124, 20, 171, 174, 195, 15],⟨areaIndex (0,2,7),true,(26251/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[125, 21, 172, 175, 28, 14],⟨areaIndex (1,2,7),true,(33133/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(33133/250000)⟩, ⟨areaIndex (0,2,7),true,(26251/200000)⟩, ⟨areaIndex (3,4,8),true,(107219/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(278903/1000000)⟩, ⟨areaIndex (0,1,8),true,(130057/1000000)⟩, ⟨areaIndex (2,5,7),true,(113227/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(143929/500000)⟩, ⟨areaIndex (0,1,7),true,(6517/62500)⟩, ⟨areaIndex (0,7,8),true,(28527/200000)⟩,
   ⟨areaIndex (2,3,8),true,(29891/200000)⟩, ⟨areaIndex (1,7,8),true,(120833/1000000)⟩, ⟨areaIndex (1,2,5),true,(188247/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 26,[1, 26, 20],⟨areaIndex (0,2,3),true,(50789/125000)⟩⟩, .regular ⟨.polynomial 27,[2, 9, 174],⟨areaIndex (0,2,8),true,(36689/100000)⟩⟩,
   .regular ⟨.polynomial 40,[196, 21, 4],⟨areaIndex (0,3,4),true,(102343/200000)⟩⟩, .regular ⟨.polynomial 0,[197, 6, 173],⟨areaIndex (0,3,5),true,(464903/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[4, 188, 24],⟨areaIndex (1,2,3),true,(376693/1000000)⟩⟩, .regular ⟨.polynomial 36,[5, 15, 178],⟨areaIndex (1,2,8),true,(69273/200000)⟩⟩,
   .regular ⟨.polynomial 29,[11, 179, 27],⟨areaIndex (2,5,8),true,(185617/500000)⟩⟩, .regular ⟨.polynomial 30,[9, 176, 29],⟨areaIndex (3,4,7),true,(376341/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[205, 181, 6, 184, 134],⟨areaIndex (0,2,7),true,(16427/125000)⟩⟩, .regular ⟨.polynomial 37,[4, 186, 20, 191, 139],⟨areaIndex (1,2,4),true,(198297/500000)⟩⟩,
   .regular ⟨.polynomial 38,[0, 183, 4, 186, 136],⟨areaIndex (1,2,7),true,(66523/500000)⟩⟩, .regular ⟨.polynomial 31,[213, 3, 8, 195, 172],⟨areaIndex (0,3,7),true,(125279/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(125279/1000000)⟩, ⟨areaIndex (1,2,7),true,(66523/500000)⟩, ⟨areaIndex (1,2,4),true,(198297/500000)⟩,
   ⟨areaIndex (0,2,7),true,(16427/125000)⟩, ⟨areaIndex (3,4,7),true,(376341/1000000)⟩, ⟨areaIndex (2,5,8),true,(185617/500000)⟩,
   ⟨areaIndex (1,2,8),true,(69273/200000)⟩, ⟨areaIndex (1,2,3),true,(376693/1000000)⟩, ⟨areaIndex (0,3,5),true,(464903/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(102343/200000)⟩, ⟨areaIndex (0,2,8),true,(36689/100000)⟩, ⟨areaIndex (0,2,3),true,(50789/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 7,[11, 182, 206, 193, 177],⟨areaIndex (2,3,8),true,(4671/31250)⟩⟩, .regular ⟨.polynomial 32,[195, 183, 0, 184, 143],⟨areaIndex (3,4,8),true,(53611/500000)⟩⟩,
   .regular ⟨.polynomial 33,[214, 195, 10, 25, 174],⟨areaIndex (0,2,5),true,(287353/1000000)⟩⟩, .regular ⟨.polynomial 10,[191, 164, 188, 201, 29, 199, 146],⟨areaIndex (4,7,8),true,(176203/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[21, 165, 189, 201, 9, 200, 147],⟨areaIndex (5,7,8),true,(1321/8000)⟩⟩, .regular ⟨.polynomial 14,[203, 190, 3, 6, 166, 193, 175],⟨areaIndex (2,3,7),true,(151303/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[215, 188, 32, 14, 16, 189, 148],⟨areaIndex (0,4,8),true,(316029/1000000)⟩⟩, .regular ⟨.polynomial 34,[10, 7, 1],⟨areaIndex (0,2,3),true,(203999/500000)⟩⟩,
   .regular ⟨.polynomial 15,[11, 28, 193],⟨areaIndex (0,2,8),true,(367051/1000000)⟩⟩, .regular ⟨.polynomial 17,[10, 205, 3],⟨areaIndex (1,2,3),true,(377349/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[11, 32, 195],⟨areaIndex (1,2,8),true,(346879/1000000)⟩⟩, .regular ⟨.polynomial 18,[199, 196, 7],⟨areaIndex (2,4,8),true,(362203/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(362203/1000000)⟩, ⟨areaIndex (1,2,8),true,(346879/1000000)⟩, ⟨areaIndex (1,2,3),true,(377349/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(367051/1000000)⟩, ⟨areaIndex (0,2,3),true,(203999/500000)⟩, ⟨areaIndex (0,4,8),true,(316029/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(151303/1000000)⟩, ⟨areaIndex (5,7,8),true,(1321/8000)⟩, ⟨areaIndex (4,7,8),true,(176203/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(287353/1000000)⟩, ⟨areaIndex (3,4,8),true,(53611/500000)⟩, ⟨areaIndex (2,3,8),true,(4671/31250)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 19,[29, 197, 7],⟨areaIndex (2,5,8),true,(46419/125000)⟩⟩, .regular ⟨.polynomial 20,[11, 194, 9],⟨areaIndex (3,4,7),true,(15057/40000)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (1,2,5),true,(377349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[192, 197, 30, 221, 34, 211, 33],⟨areaIndex (1,7,8),true,(121001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[193, 198, 31, 222, 8, 209],⟨areaIndex (2,3,8),true,(149701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[160, 11, 213, 18, 33, 8, 223],⟨areaIndex (0,7,8),true,(28563/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[157, 4, 206, 12, 233, 232, 231],⟨areaIndex (0,1,7),true,(52137/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[158, 5, 207, 13, 4, 216, 214],⟨areaIndex (1,5,7),true,(144151/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[159, 6, 208, 14, 213, 209],⟨areaIndex (2,5,7),true,(113259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[160, 19, 9, 4, 236, 235, 234],⟨areaIndex (0,1,8),true,(130069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[161, 20, 10, 5, 19, 30, 227],⟨areaIndex (0,5,8),true,(283649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[165, 205, 10, 6, 217, 206],⟨areaIndex (3,4,8),true,(26817/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(26817/250000)⟩, ⟨areaIndex (0,5,8),true,(283649/1000000)⟩, ⟨areaIndex (0,1,8),true,(130069/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(113259/1000000)⟩, ⟨areaIndex (1,5,7),true,(144151/500000)⟩, ⟨areaIndex (0,1,7),true,(52137/500000)⟩,
   ⟨areaIndex (0,7,8),true,(28563/200000)⟩, ⟨areaIndex (2,3,8),true,(149701/1000000)⟩, ⟨areaIndex (1,7,8),true,(121001/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(377349/1000000)⟩, ⟨areaIndex (3,4,7),true,(15057/40000)⟩, ⟨areaIndex (2,5,8),true,(46419/125000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[162, 20, 209, 212, 233, 15],⟨areaIndex (0,2,7),true,(32861/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[163, 21, 210, 213, 27, 14],⟨areaIndex (1,2,7),true,(66569/500000)⟩⟩,
   .regular ⟨.polynomial 26,[1, 26, 20],⟨areaIndex (0,2,3),true,(204013/500000)⟩⟩, .regular ⟨.polynomial 27,[2, 9, 212],⟨areaIndex (0,2,8),true,(367259/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[234, 21, 4],⟨areaIndex (0,3,4),true,(516297/1000000)⟩⟩, .regular ⟨.polynomial 0,[235, 6, 211],⟨areaIndex (0,3,5),true,(469649/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[4, 226, 24],⟨areaIndex (1,2,3),true,(377441/1000000)⟩⟩, .regular ⟨.polynomial 36,[5, 15, 216],⟨areaIndex (1,2,8),true,(347139/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[11, 217, 27],⟨areaIndex (2,5,8),true,(46423/125000)⟩⟩, .regular ⟨.polynomial 30,[9, 214, 29],⟨areaIndex (3,4,7),true,(376471/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[243, 219, 6, 222, 172],⟨areaIndex (0,2,7),true,(65741/500000)⟩⟩, .regular ⟨.polynomial 37,[4, 224, 20, 229, 177],⟨areaIndex (1,2,4),true,(397471/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(397471/1000000)⟩, ⟨areaIndex (0,2,7),true,(65741/500000)⟩, ⟨areaIndex (3,4,7),true,(376471/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(46423/125000)⟩, ⟨areaIndex (1,2,8),true,(347139/1000000)⟩, ⟨areaIndex (1,2,3),true,(377441/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(469649/1000000)⟩, ⟨areaIndex (0,3,4),true,(516297/1000000)⟩, ⟨areaIndex (0,2,8),true,(367259/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(204013/500000)⟩, ⟨areaIndex (1,2,7),true,(66569/500000)⟩, ⟨areaIndex (0,2,7),true,(32861/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 38,[0, 221, 4, 224, 174],⟨areaIndex (1,2,7),true,(133341/1000000)⟩⟩, .regular ⟨.polynomial 31,[251, 3, 8, 233, 210],⟨areaIndex (0,3,7),true,(125781/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[11, 220, 244, 231, 215],⟨areaIndex (2,3,8),true,(29941/200000)⟩⟩, .regular ⟨.polynomial 32,[233, 221, 0, 222, 181],⟨areaIndex (3,4,8),true,(107269/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[252, 233, 10, 25, 212],⟨areaIndex (0,2,5),true,(144989/500000)⟩⟩, .regular ⟨.polynomial 10,[229, 202, 226, 239, 29, 237, 184],⟨areaIndex (4,7,8),true,(35243/200000)⟩⟩,
   .regular ⟨.polynomial 11,[21, 203, 227, 239, 9, 238, 185],⟨areaIndex (5,7,8),true,(165153/1000000)⟩⟩, .regular ⟨.polynomial 14,[241, 228, 3, 6, 204, 231, 213],⟨areaIndex (2,3,7),true,(151367/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[253, 226, 32, 14, 16, 227, 186],⟨areaIndex (0,4,8),true,(318209/1000000)⟩⟩, .regular ⟨.polynomial 34,[10, 7, 1],⟨areaIndex (0,2,3),true,(40863/100000)⟩⟩,
   .regular ⟨.polynomial 15,[11, 28, 231],⟨areaIndex (0,2,8),true,(367297/1000000)⟩⟩, .regular ⟨.polynomial 17,[10, 243, 3],⟨areaIndex (1,2,3),true,(94427/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(94427/250000)⟩, ⟨areaIndex (0,2,8),true,(367297/1000000)⟩, ⟨areaIndex (0,2,3),true,(40863/100000)⟩,
   ⟨areaIndex (0,4,8),true,(318209/1000000)⟩, ⟨areaIndex (2,3,7),true,(151367/1000000)⟩, ⟨areaIndex (5,7,8),true,(165153/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(35243/200000)⟩, ⟨areaIndex (0,2,5),true,(144989/500000)⟩, ⟨areaIndex (3,4,8),true,(107269/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(29941/200000)⟩, ⟨areaIndex (0,3,7),true,(125781/1000000)⟩, ⟨areaIndex (1,2,7),true,(133341/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 41,[11, 32, 233],⟨areaIndex (1,2,8),true,(173671/500000)⟩⟩, .regular ⟨.polynomial 18,[237, 234, 7],⟨areaIndex (2,4,8),true,(72443/200000)⟩⟩,
   .regular ⟨.polynomial 19,[29, 235, 7],⟨areaIndex (2,5,8),true,(92853/250000)⟩⟩, .regular ⟨.polynomial 20,[11, 232, 9],⟨areaIndex (3,4,7),true,(94121/250000)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (1,2,5),true,(94427/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[230, 235, 30, 259, 34, 249, 33],⟨areaIndex (1,7,8),true,(60531/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[231, 236, 31, 260, 8, 247],⟨areaIndex (2,3,8),true,(149787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[198, 11, 251, 18, 33, 8, 261],⟨areaIndex (0,7,8),true,(142859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[195, 4, 244, 12, 271, 270, 269],⟨areaIndex (0,1,7),true,(4171/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[196, 5, 245, 13, 4, 254, 252],⟨areaIndex (1,5,7),true,(36061/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[197, 6, 246, 14, 251, 247],⟨areaIndex (2,5,7),true,(113273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[198, 19, 9, 4, 274, 273, 272],⟨areaIndex (0,1,8),true,(130071/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(130071/1000000)⟩, ⟨areaIndex (2,5,7),true,(113273/1000000)⟩, ⟨areaIndex (1,5,7),true,(36061/125000)⟩,
   ⟨areaIndex (0,1,7),true,(4171/40000)⟩, ⟨areaIndex (0,7,8),true,(142859/1000000)⟩, ⟨areaIndex (2,3,8),true,(149787/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(60531/500000)⟩, ⟨areaIndex (1,2,5),true,(94427/250000)⟩, ⟨areaIndex (3,4,7),true,(94121/250000)⟩,
   ⟨areaIndex (2,5,8),true,(92853/250000)⟩, ⟨areaIndex (2,4,8),true,(72443/200000)⟩, ⟨areaIndex (1,2,8),true,(173671/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[199, 20, 10, 5, 19, 30, 265],⟨areaIndex (0,5,8),true,(143059/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[203, 243, 10, 6, 255, 244],⟨areaIndex (3,4,8),true,(21457/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[200, 20, 247, 250, 271, 15],⟨areaIndex (0,2,7),true,(4109/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[201, 21, 248, 251, 27, 14],⟨areaIndex (1,2,7),true,(66689/500000)⟩⟩,
   .regular ⟨.polynomial 27,[1, 8, 249],⟨areaIndex (0,2,8),true,(367347/1000000)⟩⟩, .regular ⟨.polynomial 40,[271, 20, 3],⟨areaIndex (0,3,4),true,(259247/500000)⟩⟩,
   .regular ⟨.polynomial 0,[272, 5, 248],⟨areaIndex (0,3,5),true,(236059/500000)⟩⟩, .regular ⟨.polynomial 28,[3, 263, 23],⟨areaIndex (1,2,3),true,(75549/200000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 14, 253],⟨areaIndex (1,2,8),true,(4343/12500)⟩⟩, .regular ⟨.polynomial 29,[10, 254, 26],⟨areaIndex (2,5,8),true,(185713/500000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 251, 28],⟨areaIndex (3,4,7),true,(753/2000)⟩⟩, .regular ⟨.polynomial 3,[280, 256, 6, 259, 209],⟨areaIndex (0,2,7),true,(131497/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(131497/1000000)⟩, ⟨areaIndex (3,4,7),true,(753/2000)⟩, ⟨areaIndex (2,5,8),true,(185713/500000)⟩,
   ⟨areaIndex (1,2,8),true,(4343/12500)⟩, ⟨areaIndex (1,2,3),true,(75549/200000)⟩, ⟨areaIndex (0,3,5),true,(236059/500000)⟩,
   ⟨areaIndex (0,3,4),true,(259247/500000)⟩, ⟨areaIndex (0,2,8),true,(367347/1000000)⟩, ⟨areaIndex (1,2,7),true,(66689/500000)⟩,
   ⟨areaIndex (0,2,7),true,(4109/31250)⟩, ⟨areaIndex (3,4,8),true,(21457/200000)⟩, ⟨areaIndex (0,5,8),true,(143059/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 37,[4, 261, 19, 266, 214],⟨areaIndex (1,2,4),true,(397837/1000000)⟩⟩, .regular ⟨.polynomial 38,[0, 258, 4, 261, 211],⟨areaIndex (1,2,7),true,(133461/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[288, 3, 8, 270, 247],⟨areaIndex (0,3,7),true,(25203/200000)⟩⟩, .regular ⟨.polynomial 33,[287, 268, 8, 22, 247],⟨areaIndex (0,2,5),true,(291299/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[264, 237, 261, 274, 26, 272, 219],⟨areaIndex (4,7,8),true,(176217/1000000)⟩⟩, .regular ⟨.polynomial 11,[18, 238, 262, 274, 7, 273, 220],⟨areaIndex (5,7,8),true,(82581/500000)⟩⟩,
   .regular ⟨.polynomial 14,[276, 263, 16, 4, 239, 266, 248],⟨areaIndex (2,3,7),true,(4731/31250)⟩⟩, .regular ⟨.polynomial 39,[288, 261, 29, 12, 14, 262, 221],⟨areaIndex (0,4,8),true,(159653/500000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 5, 1],⟨areaIndex (0,2,3),true,(51113/125000)⟩⟩, .regular ⟨.polynomial 15,[9, 25, 266],⟨areaIndex (0,2,8),true,(91839/250000)⟩⟩,
   .regular ⟨.polynomial 17,[8, 278, 3],⟨areaIndex (1,2,3),true,(377853/1000000)⟩⟩, .regular ⟨.polynomial 41,[9, 29, 268],⟨areaIndex (1,2,8),true,(347523/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(347523/1000000)⟩, ⟨areaIndex (1,2,3),true,(377853/1000000)⟩, ⟨areaIndex (0,2,8),true,(91839/250000)⟩,
   ⟨areaIndex (0,2,3),true,(51113/125000)⟩, ⟨areaIndex (0,4,8),true,(159653/500000)⟩, ⟨areaIndex (2,3,7),true,(4731/31250)⟩,
   ⟨areaIndex (5,7,8),true,(82581/500000)⟩, ⟨areaIndex (4,7,8),true,(176217/1000000)⟩, ⟨areaIndex (0,2,5),true,(291299/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(25203/200000)⟩, ⟨areaIndex (1,2,7),true,(133461/1000000)⟩, ⟨areaIndex (1,2,4),true,(397837/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 18,[272, 269, 7],⟨areaIndex (2,4,8),true,(362217/1000000)⟩⟩, .regular ⟨.polynomial 19,[26, 270, 7],⟨areaIndex (2,5,8),true,(74287/200000)⟩⟩,
   .regular ⟨.polynomial 20,[24, 267, 9],⟨areaIndex (3,4,7),true,(188251/500000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (1,2,5),true,(377853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[265, 270, 27, 294, 31, 284, 30],⟨areaIndex (1,7,8),true,(121087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[266, 271, 28, 295, 8, 282],⟨areaIndex (2,3,8),true,(2341/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[233, 11, 286, 16, 30, 8, 296],⟨areaIndex (0,7,8),true,(14287/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[230, 4, 279, 12, 3, 288, 286],⟨areaIndex (1,5,7),true,(288561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[231, 5, 280, 13, 285, 281],⟨areaIndex (2,5,7),true,(113279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[232, 31, 8, 3, 308, 307, 306],⟨areaIndex (0,1,8),true,(16259/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[233, 32, 9, 4, 18, 27, 299],⟨areaIndex (0,5,8),true,(287393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[237, 277, 9, 5, 289, 278],⟨areaIndex (3,4,8),true,(107293/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(107293/1000000)⟩, ⟨areaIndex (0,5,8),true,(287393/1000000)⟩, ⟨areaIndex (0,1,8),true,(16259/125000)⟩,
   ⟨areaIndex (2,5,7),true,(113279/1000000)⟩, ⟨areaIndex (1,5,7),true,(288561/1000000)⟩, ⟨areaIndex (0,7,8),true,(14287/100000)⟩,
   ⟨areaIndex (2,3,8),true,(2341/15625)⟩, ⟨areaIndex (1,7,8),true,(121087/1000000)⟩, ⟨areaIndex (1,2,5),true,(377853/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(188251/500000)⟩, ⟨areaIndex (2,5,8),true,(74287/200000)⟩, ⟨areaIndex (2,4,8),true,(362217/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[234, 19, 281, 284, 305, 14],⟨areaIndex (0,2,7),true,(131499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[235, 20, 282, 285, 24, 13],⟨areaIndex (1,2,7),true,(33369/250000)⟩⟩,
   .regular ⟨.polynomial 27,[1, 7, 283],⟨areaIndex (0,2,8),true,(367369/1000000)⟩⟩, .regular ⟨.polynomial 40,[305, 19, 3],⟨areaIndex (0,3,4),true,(519599/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[306, 5, 282],⟨areaIndex (0,3,5),true,(473393/1000000)⟩⟩, .regular ⟨.polynomial 28,[3, 297, 22],⟨areaIndex (1,2,3),true,(94467/250000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 13, 287],⟨areaIndex (1,2,8),true,(347563/1000000)⟩⟩, .regular ⟨.polynomial 29,[10, 288, 25],⟨areaIndex (2,5,8),true,(371441/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 285, 27],⟨areaIndex (3,4,7),true,(37651/100000)⟩⟩, .regular ⟨.polynomial 3,[314, 290, 6, 293, 243],⟨areaIndex (0,2,7),true,(131501/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[4, 295, 18, 300, 248],⟨areaIndex (1,2,4),true,(79597/200000)⟩⟩, .regular ⟨.polynomial 38,[0, 292, 4, 295, 245],⟨areaIndex (1,2,7),true,(133509/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(133509/1000000)⟩, ⟨areaIndex (1,2,4),true,(79597/200000)⟩, ⟨areaIndex (0,2,7),true,(131501/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(37651/100000)⟩, ⟨areaIndex (2,5,8),true,(371441/1000000)⟩, ⟨areaIndex (1,2,8),true,(347563/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(94467/250000)⟩, ⟨areaIndex (0,3,5),true,(473393/1000000)⟩, ⟨areaIndex (0,3,4),true,(519599/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(367369/1000000)⟩, ⟨areaIndex (1,2,7),true,(33369/250000)⟩, ⟨areaIndex (0,2,7),true,(131499/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 31,[322, 3, 8, 304, 281],⟨areaIndex (0,3,7),true,(31533/250000)⟩⟩, .regular ⟨.polynomial 33,[321, 302, 8, 21, 281],⟨areaIndex (0,2,5),true,(291959/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[17, 271, 295, 307, 6, 306, 253],⟨areaIndex (5,7,8),true,(33033/200000)⟩⟩, .regular ⟨.polynomial 14,[309, 296, 15, 3, 272, 299, 281],⟨areaIndex (2,3,7),true,(75701/500000)⟩⟩,
   .regular ⟨.polynomial 39,[321, 294, 27, 11, 13, 295, 254],⟨areaIndex (0,4,8),true,(159933/500000)⟩⟩, .regular ⟨.polynomial 34,[7, 4, 1],⟨areaIndex (0,2,3),true,(81807/200000)⟩⟩,
   .regular ⟨.polynomial 15,[8, 23, 299],⟨areaIndex (0,2,8),true,(367371/1000000)⟩⟩, .regular ⟨.polynomial 17,[7, 311, 3],⟨areaIndex (1,2,3),true,(377911/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[8, 27, 301],⟨areaIndex (1,2,8),true,(86899/250000)⟩⟩, .regular ⟨.polynomial 19,[24, 302, 6],⟨areaIndex (2,5,8),true,(92861/250000)⟩⟩,
   .regular ⟨.polynomial 23,[2],⟨areaIndex (1,2,5),true,(377911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[296, 301, 24, 325, 62, 315, 27],⟨areaIndex (1,7,8),true,(121097/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(121097/1000000)⟩, ⟨areaIndex (1,2,5),true,(377911/1000000)⟩, ⟨areaIndex (2,5,8),true,(92861/250000)⟩,
   ⟨areaIndex (1,2,8),true,(86899/250000)⟩, ⟨areaIndex (1,2,3),true,(377911/1000000)⟩, ⟨areaIndex (0,2,8),true,(367371/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(81807/200000)⟩, ⟨areaIndex (0,4,8),true,(159933/500000)⟩, ⟨areaIndex (2,3,7),true,(75701/500000)⟩,
   ⟨areaIndex (5,7,8),true,(33033/200000)⟩, ⟨areaIndex (0,2,5),true,(291959/1000000)⟩, ⟨areaIndex (0,3,7),true,(31533/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[297, 302, 25, 326, 6, 313],⟨areaIndex (2,3,8),true,(74921/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[264, 9, 317, 13, 27, 6, 327],⟨areaIndex (0,7,8),true,(142873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[265, 10, 318, 14, 317, 311, 305],⟨areaIndex (4,5,7),true,(6517/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[262, 18, 311, 11, 4, 320, 318],⟨areaIndex (1,5,7),true,(28859/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[263, 19, 312, 12, 317, 313],⟨areaIndex (2,5,7),true,(113281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[264, 29, 40, 4, 340, 339, 338],⟨areaIndex (0,1,8),true,(130073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[265, 30, 41, 5, 16, 25, 331],⟨areaIndex (0,5,8),true,(18003/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[269, 309, 9, 6, 321, 310],⟨areaIndex (3,4,8),true,(3353/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[266, 51, 313, 316, 337, 13],⟨areaIndex (0,2,7),true,(65751/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[267, 52, 314, 317, 22, 12],⟨areaIndex (1,2,7),true,(26703/200000)⟩⟩,
   .regular ⟨.polynomial 27,[1, 8, 315],⟨areaIndex (0,2,8),true,(2939/8000)⟩⟩, .regular ⟨.polynomial 40,[337, 18, 3],⟨areaIndex (0,3,4),true,(260081/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(260081/500000)⟩, ⟨areaIndex (0,2,8),true,(2939/8000)⟩, ⟨areaIndex (1,2,7),true,(26703/200000)⟩,
   ⟨areaIndex (0,2,7),true,(65751/500000)⟩, ⟨areaIndex (3,4,8),true,(3353/31250)⟩, ⟨areaIndex (0,5,8),true,(18003/62500)⟩,
   ⟨areaIndex (0,1,8),true,(130073/1000000)⟩, ⟨areaIndex (2,5,7),true,(113281/1000000)⟩, ⟨areaIndex (1,5,7),true,(28859/100000)⟩,
   ⟨areaIndex (4,5,7),true,(6517/50000)⟩, ⟨areaIndex (0,7,8),true,(142873/1000000)⟩, ⟨areaIndex (2,3,8),true,(74921/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 0,[338, 5, 314],⟨areaIndex (0,3,5),true,(7407/15625)⟩⟩, .regular ⟨.polynomial 28,[3, 329, 21],⟨areaIndex (1,2,3),true,(377917/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 14, 319],⟨areaIndex (1,2,8),true,(86903/250000)⟩⟩, .regular ⟨.polynomial 29,[10, 320, 24],⟨areaIndex (2,5,8),true,(185723/500000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 317, 59],⟨areaIndex (3,4,7),true,(376513/1000000)⟩⟩, .regular ⟨.polynomial 37,[3, 326, 18, 331, 279],⟨areaIndex (1,2,4),true,(99511/250000)⟩⟩,
   .regular ⟨.polynomial 38,[0, 323, 3, 326, 276],⟨areaIndex (1,2,7),true,(133529/1000000)⟩⟩, .regular ⟨.polynomial 31,[353, 2, 7, 335, 312],⟨areaIndex (0,3,7),true,(126191/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[352, 333, 7, 21, 312],⟨areaIndex (0,2,5),true,(292289/1000000)⟩⟩, .regular ⟨.polynomial 11,[16, 302, 326, 338, 5, 337, 284],⟨areaIndex (5,7,8),true,(82583/500000)⟩⟩,
   .regular ⟨.polynomial 42,[19, 332, 321, 336, 322, 30, 284],⟨areaIndex (4,7,9),true,(126071/1000000)⟩⟩, .regular ⟨.polynomial 14,[341, 328, 15, 4, 304, 331, 313],⟨areaIndex (2,3,7),true,(75703/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(75703/500000)⟩, ⟨areaIndex (4,7,9),true,(126071/1000000)⟩, ⟨areaIndex (5,7,8),true,(82583/500000)⟩,
   ⟨areaIndex (0,2,5),true,(292289/1000000)⟩, ⟨areaIndex (0,3,7),true,(126191/1000000)⟩, ⟨areaIndex (1,2,7),true,(133529/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(99511/250000)⟩, ⟨areaIndex (3,4,7),true,(376513/1000000)⟩, ⟨areaIndex (2,5,8),true,(185723/500000)⟩,
   ⟨areaIndex (1,2,8),true,(86903/250000)⟩, ⟨areaIndex (1,2,3),true,(377917/1000000)⟩, ⟨areaIndex (0,3,5),true,(7407/15625)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 39,[353, 326, 59, 11, 13, 327, 286],⟨areaIndex (0,4,8),true,(320151/1000000)⟩⟩, .regular ⟨.polynomial 34,[16, 5, 1],⟨areaIndex (0,2,3),true,(409099/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[7, 342, 2],⟨areaIndex (1,2,3),true,(75587/200000)⟩⟩, .regular ⟨.polynomial 41,[8, 27, 332],⟨areaIndex (1,2,8),true,(173813/500000)⟩⟩,
   .regular ⟨.polynomial 43,[287, 4, 336],⟨areaIndex (3,4,7),false,(142863/250000)⟩⟩, .regular ⟨.polynomial 44,[337, 333, 6],⟨areaIndex (2,4,9),true,(312071/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[25, 335, 8],⟨areaIndex (2,5,8),true,(371447/1000000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (1,2,5),true,(75587/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[329, 334, 25, 358, 95, 348, 28],⟨areaIndex (1,7,8),true,(121101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[330, 335, 26, 359, 7, 346],⟨areaIndex (2,3,8),true,(2997/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[297, 10, 350, 15, 28, 23, 360],⟨areaIndex (0,7,8),true,(71437/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[298, 11, 351, 16, 350, 344, 338],⟨areaIndex (4,5,7),true,(65171/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(65171/500000)⟩, ⟨areaIndex (0,7,8),true,(71437/500000)⟩, ⟨areaIndex (2,3,8),true,(2997/20000)⟩,
   ⟨areaIndex (1,7,8),true,(121101/1000000)⟩, ⟨areaIndex (1,2,5),true,(75587/200000)⟩, ⟨areaIndex (2,5,8),true,(371447/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(312071/1000000)⟩, ⟨areaIndex (3,4,7),false,(142863/250000)⟩, ⟨areaIndex (1,2,8),true,(173813/500000)⟩,
   ⟨areaIndex (1,2,3),true,(75587/200000)⟩, ⟨areaIndex (0,2,3),true,(409099/1000000)⟩, ⟨areaIndex (0,4,8),true,(320151/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[295, 19, 344, 12, 349, 345],⟨areaIndex (2,5,7),true,(56641/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[296, 29, 72, 3, 16, 24, 362],⟨areaIndex (0,5,8),true,(288383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[300, 340, 7, 4, 352, 341],⟨areaIndex (3,4,8),true,(53649/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[297, 82, 344, 347, 21, 11],⟨areaIndex (1,2,7),true,(133531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[11, 83, 341, 1, 350, 10, 344],⟨areaIndex (2,8,9),true,(32163/250000)⟩⟩, .regular ⟨.polynomial 27,[32, 6, 346],⟨areaIndex (0,2,8),true,(22961/62500)⟩⟩,
   .regular ⟨.polynomial 40,[368, 17, 3],⟨areaIndex (0,3,4),true,(520449/1000000)⟩⟩, .regular ⟨.polynomial 0,[369, 5, 345],⟨areaIndex (0,3,5),true,(474383/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[4, 360, 20],⟨areaIndex (1,2,3),true,(377937/1000000)⟩⟩, .regular ⟨.polynomial 36,[5, 12, 350],⟨areaIndex (1,2,8),true,(21727/62500)⟩⟩,
   .regular ⟨.polynomial 29,[9, 351, 24],⟨areaIndex (2,5,8),true,(46431/125000)⟩⟩, .regular ⟨.polynomial 30,[8, 348, 90],⟨areaIndex (3,4,7),true,(75303/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(75303/200000)⟩, ⟨areaIndex (2,5,8),true,(46431/125000)⟩, ⟨areaIndex (1,2,8),true,(21727/62500)⟩,
   ⟨areaIndex (1,2,3),true,(377937/1000000)⟩, ⟨areaIndex (0,3,5),true,(474383/1000000)⟩, ⟨areaIndex (0,3,4),true,(520449/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(22961/62500)⟩, ⟨areaIndex (2,8,9),true,(32163/250000)⟩, ⟨areaIndex (1,2,7),true,(133531/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(53649/500000)⟩, ⟨areaIndex (0,5,8),true,(288383/1000000)⟩, ⟨areaIndex (2,5,7),true,(56641/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 3,[377, 353, 6, 356, 306],⟨areaIndex (0,2,7),true,(131503/1000000)⟩⟩, .regular ⟨.polynomial 37,[4, 358, 17, 363, 311],⟨areaIndex (1,2,4),true,(99517/250000)⟩⟩,
   .regular ⟨.polynomial 38,[0, 355, 4, 358, 308],⟨areaIndex (1,2,7),true,(133537/1000000)⟩⟩, .regular ⟨.polynomial 31,[385, 3, 8, 367, 344],⟨areaIndex (0,3,7),true,(126221/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[15, 333, 357, 369, 5, 368, 315],⟨areaIndex (5,7,8),true,(165167/1000000)⟩⟩, .regular ⟨.polynomial 14,[371, 358, 14, 2, 334, 361, 343],⟨areaIndex (2,3,7),true,(9463/62500)⟩⟩,
   .regular ⟨.polynomial 45,[4, 356, 89, 371, 8, 357, 316],⟨areaIndex (1,4,8),true,(47241/125000)⟩⟩, .regular ⟨.polynomial 46,[10, 19, 372, 363, 23, 7, 317],⟨areaIndex (1,4,7),true,(59519/200000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 4, 2],⟨areaIndex (0,2,3),true,(102283/250000)⟩⟩, .regular ⟨.polynomial 17,[6, 373, 3],⟨areaIndex (1,2,3),true,(75589/200000)⟩⟩,
   .regular ⟨.polynomial 41,[7, 25, 363],⟨areaIndex (1,2,8),true,(173819/500000)⟩⟩, .regular ⟨.polynomial 19,[22, 364, 6],⟨areaIndex (2,5,8),true,(371449/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(371449/1000000)⟩, ⟨areaIndex (1,2,8),true,(173819/500000)⟩, ⟨areaIndex (1,2,3),true,(75589/200000)⟩,
   ⟨areaIndex (0,2,3),true,(102283/250000)⟩, ⟨areaIndex (1,4,7),true,(59519/200000)⟩, ⟨areaIndex (1,4,8),true,(47241/125000)⟩,
   ⟨areaIndex (2,3,7),true,(9463/62500)⟩, ⟨areaIndex (5,7,8),true,(165167/1000000)⟩, ⟨areaIndex (0,3,7),true,(126221/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(133537/1000000)⟩, ⟨areaIndex (1,2,4),true,(99517/250000)⟩, ⟨areaIndex (0,2,7),true,(131503/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 23,[2],⟨areaIndex (1,2,5),true,(75589/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[358, 363, 23, 387, 4, 374],⟨areaIndex (2,3,8),true,(29971/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[324, 364, 2, 0, 376, 365],⟨areaIndex (3,4,8),true,(107299/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(107299/1000000)⟩, ⟨areaIndex (2,3,8),true,(29971/200000)⟩, ⟨areaIndex (1,2,5),true,(75589/200000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(474383/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(75589/200000)⟩,
   ⟨areaIndex (1,2,5),true,(75589/200000)⟩, ⟨areaIndex (1,2,8),true,(173819/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(59519/200000)⟩, ⟨areaIndex (1,4,8),true,(47241/125000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(362217/1000000)⟩, ⟨areaIndex (2,5,8),true,(371449/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(32163/250000)⟩, ⟨areaIndex (3,4,5),true,(16627130593/100000000000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (3,4,7),true,(75303/200000)⟩, ⟨areaIndex (3,4,8),true,(107299/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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
  have hsub : exported.all (state29.contains) = true := by decide +kernel
  intro e he
  exact hb30 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllllStage0
