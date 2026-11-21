module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmpmmm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmmmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((39721/250000),(307193/1000000)), ((31891/200000),(105461/500000)), ((579611/1000000),(727717/1000000)), ((162803/250000),(147931/200000)), ((31891/200000),(105461/500000)), ((162803/250000),(147931/200000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((37049/62500),(95887/125000)), ((252323/1000000),(106461/250000)), ((395379/1000000),(111227/200000)), ((186053/250000),(823267/1000000)), ((103157/125000),(1)), ((1277/8000),(404883/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,4,8) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (3,5,7) true, Bracket.fact (4,8,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(53303504303/100000000000)⟩, ⟨areaIndex (3,4,8),false,(153814225799/1000000000000)⟩, ⟨areaIndex (3,4,5),false,(87197/250000)⟩,
   ⟨areaIndex (2,4,8),false,(80606142413/250000000000)⟩, ⟨areaIndex (2,3,8),false,(482360510823/1000000000000)⟩, ⟨areaIndex (2,3,4),false,(36557974309/50000000000)⟩,
   ⟨areaIndex (1,3,4),false,(168109/200000)⟩, ⟨areaIndex (1,2,4),false,(284131/500000)⟩, ⟨areaIndex (1,2,3),false,(42031782961/100000000000)⟩,
   ⟨areaIndex (0,3,9),false,(58003/100000)⟩, ⟨areaIndex (0,3,4),false,(19065295969/25000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(13411617129/50000000000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(13442025691/50000000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(162803/250000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,4,9),true,(307167/500000)⟩, ⟨areaIndex (1,4,5),true,(31891/200000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(162803/250000)⟩,
   ⟨areaIndex (1,3,4),true,(394539/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(68595694517/250000000000)⟩,
   ⟨areaIndex (1,2,7),true,(93028714547/1000000000000)⟩, ⟨areaIndex (1,2,4),true,(368689/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(112635504473/250000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(31891/200000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (53303504303/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,8) true false
      [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((1),[]), ((1),[3, 10])] (153814225799/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (87197/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) false false
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (80606142413/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (482360510823/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (36557974309/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (168109/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (284131/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (42031782961/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (58003/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (19065295969/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (13411617129/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (13442025691/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (162803/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (307167/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (31891/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (162803/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (394539/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,8) true true
      [((-1),[2, 11]), ((1),[1, 11])] (68595694517/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,7) true true
      [((-1),[2, 9]), ((1),[1, 9])] (93028714547/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (368689/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (112635504473/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (31891/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,4,9) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,1,3,7,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,4,5,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,3,5,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 3 7 0 1 2 4

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (1,2,3,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,3,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,4,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (3,4,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (3,4,7,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (3,4,8,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def terms19 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation22 : Relation := .fan (2,3,4) 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (2,4,9) 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .fan (3,4,5) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (3,4,7) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨4,2,3,5,8⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 2 7 1 3 5 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 3 8 1 2 4 5

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 4 8 1 3 5 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 4 8 2 3 7 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 7 9 0 1 2 4

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (1,3,7,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (2,3,4,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,3,7,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (2,3,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 1 7 2 3 4 5

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨4,1,3,5,7⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨5,0,1,4,7⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨5,1,2,3,4⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 2 4 0 1 3 5

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 3 8 0 2 4 5

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 4 8 0 3 5 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,3,4,8)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (1,3,4,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (0,3,4) 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (1,3,4) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨3,0,1,2,4⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 0 2 1 3 4 5

def clause63 : Clause := [(relation63.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[36, 31, 25],⟨areaIndex (1,2,3),true,(69757/250000)⟩⟩, .regular ⟨.polynomial 1,[1, 18, 12],⟨areaIndex (3,8,9),false,(86759/250000)⟩⟩,
   .regular ⟨.polynomial 2,[1, 23, 37, 27, 6],⟨areaIndex (1,2,7),true,(53349/500000)⟩⟩, .regular ⟨.polynomial 3,[30, 24, 28, 25, 7],⟨areaIndex (2,4,7),true,(30347/200000)⟩⟩,
   .regular ⟨.polynomial 4,[37, 29, 35, 31, 12],⟨areaIndex (3,4,7),true,(328147/1000000)⟩⟩, .regular ⟨.polynomial 5,[37, 30, 36, 31, 13],⟨areaIndex (3,5,7),true,(11527/40000)⟩⟩,
   .regular ⟨.polynomial 6,[39, 22, 38, 23, 8],⟨areaIndex (1,3,8),true,(76807/200000)⟩⟩, .regular ⟨.polynomial 7,[34, 23, 33, 24, 9],⟨areaIndex (2,3,8),true,(89671/250000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 24, 25, 2, 10],⟨areaIndex (3,7,8),true,(82167/500000)⟩⟩, .regular ⟨.polynomial 9,[42, 20, 37, 26, 9],⟨areaIndex (1,4,8),true,(30607/125000)⟩⟩,
   .regular ⟨.polynomial 10,[28, 21, 27, 24, 10],⟨areaIndex (4,5,8),true,(95477/1000000)⟩⟩, .regular ⟨.polynomial 11,[3, 22, 30, 28, 9],⟨areaIndex (2,4,8),true,(21361/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(21361/125000)⟩, ⟨areaIndex (4,5,8),true,(95477/1000000)⟩, ⟨areaIndex (1,4,8),true,(30607/125000)⟩,
   ⟨areaIndex (3,7,8),true,(82167/500000)⟩, ⟨areaIndex (2,3,8),true,(89671/250000)⟩, ⟨areaIndex (1,3,8),true,(76807/200000)⟩,
   ⟨areaIndex (3,5,7),true,(11527/40000)⟩, ⟨areaIndex (3,4,7),true,(328147/1000000)⟩, ⟨areaIndex (2,4,7),true,(30347/200000)⟩,
   ⟨areaIndex (1,2,7),true,(53349/500000)⟩, ⟨areaIndex (3,8,9),false,(86759/250000)⟩, ⟨areaIndex (1,2,3),true,(69757/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[4, 23, 31, 29, 15],⟨areaIndex (3,8,9),true,(183933/1000000)⟩⟩, .regular ⟨.polynomial 12,[56, 8, 53, 44, 55, 38, 20],⟨areaIndex (0,3,7),true,(153533/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[11, 45, 39],⟨areaIndex (1,2,3),true,(146349/500000)⟩⟩, .regular ⟨.polynomial 14,[20, 3, 32],⟨areaIndex (2,3,8),false,(58409/125000)⟩⟩,
   .regular ⟨.polynomial 15,[12, 36, 28],⟨areaIndex (2,4,9),true,(67547/200000)⟩⟩, .regular ⟨.polynomial 16,[34, 33, 6],⟨areaIndex (3,4,5),true,(281477/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[35, 9, 31],⟨areaIndex (3,4,7),true,(175167/500000)⟩⟩, .regular ⟨.polynomial 18,[36, 6, 30],⟨areaIndex (3,4,9),true,(369933/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[5],⟨areaIndex (1,2,5),true,(146349/500000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (2,3,5),false,(718523/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[49],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[32, 38, 61, 9, 66, 8, 57],⟨areaIndex (1,2,7),true,(62509/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(62509/500000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(718523/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(146349/500000)⟩, ⟨areaIndex (3,4,9),true,(369933/1000000)⟩, ⟨areaIndex (3,4,7),true,(175167/500000)⟩,
   ⟨areaIndex (3,4,5),true,(281477/1000000)⟩, ⟨areaIndex (2,4,9),true,(67547/200000)⟩, ⟨areaIndex (2,3,8),false,(58409/125000)⟩,
   ⟨areaIndex (1,2,3),true,(146349/500000)⟩, ⟨areaIndex (0,3,7),true,(153533/1000000)⟩, ⟨areaIndex (3,8,9),true,(183933/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,3,7, true⟩,[30, 41, 14, 17, 55, 5],⟨areaIndex (3,7,8),true,(170353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[31, 42, 15, 18, 55, 5],⟨areaIndex (3,8,9),true,(199887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[31, 43, 14, 18, 5, 58, 55],⟨areaIndex (1,5,8),true,(291337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[32, 44, 15, 19, 50, 9],⟨areaIndex (4,5,8),true,(49991/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[12, 3, 49, 53, 7, 60, 1],⟨areaIndex (1,5,7),true,(181729/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[13, 4, 50, 54, 56, 17],⟨areaIndex (2,4,7),true,(21517/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[14, 5, 51, 55, 35, 31],⟨areaIndex (3,4,7),false,(470731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,5, true⟩,[15, 6, 52, 56, 9, 47],⟨areaIndex (3,5,7),false,(207001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[34, 4, 48, 49, 17, 69, 11],⟨areaIndex (1,2,8),true,(978/3125)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, false⟩,[35, 5, 49, 50, 38, 56],⟨areaIndex (2,4,8),false,(4212/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, true⟩,[3, 47, 9, 51, 40, 65],⟨areaIndex (1,3,8),false,(490047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[4, 48, 10, 52, 67, 64, 6],⟨areaIndex (1,5,8),true,(18557/62500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(18557/62500)⟩, ⟨areaIndex (1,3,8),false,(490047/1000000)⟩, ⟨areaIndex (2,4,8),false,(4212/15625)⟩,
   ⟨areaIndex (1,2,8),true,(978/3125)⟩, ⟨areaIndex (3,5,7),false,(207001/500000)⟩, ⟨areaIndex (3,4,7),false,(470731/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(21517/125000)⟩, ⟨areaIndex (1,5,7),true,(181729/500000)⟩, ⟨areaIndex (4,5,8),true,(49991/500000)⟩,
   ⟨areaIndex (1,5,8),true,(291337/1000000)⟩, ⟨areaIndex (3,8,9),true,(199887/1000000)⟩, ⟨areaIndex (3,7,8),true,(170353/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,4, true⟩,[36, 47, 10, 53, 63, 19],⟨areaIndex (2,4,8),true,(180009/1000000)⟩⟩, .regular ⟨.polynomial 0,[13, 68, 62],⟨areaIndex (1,2,3),true,(155509/500000)⟩⟩,
   .regular ⟨.polynomial 22,[43, 1, 55],⟨areaIndex (2,3,8),false,(458151/1000000)⟩⟩, .regular ⟨.polynomial 23,[9, 59, 51],⟨areaIndex (2,4,9),true,(44767/125000)⟩⟩,
   .regular ⟨.polynomial 24,[57, 56, 12],⟨areaIndex (3,4,5),true,(142991/500000)⟩⟩, .regular ⟨.polynomial 25,[58, 16, 54],⟨areaIndex (3,4,7),true,(356353/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 65, 21, 69, 20],⟨areaIndex (1,2,4),true,(399077/1000000)⟩⟩, .regular ⟨.polynomial 2,[5, 64, 10, 68, 4],⟨areaIndex (1,2,7),true,(126661/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[71, 65, 69, 7, 5],⟨areaIndex (2,4,7),true,(88707/500000)⟩⟩, .regular ⟨.polynomial 27,[77, 3, 76, 4, 51],⟨areaIndex (3,5,7),true,(153863/500000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 62, 63, 0, 48],⟨areaIndex (3,7,8),true,(44267/250000)⟩⟩, .regular ⟨.polynomial 28,[57, 24, 86, 74, 6],⟨areaIndex (0,2,4),false,(147577/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,4),false,(147577/250000)⟩, ⟨areaIndex (3,7,8),true,(44267/250000)⟩, ⟨areaIndex (3,5,7),true,(153863/500000)⟩,
   ⟨areaIndex (2,4,7),true,(88707/500000)⟩, ⟨areaIndex (1,2,7),true,(126661/1000000)⟩, ⟨areaIndex (1,2,4),true,(399077/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(356353/1000000)⟩, ⟨areaIndex (3,4,5),true,(142991/500000)⟩, ⟨areaIndex (2,4,9),true,(44767/125000)⟩,
   ⟨areaIndex (2,3,8),false,(458151/1000000)⟩, ⟨areaIndex (1,2,3),true,(155509/500000)⟩, ⟨areaIndex (2,4,8),true,(180009/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[71, 65, 11, 7, 53],⟨areaIndex (4,5,8),true,(104603/1000000)⟩⟩, .regular ⟨.polynomial 30,[76, 60, 9, 66, 49],⟨areaIndex (2,4,8),true,(11473/62500)⟩⟩,
   .regular ⟨.polynomial 11,[42, 61, 69, 67, 16],⟨areaIndex (3,8,9),true,(109999/500000)⟩⟩, .regular ⟨.polynomial 31,[83, 72, 67, 7, 15, 76, 16],⟨areaIndex (2,5,7),true,(20397/100000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 68, 81, 44, 31, 69, 29],⟨areaIndex (1,3,8),true,(397153/1000000)⟩⟩, .regular ⟨.polynomial 33,[85, 66, 24, 70, 84, 4, 21],⟨areaIndex (1,4,8),true,(251429/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[79, 65, 74, 71, 78, 67, 20],⟨areaIndex (3,7,9),true,(48127/500000)⟩⟩, .regular ⟨.polynomial 35,[98, 67, 12, 93, 97, 75, 7],⟨areaIndex (1,7,9),true,(20529/200000)⟩⟩,
   .regular ⟨.polynomial 13,[12, 87, 81],⟨areaIndex (1,2,3),true,(312661/1000000)⟩⟩, .regular ⟨.polynomial 36,[88, 1, 2],⟨areaIndex (1,3,9),true,(291899/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[63, 83, 13],⟨areaIndex (3,4,7),false,(230373/500000)⟩⟩, .regular ⟨.polynomial 14,[64, 9, 76],⟨areaIndex (2,3,8),false,(7103/15625)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(7103/15625)⟩, ⟨areaIndex (3,4,7),false,(230373/500000)⟩, ⟨areaIndex (1,3,9),true,(291899/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(312661/1000000)⟩, ⟨areaIndex (1,7,9),true,(20529/200000)⟩, ⟨areaIndex (3,7,9),true,(48127/500000)⟩,
   ⟨areaIndex (1,4,8),true,(251429/1000000)⟩, ⟨areaIndex (1,3,8),true,(397153/1000000)⟩, ⟨areaIndex (2,5,7),true,(20397/100000)⟩,
   ⟨areaIndex (3,8,9),true,(109999/500000)⟩, ⟨areaIndex (2,4,8),true,(11473/62500)⟩, ⟨areaIndex (4,5,8),true,(104603/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[85, 81, 13],⟨areaIndex (2,3,8),true,(90767/250000)⟩⟩, .regular ⟨.polynomial 15,[16, 81, 73],⟨areaIndex (2,4,9),true,(181707/500000)⟩⟩,
   .regular ⟨.polynomial 16,[79, 78, 13],⟨areaIndex (3,4,5),true,(290603/1000000)⟩⟩, .regular ⟨.polynomial 17,[80, 16, 76],⟨areaIndex (3,4,7),true,(90767/250000)⟩⟩,
   .regular ⟨.polynomial 18,[81, 13, 75],⟨areaIndex (3,4,9),true,(202999/500000)⟩⟩, .regular ⟨.polynomial 19,[8],⟨areaIndex (1,2,5),true,(312661/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (2,3,5),false,(709397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[73, 84, 13, 14, 24, 72],⟨areaIndex (2,4,8),false,(260639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,7, true⟩,[74, 85, 14, 15, 99, 4],⟨areaIndex (3,7,8),true,(181837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[75, 86, 15, 16, 11, 4],⟨areaIndex (3,8,9),true,(3502/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[75, 87, 20, 9, 4, 102, 99],⟨areaIndex (1,5,8),true,(75601/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[76, 88, 21, 10, 94, 8],⟨areaIndex (4,5,8),true,(21431/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(21431/200000)⟩, ⟨areaIndex (1,5,8),true,(75601/250000)⟩, ⟨areaIndex (3,8,9),true,(3502/15625)⟩,
   ⟨areaIndex (3,7,8),true,(181837/1000000)⟩, ⟨areaIndex (2,4,8),false,(260639/1000000)⟩, ⟨areaIndex (2,3,5),false,(709397/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(312661/1000000)⟩, ⟨areaIndex (3,4,9),true,(202999/500000)⟩, ⟨areaIndex (3,4,7),true,(90767/250000)⟩,
   ⟨areaIndex (3,4,5),true,(290603/1000000)⟩, ⟨areaIndex (2,4,9),true,(181707/500000)⟩, ⟨areaIndex (2,3,8),true,(90767/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[5, 26, 20, 97, 15, 6],⟨areaIndex (1,2,7),true,(130887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[13, 4, 94, 98, 7, 105, 2],⟨areaIndex (1,5,7),true,(75573/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[14, 5, 95, 99, 101, 24],⟨areaIndex (2,4,7),true,(44883/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,5, true⟩,[15, 6, 96, 100, 8, 91],⟨areaIndex (3,5,7),false,(100029/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[78, 4, 92, 93, 19, 33, 10],⟨areaIndex (1,2,8),true,(167851/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, true⟩,[18, 90, 8, 94, 83, 108],⟨areaIndex (1,3,8),false,(120613/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[19, 91, 9, 95, 110, 107, 4],⟨areaIndex (1,5,8),true,(302799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,4, true⟩,[79, 90, 9, 96, 106, 17],⟨areaIndex (2,4,8),true,(184489/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[7, 111, 105],⟨areaIndex (1,2,3),true,(316887/1000000)⟩⟩, .regular ⟨.polynomial 22,[86, 1, 98],⟨areaIndex (2,3,8),false,(453671/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[107, 103, 13],⟨areaIndex (2,3,8),true,(367837/1000000)⟩⟩, .regular ⟨.polynomial 23,[8, 103, 95],⟨areaIndex (2,4,9),true,(91383/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(91383/250000)⟩, ⟨areaIndex (2,3,8),true,(367837/1000000)⟩, ⟨areaIndex (2,3,8),false,(453671/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(316887/1000000)⟩, ⟨areaIndex (2,4,8),true,(184489/1000000)⟩, ⟨areaIndex (1,5,8),true,(302799/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(120613/250000)⟩, ⟨areaIndex (1,2,8),true,(167851/500000)⟩, ⟨areaIndex (3,5,7),false,(100029/250000)⟩,
   ⟨areaIndex (2,4,7),true,(44883/250000)⟩, ⟨areaIndex (1,5,7),true,(75573/200000)⟩, ⟨areaIndex (1,2,7),true,(130887/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 24,[101, 100, 12],⟨areaIndex (3,4,5),true,(58631/200000)⟩⟩, .regular ⟨.polynomial 25,[102, 16, 98],⟨areaIndex (3,4,7),true,(367837/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 109, 20, 113, 19],⟨areaIndex (1,2,4),true,(85193/200000)⟩⟩, .regular ⟨.polynomial 3,[114, 108, 112, 7, 5],⟨areaIndex (2,4,7),true,(36017/200000)⟩⟩,
   .regular ⟨.polynomial 40,[119, 105, 35, 2, 94],⟨areaIndex (3,7,8),true,(18409/100000)⟩⟩, .regular ⟨.polynomial 28,[99, 66, 128, 116, 4],⟨areaIndex (0,2,4),false,(71983/125000)⟩⟩,
   .regular ⟨.polynomial 41,[3, 5, 119, 117, 96],⟨areaIndex (2,4,5),true,(280217/1000000)⟩⟩, .regular ⟨.polynomial 41,[97, 68, 120, 118, 6],⟨areaIndex (1,2,4),false,(49989/100000)⟩⟩,
   .regular ⟨.polynomial 41,[98, 69, 121, 119, 5],⟨areaIndex (3,4,5),false,(344031/1000000)⟩⟩, .regular ⟨.polynomial 29,[2, 110, 13, 8, 98],⟨areaIndex (4,5,8),true,(27403/250000)⟩⟩,
   .regular ⟨.polynomial 30,[121, 105, 10, 111, 94],⟨areaIndex (2,4,8),true,(184859/1000000)⟩⟩, .regular ⟨.polynomial 42,[126, 43, 21, 120, 19],⟨areaIndex (1,2,7),true,(135237/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(135237/1000000)⟩, ⟨areaIndex (2,4,8),true,(184859/1000000)⟩, ⟨areaIndex (4,5,8),true,(27403/250000)⟩,
   ⟨areaIndex (3,4,5),false,(344031/1000000)⟩, ⟨areaIndex (1,2,4),false,(49989/100000)⟩, ⟨areaIndex (2,4,5),true,(280217/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(71983/125000)⟩, ⟨areaIndex (3,7,8),true,(18409/100000)⟩, ⟨areaIndex (2,4,7),true,(36017/200000)⟩,
   ⟨areaIndex (1,2,4),true,(85193/200000)⟩, ⟨areaIndex (3,4,7),true,(367837/1000000)⟩, ⟨areaIndex (3,4,5),true,(58631/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 11,[13, 107, 115, 113, 28],⟨areaIndex (3,8,9),true,(230801/1000000)⟩⟩, .regular ⟨.polynomial 43,[124, 23, 12, 1, 6, 128, 30],⟨areaIndex (1,4,7),true,(92457/200000)⟩⟩,
   .regular ⟨.polynomial 31,[130, 119, 114, 2, 19, 123, 20],⟨areaIndex (2,5,7),true,(209969/1000000)⟩⟩, .regular ⟨.polynomial 32,[12, 115, 128, 16, 33, 116, 76],⟨areaIndex (1,3,8),true,(208081/500000)⟩⟩,
   .regular ⟨.polynomial 33,[132, 113, 26, 117, 131, 6, 24],⟨areaIndex (1,4,8),true,(66167/250000)⟩⟩, .regular ⟨.polynomial 34,[126, 112, 121, 118, 125, 114, 33],⟨areaIndex (3,7,9),true,(99551/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[145, 114, 15, 140, 144, 122, 12],⟨areaIndex (1,7,9),true,(54781/500000)⟩⟩, .regular ⟨.polynomial 13,[7, 134, 128],⟨areaIndex (1,2,3),true,(321237/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[135, 1, 2],⟨areaIndex (1,3,9),true,(302113/1000000)⟩⟩, .regular ⟨.polynomial 15,[17, 125, 117],⟨areaIndex (2,4,9),true,(73217/200000)⟩⟩,
   .regular ⟨.polynomial 16,[123, 122, 12],⟨areaIndex (3,4,5),true,(73903/250000)⟩⟩, .regular ⟨.polynomial 17,[124, 18, 120],⟨areaIndex (3,4,7),true,(37009/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(37009/100000)⟩, ⟨areaIndex (3,4,5),true,(73903/250000)⟩, ⟨areaIndex (2,4,9),true,(73217/200000)⟩,
   ⟨areaIndex (1,3,9),true,(302113/1000000)⟩, ⟨areaIndex (1,2,3),true,(321237/1000000)⟩, ⟨areaIndex (1,7,9),true,(54781/500000)⟩,
   ⟨areaIndex (3,7,9),true,(99551/1000000)⟩, ⟨areaIndex (1,4,8),true,(66167/250000)⟩, ⟨areaIndex (1,3,8),true,(208081/500000)⟩,
   ⟨areaIndex (2,5,7),true,(209969/1000000)⟩, ⟨areaIndex (1,4,7),true,(92457/200000)⟩, ⟨areaIndex (3,8,9),true,(230801/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 18,[125, 11, 119],⟨areaIndex (3,4,9),true,(416801/1000000)⟩⟩, .regular ⟨.polynomial 19,[5],⟨areaIndex (1,2,5),true,(321237/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (2,3,5),false,(176097/250000)⟩⟩, .regular ⟨.polynomial 21,[20],⟨areaIndex (2,3,4),false,(719783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[118, 129, 11, 12, 8, 139],⟨areaIndex (2,3,8),true,(94787/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,7, true⟩,[119, 130, 12, 13, 144, 5],⟨areaIndex (3,7,8),true,(48381/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[120, 131, 13, 14, 9, 5],⟨areaIndex (3,8,9),true,(59947/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[3, 132, 20, 2, 5, 147, 144],⟨areaIndex (1,5,8),true,(153327/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[4, 133, 21, 3, 4],⟨areaIndex (2,3,8),false,(110481/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[5, 134, 22, 4, 26, 10],⟨areaIndex (4,5,8),true,(56063/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,2, false⟩,[1, 4, 139, 143, 14, 41],⟨areaIndex (1,2,7),true,(17281/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[2, 5, 140, 144, 9, 151, 3],⟨areaIndex (1,5,7),true,(7711/20000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(7711/20000)⟩, ⟨areaIndex (1,2,7),true,(17281/125000)⟩, ⟨areaIndex (4,5,8),true,(56063/500000)⟩,
   ⟨areaIndex (2,3,8),false,(110481/250000)⟩, ⟨areaIndex (1,5,8),true,(153327/500000)⟩, ⟨areaIndex (3,8,9),true,(59947/250000)⟩,
   ⟨areaIndex (3,7,8),true,(48381/250000)⟩, ⟨areaIndex (2,3,8),true,(94787/250000)⟩, ⟨areaIndex (2,3,4),false,(719783/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(176097/250000)⟩, ⟨areaIndex (1,2,5),true,(321237/1000000)⟩, ⟨areaIndex (3,4,9),true,(416801/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[3, 6, 141, 145, 147, 25],⟨areaIndex (2,4,7),true,(3699/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,5, true⟩,[4, 7, 142, 146, 10, 137],⟨areaIndex (3,5,7),false,(7767/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[29, 4, 138, 139, 18, 35, 12],⟨areaIndex (1,2,8),true,(349547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,4, true⟩,[123, 134, 8, 140, 150, 17],⟨areaIndex (2,4,8),true,(36991/200000)⟩⟩,
   .regular ⟨.polynomial 0,[5, 155, 149],⟨areaIndex (1,2,3),true,(40531/125000)⟩⟩, .regular ⟨.polynomial 39,[150, 146, 11],⟨areaIndex (2,3,8),true,(94881/250000)⟩⟩,
   .regular ⟨.polynomial 23,[5, 146, 138],⟨areaIndex (2,4,9),true,(7419/20000)⟩⟩, .regular ⟨.polynomial 24,[144, 143, 9],⟨areaIndex (3,4,5),true,(149063/500000)⟩⟩,
   .regular ⟨.polynomial 25,[145, 14, 141],⟨areaIndex (3,4,7),true,(94881/250000)⟩⟩, .regular ⟨.polynomial 44,[172, 162, 171, 4, 37],⟨areaIndex (0,1,3),true,(250229/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 39, 20, 157, 19],⟨areaIndex (1,2,4),true,(44549/100000)⟩⟩, .regular ⟨.polynomial 26,[39, 20, 6, 40, 158],⟨areaIndex (1,2,5),false,(376451/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,5),false,(376451/1000000)⟩, ⟨areaIndex (1,2,4),true,(44549/100000)⟩, ⟨areaIndex (0,1,3),true,(250229/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(94881/250000)⟩, ⟨areaIndex (3,4,5),true,(149063/500000)⟩, ⟨areaIndex (2,4,9),true,(7419/20000)⟩,
   ⟨areaIndex (2,3,8),true,(94881/250000)⟩, ⟨areaIndex (1,2,3),true,(40531/125000)⟩, ⟨areaIndex (2,4,8),true,(36991/200000)⟩,
   ⟨areaIndex (1,2,8),true,(349547/1000000)⟩, ⟨areaIndex (3,5,7),false,(7767/20000)⟩, ⟨areaIndex (2,4,7),true,(3699/20000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 45,[7, 4, 164, 159, 138],⟨areaIndex (2,3,5),true,(652681/1000000)⟩⟩, .regular ⟨.polynomial 45,[139, 22, 8, 5, 160],⟨areaIndex (1,3,5),false,(356919/500000)⟩⟩,
   .regular ⟨.polynomial 40,[165, 151, 34, 5, 140],⟨areaIndex (3,7,8),true,(39639/200000)⟩⟩, .regular ⟨.polynomial 41,[4, 7, 164, 162, 141],⟨areaIndex (2,4,5),true,(289661/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[142, 113, 165, 163, 8],⟨areaIndex (1,2,4),false,(245777/500000)⟩⟩, .regular ⟨.polynomial 41,[143, 114, 166, 164, 6],⟨areaIndex (3,4,5),false,(328953/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[144, 115, 7, 10, 165],⟨areaIndex (1,4,5),false,(179243/1000000)⟩⟩, .regular ⟨.polynomial 46,[168, 10, 41, 11, 145],⟨areaIndex (4,5,7),true,(235961/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[4, 157, 16, 12, 28],⟨areaIndex (4,5,8),true,(7127/62500)⟩⟩, .regular ⟨.polynomial 30,[168, 152, 14, 158, 141],⟨areaIndex (2,4,8),true,(46451/250000)⟩⟩,
   .regular ⟨.polynomial 47,[183, 6, 181, 32, 3],⟨areaIndex (0,2,5),true,(316963/1000000)⟩⟩, .regular ⟨.polynomial 48,[184, 3, 182, 23, 4],⟨areaIndex (0,5,7),true,(32247/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(32247/100000)⟩, ⟨areaIndex (0,2,5),true,(316963/1000000)⟩, ⟨areaIndex (2,4,8),true,(46451/250000)⟩,
   ⟨areaIndex (4,5,8),true,(7127/62500)⟩, ⟨areaIndex (4,5,7),true,(235961/1000000)⟩, ⟨areaIndex (1,4,5),false,(179243/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(328953/1000000)⟩, ⟨areaIndex (1,2,4),false,(245777/500000)⟩, ⟨areaIndex (2,4,5),true,(289661/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(39639/200000)⟩, ⟨areaIndex (1,3,5),false,(356919/500000)⟩, ⟨areaIndex (2,3,5),true,(652681/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 49,[1, 16, 183, 11, 121],⟨areaIndex (0,3,5),true,(50717/100000)⟩⟩, .regular ⟨.polynomial 50,[35, 17, 174, 12, 122],⟨areaIndex (1,3,5),true,(653079/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[177, 47, 26, 171, 24],⟨areaIndex (1,2,7),true,(142611/1000000)⟩⟩, .regular ⟨.polynomial 43,[174, 27, 19, 0, 11, 178, 36],⟨areaIndex (1,4,7),true,(239233/500000)⟩⟩,
   .regular ⟨.polynomial 51,[18, 12, 3, 17, 189, 175, 14],⟨areaIndex (0,2,4),true,(254233/500000)⟩⟩, .regular ⟨.polynomial 12,[192, 20, 0, 180, 191, 174, 12],⟨areaIndex (0,3,7),true,(49543/250000)⟩⟩,
   .regular ⟨.polynomial 52,[1, 166, 189, 24, 7, 167, 127],⟨areaIndex (0,3,8),true,(366211/1000000)⟩⟩, .regular ⟨.polynomial 32,[20, 167, 180, 25, 41, 168, 128],⟨areaIndex (1,3,8),true,(53849/125000)⟩⟩,
   .regular ⟨.polynomial 53,[7, 165, 8, 169, 2, 11, 30],⟨areaIndex (0,4,8),true,(256867/1000000)⟩⟩, .regular ⟨.polynomial 33,[7, 166, 33, 170, 184, 12, 31],⟨areaIndex (1,4,8),true,(276033/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[3, 1, 171],⟨areaIndex (0,3,4),true,(358039/500000)⟩⟩, .regular ⟨.polynomial 13,[8, 186, 180],⟨areaIndex (1,2,3),true,(328611/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(328611/1000000)⟩, ⟨areaIndex (0,3,4),true,(358039/500000)⟩, ⟨areaIndex (1,4,8),true,(276033/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(256867/1000000)⟩, ⟨areaIndex (1,3,8),true,(53849/125000)⟩, ⟨areaIndex (0,3,8),true,(366211/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(49543/250000)⟩, ⟨areaIndex (0,2,4),true,(254233/500000)⟩, ⟨areaIndex (1,4,7),true,(239233/500000)⟩,
   ⟨areaIndex (1,2,7),true,(142611/1000000)⟩, ⟨areaIndex (1,3,5),true,(653079/1000000)⟩, ⟨areaIndex (0,3,5),true,(50717/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 55,[4, 2, 173],⟨areaIndex (1,3,4),true,(31993/40000)⟩⟩, .regular ⟨.polynomial 16,[174, 173, 16],⟨areaIndex (3,4,5),true,(4688/15625)⟩⟩,
   .regular ⟨.polynomial 16,[20, 174, 17],⟨areaIndex (3,4,8),false,(121921/1000000)⟩⟩, .regular ⟨.polynomial 17,[176, 24, 172],⟨areaIndex (3,4,7),true,(76839/200000)⟩⟩,
   .regular ⟨.polynomial 19,[4],⟨areaIndex (1,2,5),true,(328611/1000000)⟩⟩, .regular ⟨.polynomial 19,[29],⟨areaIndex (1,2,3),false,(376451/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (2,3,5),false,(10937/15625)⟩⟩, .regular ⟨.polynomial 21,[27],⟨areaIndex (2,3,4),false,(710339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,7, true⟩,[174, 181, 11, 13, 14, 4],⟨areaIndex (3,7,8),true,(208659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[3, 190, 196, 18, 194, 29, 7],⟨areaIndex (4,5,7),true,(61219/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[172, 183, 12, 14, 10, 193],⟨areaIndex (2,3,8),true,(392043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[3, 184, 25, 0, 3],⟨areaIndex (2,3,8),false,(86307/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(86307/200000)⟩, ⟨areaIndex (2,3,8),true,(392043/1000000)⟩, ⟨areaIndex (4,5,7),true,(61219/250000)⟩,
   ⟨areaIndex (3,7,8),true,(208659/1000000)⟩, ⟨areaIndex (2,3,4),false,(710339/1000000)⟩, ⟨areaIndex (2,3,5),false,(10937/15625)⟩,
   ⟨areaIndex (1,2,3),false,(376451/1000000)⟩, ⟨areaIndex (1,2,5),true,(328611/1000000)⟩, ⟨areaIndex (3,4,7),true,(76839/200000)⟩,
   ⟨areaIndex (3,4,8),false,(121921/1000000)⟩, ⟨areaIndex (3,4,5),true,(4688/15625)⟩, ⟨areaIndex (1,3,4),true,(31993/40000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,4, true⟩,[0, 3, 189, 193, 19, 13, 15],⟨areaIndex (0,4,7),true,(238743/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,2, false⟩,[1, 4, 190, 194, 13, 46],⟨areaIndex (1,2,7),true,(146149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[2, 5, 191, 195, 6, 11],⟨areaIndex (3,4,7),false,(86089/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, true⟩,[0, 184, 6, 188, 16, 2],⟨areaIndex (0,4,8),true,(64469/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[1, 185, 7, 189, 15, 24],⟨areaIndex (1,4,8),true,(276181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,5, false⟩,[2, 186, 8, 190, 15, 7],⟨areaIndex (4,5,8),true,(11773/100000)⟩⟩,
   .regular ⟨.polynomial 56,[23, 2, 191],⟨areaIndex (0,3,4),true,(717087/1000000)⟩⟩, .regular ⟨.polynomial 0,[5, 206, 200],⟨areaIndex (1,2,3),true,(332149/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[24, 3, 193],⟨areaIndex (1,3,4),true,(799973/1000000)⟩⟩, .regular ⟨.polynomial 24,[194, 193, 3],⟨areaIndex (3,4,5),true,(30373/100000)⟩⟩,
   .regular ⟨.polynomial 44,[221, 1, 220, 2, 41],⟨areaIndex (0,1,3),true,(259097/1000000)⟩⟩, .regular ⟨.polynomial 58,[0, 208, 220, 2, 45],⟨areaIndex (0,1,4),true,(81049/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(81049/500000)⟩, ⟨areaIndex (0,1,3),true,(259097/1000000)⟩, ⟨areaIndex (3,4,5),true,(30373/100000)⟩,
   ⟨areaIndex (1,3,4),true,(799973/1000000)⟩, ⟨areaIndex (1,2,3),true,(332149/1000000)⟩, ⟨areaIndex (0,3,4),true,(717087/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(11773/100000)⟩, ⟨areaIndex (1,4,8),true,(276181/1000000)⟩, ⟨areaIndex (0,4,8),true,(64469/250000)⟩,
   ⟨areaIndex (3,4,7),false,(86089/200000)⟩, ⟨areaIndex (1,2,7),true,(146149/1000000)⟩, ⟨areaIndex (0,4,7),true,(238743/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 26,[4, 44, 19, 207, 17],⟨areaIndex (1,2,4),true,(463259/1000000)⟩⟩, .regular ⟨.polynomial 59,[2, 208, 6, 5, 187],⟨areaIndex (0,2,3),true,(62161/125000)⟩⟩,
   .regular ⟨.polynomial 60,[192, 19, 0, 4, 209],⟨areaIndex (0,3,5),false,(137883/250000)⟩⟩, .regular ⟨.polynomial 61,[3, 5, 222, 6, 193],⟨areaIndex (1,4,5),true,(32423/200000)⟩⟩,
   .regular ⟨.polynomial 28,[194, 161, 223, 211, 6],⟨areaIndex (0,2,4),false,(277907/500000)⟩⟩, .regular ⟨.polynomial 41,[4, 7, 1, 212, 162],⟨areaIndex (1,3,4),true,(413747/500000)⟩⟩,
   .regular ⟨.polynomial 41,[5, 8, 2, 213, 192],⟨areaIndex (2,4,5),true,(301249/1000000)⟩⟩, .regular ⟨.polynomial 41,[193, 164, 6, 9, 214],⟨areaIndex (1,4,5),false,(16787/100000)⟩⟩,
   .regular ⟨.polynomial 47,[229, 1, 227, 27, 0],⟨areaIndex (0,2,5),true,(174471/500000)⟩⟩, .regular ⟨.polynomial 62,[6, 1, 230, 11, 228],⟨areaIndex (1,3,5),false,(138363/200000)⟩⟩,
   .regular ⟨.polynomial 63,[0, 5, 12, 233, 6, 8, 1],⟨areaIndex (1,3,4),false,(98747/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(98747/125000)⟩, ⟨areaIndex (1,3,5),false,(138363/200000)⟩, ⟨areaIndex (0,2,5),true,(174471/500000)⟩,
   ⟨areaIndex (1,4,5),false,(16787/100000)⟩, ⟨areaIndex (2,4,5),true,(301249/1000000)⟩, ⟨areaIndex (1,3,4),true,(413747/500000)⟩,
   ⟨areaIndex (0,2,4),false,(277907/500000)⟩, ⟨areaIndex (1,4,5),true,(32423/200000)⟩, ⟨areaIndex (0,3,5),false,(137883/250000)⟩,
   ⟨areaIndex (0,2,3),true,(62161/125000)⟩, ⟨areaIndex (1,2,4),true,(463259/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 5) (u := 0)
    (index := areaIndex (1,3,4)) (low := (413747/500000))
    (high := (98747/125000)) hb16
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmmmStage2
