module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmpppmmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpppmmpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((30001/250000),(812191/1000000)), ((21139/200000),(247591/500000)), ((251989/500000),(440333/500000)), ((83193/200000),(899631/1000000)), ((251989/500000),(440333/500000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105679/1000000),(556749/1000000)), ((53251/250000),(35777/50000)), ((401407/1000000),(393833/500000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((30001/250000),(460767/1000000))]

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
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (2,4,7) true,
   Bracket.fact (2,4,8) true, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false,
   Bracket.fact (1,4,7) true, Bracket.fact (1,4,8) false, Bracket.fact (5,7,9) true,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false,
   Bracket.fact (4,8,9) true, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(422338895013/500000000000)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,5,9),false,(364119215563/500000000000)⟩,
   ⟨areaIndex (2,4,9),false,(248011/500000)⟩, ⟨areaIndex (2,4,5),false,(440333/500000)⟩, ⟨areaIndex (2,3,5),false,(474708116059/500000000000)⟩,
   ⟨areaIndex (1,4,5),false,(440333/500000)⟩, ⟨areaIndex (1,2,5),false,(774971/1000000)⟩, ⟨areaIndex (1,2,4),false,(774971/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(219999/250000)⟩, ⟨areaIndex (0,3,4),false,(365419083571/500000000000)⟩, ⟨areaIndex (0,2,4),false,(440333/500000)⟩,
   ⟨areaIndex (0,2,3),false,(5557477719/6250000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (2,3,4),true,(59667/500000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (422338895013/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116807/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (364119215563/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (248011/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (440333/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (474708116059/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (440333/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (774971/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (774971/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (219999/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (365419083571/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (440333/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (5557477719/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (59667/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (3,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,3,4,5,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 2 4 0 3 5 7

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 2 4 0 3 7 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 2 5 0 3 4 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 3 5 1 2 4 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 3 5 2 4 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 3 7 0 4 5 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 3 8 0 4 5 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 3 8 2 4 5 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 3 9 0 2 4 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 4 8 2 3 5 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 4 8 2 5 7 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 5 8 0 3 4 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 7 8 0 2 4 5

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,2,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,3,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,2,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,4,7,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,5,7,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,5,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (3,4,5,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def terms27 : SignedPoly := [((1),[(2,5,9),(2,5,8)]), ((1023/1000),[(2,5,9)]), ((-1023/1000),[(2,8,9)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 8) (e := 5) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(4,7,8)]), ((-1),[(5,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation33 : Relation := .fan (0,2,4) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,3,4) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,3,9) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (2,5,8) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (2,5,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (3,4,7) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (4,5,9) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (4,7,9) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨0,2,4,7,8⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨4,0,2,7,8⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨4,2,5,7,8⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨7,2,4,5,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 2 7 0 3 4 9

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 5 8 2 3 4 9

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (0,4,7,9)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (2,3,5,7)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (4,7,8,9)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 2 5 0 3 4 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨7,0,2,4,5⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 4 8 2 3 5 9

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (2,3,5,9)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 0 7 2 3 4 5

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (0,2,3,8)

def clause60 : Clause := [(relation60.index facts false).getD []]

def terms61 : SignedPoly := [((1),[(0,5,9),(2,5,9)]), ((1023/1000),[(0,5,9)]), ((1023/1000),[(0,2,5)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation62 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨5,2,3,4,7⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 5 7 2 3 4 9

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (3,4,7,8)

def clause65 : Clause := [(relation65.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   clause61_holds S hs,
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 21, 19],⟨areaIndex (4,5,8),false,(79607/200000)⟩⟩, .regular ⟨.polynomial 1,[49, 42, 47, 46, 10],⟨areaIndex (0,3,5),true,(117941/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[52, 26, 51, 28, 6],⟨areaIndex (0,2,7),true,(411/4000)⟩⟩, .regular ⟨.polynomial 3,[33, 26, 31, 30, 8],⟨areaIndex (2,4,9),true,(12881/125000)⟩⟩,
   .regular ⟨.polynomial 4,[55, 29, 54, 37, 12],⟨areaIndex (0,4,8),true,(29191/250000)⟩⟩, .regular ⟨.polynomial 5,[39, 30, 38, 32, 13],⟨areaIndex (4,5,8),true,(29191/250000)⟩⟩,
   .regular ⟨.polynomial 6,[4, 32, 49, 36, 53, 33, 17],⟨areaIndex (3,5,7),true,(123253/1000000)⟩⟩, .regular ⟨.polynomial 7,[54, 3, 46, 37, 53, 33, 18],⟨areaIndex (3,7,9),true,(1748/15625)⟩⟩,
   .regular ⟨.polynomial 8,[56, 32, 30, 57, 55, 35, 13],⟨areaIndex (0,4,7),true,(122639/1000000)⟩⟩, .regular ⟨.polynomial 9,[46, 28, 34, 44, 42, 38, 10],⟨areaIndex (1,2,8),true,(176901/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[36, 29, 26, 39, 35, 3, 11],⟨areaIndex (2,7,8),true,(13029/100000)⟩⟩, .regular ⟨.polynomial 11,[56, 3, 28, 58, 52, 33, 20],⟨areaIndex (3,5,7),true,(32441/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(32441/250000)⟩, ⟨areaIndex (2,7,8),true,(13029/100000)⟩, ⟨areaIndex (1,2,8),true,(176901/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(122639/1000000)⟩, ⟨areaIndex (3,7,9),true,(1748/15625)⟩, ⟨areaIndex (3,5,7),true,(123253/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(29191/250000)⟩, ⟨areaIndex (0,4,8),true,(29191/250000)⟩, ⟨areaIndex (2,4,9),true,(12881/125000)⟩,
   ⟨areaIndex (0,2,7),true,(411/4000)⟩, ⟨areaIndex (0,3,5),true,(117941/1000000)⟩, ⟨areaIndex (4,5,8),false,(79607/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[57, 30, 53, 33, 56, 31, 12],⟨areaIndex (0,3,8),true,(117367/1000000)⟩⟩, .regular ⟨.polynomial 13,[40, 31, 36, 34, 9, 32, 13],⟨areaIndex (2,3,8),true,(59237/500000)⟩⟩,
   .regular ⟨.polynomial 14,[40, 60, 5, 42, 11, 34, 25],⟨areaIndex (3,7,9),true,(11219/100000)⟩⟩, .regular ⟨.polynomial 15,[44, 31, 3, 40, 39, 36, 14],⟨areaIndex (2,3,7),true,(149237/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[40, 30, 29, 41, 39, 32, 15],⟨areaIndex (2,7,9),true,(54323/500000)⟩⟩, .regular ⟨.polynomial 17,[37, 59, 61, 36, 63, 11, 27],⟨areaIndex (5,8,9),true,(144721/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[45, 58, 63, 7, 67, 34, 29],⟨areaIndex (5,7,8),true,(96867/1000000)⟩⟩, .regular ⟨.polynomial 19,[16, 59, 8],⟨areaIndex (0,2,8),true,(8151/25000)⟩⟩,
   .regular ⟨.polynomial 20,[67, 59, 5],⟨areaIndex (0,3,9),true,(29819/100000)⟩⟩, .regular ⟨.polynomial 21,[11, 54, 46],⟨areaIndex (1,2,4),true,(362901/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[26, 47, 16],⟨areaIndex (2,5,8),false,(335451/500000)⟩⟩, .regular ⟨.polynomial 23,[48, 12, 39],⟨areaIndex (2,4,7),true,(31629/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(31629/100000)⟩, ⟨areaIndex (2,5,8),false,(335451/500000)⟩, ⟨areaIndex (1,2,4),true,(362901/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(29819/100000)⟩, ⟨areaIndex (0,2,8),true,(8151/25000)⟩, ⟨areaIndex (5,7,8),true,(96867/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(144721/1000000)⟩, ⟨areaIndex (2,7,9),true,(54323/500000)⟩, ⟨areaIndex (2,3,7),true,(149237/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(11219/100000)⟩, ⟨areaIndex (2,3,8),true,(59237/500000)⟩, ⟨areaIndex (0,3,8),true,(117367/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[48, 13, 5],⟨areaIndex (2,5,8),true,(320157/1000000)⟩⟩, .regular ⟨.polynomial 25,[49, 8, 38],⟨areaIndex (2,5,9),true,(147323/500000)⟩⟩,
   .regular ⟨.polynomial 26,[47, 45, 20],⟨areaIndex (3,4,5),true,(75691/250000)⟩⟩, .support 27 ⟨areaIndex (2,5,9), areaIndex (2,5,8), areaIndex (2,8,9), (1023/1000)⟩ [1, 4] ⟨areaIndex (2,8,9),true,(101411/1000000)⟩,
   .regular ⟨.polynomial 28,[1],⟨areaIndex (2,3,5),false,(174309/250000)⟩⟩, .regular ⟨.polynomial 29,[56],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[42, 14, 77, 27, 75, 57, 3],⟨areaIndex (4,5,7),true,(2814/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[43, 15, 78, 28, 73, 6, 50],⟨areaIndex (5,7,8),true,(58379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[43, 8, 23, 29, 11, 60, 52],⟨areaIndex (3,7,9),true,(166693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[44, 58, 28, 13, 12, 61, 53],⟨areaIndex (3,8,9),true,(28667/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[43, 48, 72, 29, 86, 12, 70],⟨areaIndex (1,2,8),true,(178571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,1,5, false⟩,[43, 60, 68, 0, 42, 41],⟨areaIndex (1,5,8),false,(762299/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(762299/1000000)⟩, ⟨areaIndex (1,2,8),true,(178571/1000000)⟩, ⟨areaIndex (3,8,9),true,(28667/250000)⟩,
   ⟨areaIndex (3,7,9),true,(166693/1000000)⟩, ⟨areaIndex (5,7,8),true,(58379/500000)⟩, ⟨areaIndex (4,5,7),true,(2814/15625)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(174309/250000)⟩, ⟨areaIndex (2,8,9),true,(101411/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(75691/250000)⟩, ⟨areaIndex (2,5,9),true,(147323/500000)⟩, ⟨areaIndex (2,5,8),true,(320157/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[0, 4, 67, 68, 72, 10, 8],⟨areaIndex (2,7,9),true,(59313/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[8, 25, 61, 21, 67, 41],⟨areaIndex (2,4,7),false,(29169/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,9, false⟩,[9, 26, 62, 22, 41, 58, 38],⟨areaIndex (4,7,9),false,(327359/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[43, 8, 63, 15, 89, 88],⟨areaIndex (0,2,7),true,(1667/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[44, 9, 64, 16, 44],⟨areaIndex (4,5,7),false,(29461/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[3, 57, 30, 66, 91, 32],⟨areaIndex (0,4,8),true,(26037/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[4, 58, 31, 67, 69, 11],⟨areaIndex (4,5,8),true,(8709/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[45, 56, 6, 67, 29, 62, 9],⟨areaIndex (3,7,8),true,(4951/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[45, 1, 63, 65, 91, 35, 87],⟨areaIndex (0,7,8),true,(97719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[46, 2, 64, 66, 12, 60, 58],⟨areaIndex (7,8,9),true,(701/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[7, 0, 60, 62, 91, 89, 87],⟨areaIndex (0,5,8),true,(5971/50000)⟩⟩, .regular ⟨.polynomial 30,[2, 63],⟨areaIndex (0,2,4),true,(697569/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(697569/1000000)⟩, ⟨areaIndex (0,5,8),true,(5971/50000)⟩, ⟨areaIndex (7,8,9),true,(701/5000)⟩,
   ⟨areaIndex (0,7,8),true,(97719/1000000)⟩, ⟨areaIndex (3,7,8),true,(4951/50000)⟩, ⟨areaIndex (4,5,8),true,(8709/62500)⟩,
   ⟨areaIndex (0,4,8),true,(26037/200000)⟩, ⟨areaIndex (4,5,7),false,(29461/62500)⟩, ⟨areaIndex (0,2,7),true,(1667/15625)⟩,
   ⟨areaIndex (4,7,9),false,(327359/500000)⟩, ⟨areaIndex (2,4,7),false,(29169/50000)⟩, ⟨areaIndex (2,7,9),true,(59313/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[3, 64],⟨areaIndex (0,4,9),true,(697569/1000000)⟩⟩, .regular ⟨.polynomial 32,[65, 17],⟨areaIndex (2,4,5),true,(11197/15625)⟩⟩,
   .regular ⟨.polynomial 33,[61, 8, 75],⟨areaIndex (0,2,8),false,(657481/1000000)⟩⟩, .regular ⟨.polynomial 34,[38, 9, 72],⟨areaIndex (0,3,4),true,(42569/125000)⟩⟩,
   .regular ⟨.polynomial 35,[99, 91, 19],⟨areaIndex (0,3,9),true,(352693/1000000)⟩⟩, .regular ⟨.polynomial 36,[77, 42, 21],⟨areaIndex (2,5,8),true,(21253/62500)⟩⟩,
   .regular ⟨.polynomial 37,[78, 17, 67],⟨areaIndex (2,5,9),true,(152313/500000)⟩⟩, .regular ⟨.polynomial 0,[76, 74, 12],⟨areaIndex (3,4,5),true,(10167/31250)⟩⟩,
   .regular ⟨.polynomial 38,[77, 12, 72],⟨areaIndex (3,4,7),true,(14251/50000)⟩⟩, .regular ⟨.polynomial 39,[14, 71, 39],⟨areaIndex (4,5,9),true,(75413/200000)⟩⟩,
   .regular ⟨.polynomial 40,[74, 72, 12],⟨areaIndex (4,7,9),true,(1631/5000)⟩⟩, .regular ⟨.polynomial 41,[11, 14, 19, 17, 8],⟨areaIndex (0,4,7),true,(124801/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(124801/1000000)⟩, ⟨areaIndex (4,7,9),true,(1631/5000)⟩, ⟨areaIndex (4,5,9),true,(75413/200000)⟩,
   ⟨areaIndex (3,4,7),true,(14251/50000)⟩, ⟨areaIndex (3,4,5),true,(10167/31250)⟩, ⟨areaIndex (2,5,9),true,(152313/500000)⟩,
   ⟨areaIndex (2,5,8),true,(21253/62500)⟩, ⟨areaIndex (0,3,9),true,(352693/1000000)⟩, ⟨areaIndex (0,3,4),true,(42569/125000)⟩,
   ⟨areaIndex (0,2,8),false,(657481/1000000)⟩, ⟨areaIndex (2,4,5),true,(11197/15625)⟩, ⟨areaIndex (0,4,9),true,(697569/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 1,[8, 101, 7, 105, 69],⟨areaIndex (0,3,5),true,(36311/250000)⟩⟩, .regular ⟨.polynomial 42,[72, 32, 110, 91, 11],⟨areaIndex (0,2,3),false,(841373/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[14, 86, 111, 38, 66],⟨areaIndex (0,2,7),true,(21413/200000)⟩⟩, .regular ⟨.polynomial 3,[93, 8, 91, 13, 34],⟨areaIndex (2,4,9),true,(147721/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[16, 80, 4, 89, 26],⟨areaIndex (0,4,8),true,(65549/500000)⟩⟩, .regular ⟨.polynomial 44,[0, 1, 16, 90, 76],⟨areaIndex (4,8,9),true,(47827/500000)⟩⟩,
   .regular ⟨.polynomial 45,[16, 86, 2, 10, 66],⟨areaIndex (2,3,4),true,(33949/250000)⟩⟩, .regular ⟨.polynomial 46,[17, 83, 92, 36, 29],⟨areaIndex (4,5,8),true,(35737/250000)⟩⟩,
   .regular ⟨.polynomial 47,[44, 81, 92, 9, 27],⟨areaIndex (2,7,9),true,(126759/1000000)⟩⟩, .regular ⟨.polynomial 6,[8, 45, 112, 2, 116, 19, 80],⟨areaIndex (3,5,7),true,(142179/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[18, 94, 13, 119, 117, 20, 41],⟨areaIndex (0,4,7),true,(7161/40000)⟩⟩, .regular ⟨.polynomial 48,[19, 2, 91, 8, 18, 47, 80],⟨areaIndex (2,3,7),true,(37427/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(37427/200000)⟩, ⟨areaIndex (0,4,7),true,(7161/40000)⟩, ⟨areaIndex (3,5,7),true,(142179/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(126759/1000000)⟩, ⟨areaIndex (4,5,8),true,(35737/250000)⟩, ⟨areaIndex (2,3,4),true,(33949/250000)⟩,
   ⟨areaIndex (4,8,9),true,(47827/500000)⟩, ⟨areaIndex (0,4,8),true,(65549/500000)⟩, ⟨areaIndex (2,4,9),true,(147721/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(21413/200000)⟩, ⟨areaIndex (0,2,3),false,(841373/1000000)⟩, ⟨areaIndex (0,3,5),true,(36311/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 10,[48, 91, 88, 101, 97, 2, 73],⟨areaIndex (2,7,8),true,(69621/500000)⟩⟩, .regular ⟨.polynomial 11,[118, 40, 15, 120, 114, 16, 82],⟨areaIndex (3,5,7),true,(14783/100000)⟩⟩,
   .regular ⟨.polynomial 12,[119, 40, 115, 95, 25, 93, 74],⟨areaIndex (0,3,8),true,(60073/500000)⟩⟩, .regular ⟨.polynomial 13,[25, 41, 20, 96, 11, 94, 75],⟨areaIndex (2,3,8),true,(29417/200000)⟩⟩,
   .regular ⟨.polynomial 49,[96, 22, 12, 95, 104, 8, 46],⟨areaIndex (5,8,9),true,(23961/125000)⟩⟩, .regular ⟨.polynomial 19,[14, 32, 4],⟨areaIndex (0,2,8),true,(172013/500000)⟩⟩,
   .regular ⟨.polynomial 50,[7, 87, 117],⟨areaIndex (4,7,9),false,(607971/1000000)⟩⟩, .regular ⟨.polynomial 51,[7, 103, 5],⟨areaIndex (2,3,5),true,(85593/200000)⟩⟩,
   .regular ⟨.polynomial 23,[105, 7, 96],⟨areaIndex (2,4,7),true,(162621/500000)⟩⟩, .regular ⟨.polynomial 24,[105, 8, 49],⟨areaIndex (2,5,8),true,(349/1000)⟩⟩,
   .regular ⟨.polynomial 25,[106, 13, 95],⟨areaIndex (2,5,9),true,(312759/1000000)⟩⟩, .regular ⟨.polynomial 26,[104, 102, 15],⟨areaIndex (3,4,5),true,(82237/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(82237/250000)⟩, ⟨areaIndex (2,5,9),true,(312759/1000000)⟩, ⟨areaIndex (2,5,8),true,(349/1000)⟩,
   ⟨areaIndex (2,4,7),true,(162621/500000)⟩, ⟨areaIndex (2,3,5),true,(85593/200000)⟩, ⟨areaIndex (4,7,9),false,(607971/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(172013/500000)⟩, ⟨areaIndex (5,8,9),true,(23961/125000)⟩, ⟨areaIndex (2,3,8),true,(29417/200000)⟩,
   ⟨areaIndex (0,3,8),true,(60073/500000)⟩, ⟨areaIndex (3,5,7),true,(14783/100000)⟩, ⟨areaIndex (2,7,8),true,(69621/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 52,[100, 18, 38],⟨areaIndex (4,7,9),true,(164427/500000)⟩⟩, .regular ⟨.polynomial 28,[1],⟨areaIndex (2,3,5),false,(167763/250000)⟩⟩,
   .regular ⟨.polynomial 28,[6],⟨areaIndex (3,4,5),false,(114407/200000)⟩⟩, .regular ⟨.polynomial 29,[20],⟨areaIndex (2,4,5),false,(216051/250000)⟩⟩,
   .regular ⟨.polynomial 29,[38],⟨areaIndex (2,3,4),false,(4428/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[27, 17, 136, 26, 42, 7, 108],⟨areaIndex (5,7,8),true,(31793/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[101, 9, 19, 27, 37, 118, 110],⟨areaIndex (3,7,9),true,(47227/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[102, 116, 26, 13, 38, 119, 111],⟨areaIndex (3,8,9),true,(15053/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[6, 18, 116, 20, 25, 4],⟨areaIndex (2,4,7),false,(133809/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[7, 19, 117, 21, 43, 9],⟨areaIndex (4,5,7),true,(101727/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[6, 0, 118, 13, 30, 11],⟨areaIndex (2,7,9),true,(133603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[7, 1, 119, 14, 7],⟨areaIndex (4,5,7),false,(222981/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(222981/500000)⟩, ⟨areaIndex (2,7,9),true,(133603/1000000)⟩, ⟨areaIndex (4,5,7),true,(101727/500000)⟩,
   ⟨areaIndex (2,4,7),false,(133809/250000)⟩, ⟨areaIndex (3,8,9),true,(15053/125000)⟩, ⟨areaIndex (3,7,9),true,(47227/250000)⟩,
   ⟨areaIndex (5,7,8),true,(31793/250000)⟩, ⟨areaIndex (2,3,4),false,(4428/15625)⟩, ⟨areaIndex (2,4,5),false,(216051/250000)⟩,
   ⟨areaIndex (3,4,5),false,(114407/200000)⟩, ⟨areaIndex (2,3,5),false,(167763/250000)⟩, ⟨areaIndex (4,7,9),true,(164427/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[3, 112, 23, 121, 48, 25],⟨areaIndex (0,4,8),true,(19039/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[4, 113, 24, 122, 47, 3],⟨areaIndex (4,5,8),true,(31973/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[100, 111, 3, 122, 22, 117, 6],⟨areaIndex (3,7,8),true,(103409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[12, 1, 118, 120, 146, 28, 142],⟨areaIndex (0,7,8),true,(21397/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[13, 2, 119, 121, 9, 15, 113],⟨areaIndex (7,8,9),true,(158147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[22, 0, 35, 117, 146, 144, 142],⟨areaIndex (0,5,8),true,(30363/250000)⟩⟩,
   .regular ⟨.polynomial 30,[2, 118],⟨areaIndex (0,2,4),true,(141367/200000)⟩⟩, .regular ⟨.polynomial 31,[3, 119],⟨areaIndex (0,4,9),true,(141367/200000)⟩⟩,
   .regular ⟨.polynomial 32,[120, 14],⟨areaIndex (2,4,5),true,(363511/500000)⟩⟩, .regular ⟨.polynomial 34,[30, 8, 126],⟨areaIndex (0,3,4),true,(182729/500000)⟩⟩,
   .regular ⟨.polynomial 35,[153, 145, 15],⟨areaIndex (0,3,9),true,(93727/250000)⟩⟩, .regular ⟨.polynomial 36,[131, 34, 17],⟨areaIndex (2,5,8),true,(179707/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(179707/500000)⟩, ⟨areaIndex (0,3,9),true,(93727/250000)⟩, ⟨areaIndex (0,3,4),true,(182729/500000)⟩,
   ⟨areaIndex (2,4,5),true,(363511/500000)⟩, ⟨areaIndex (0,4,9),true,(141367/200000)⟩, ⟨areaIndex (0,2,4),true,(141367/200000)⟩,
   ⟨areaIndex (0,5,8),true,(30363/250000)⟩, ⟨areaIndex (7,8,9),true,(158147/1000000)⟩, ⟨areaIndex (0,7,8),true,(21397/200000)⟩,
   ⟨areaIndex (3,7,8),true,(103409/1000000)⟩, ⟨areaIndex (4,5,8),true,(31973/200000)⟩, ⟨areaIndex (0,4,8),true,(19039/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 37,[132, 13, 121],⟨areaIndex (2,5,9),true,(319603/1000000)⟩⟩, .regular ⟨.polynomial 0,[130, 128, 11],⟨areaIndex (3,4,5),true,(69173/200000)⟩⟩,
   .regular ⟨.polynomial 38,[131, 11, 126],⟨areaIndex (3,4,7),true,(289409/1000000)⟩⟩, .regular ⟨.polynomial 39,[13, 45, 34],⟨areaIndex (4,5,9),true,(447207/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[128, 46, 11],⟨areaIndex (4,7,9),true,(346801/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 154, 6, 158, 122],⟨areaIndex (0,3,5),true,(4859/31250)⟩⟩,
   .regular ⟨.polynomial 42,[125, 28, 163, 47, 9],⟨areaIndex (0,2,3),false,(795497/1000000)⟩⟩, .regular ⟨.polynomial 2,[12, 139, 164, 34, 27],⟨areaIndex (0,2,7),true,(22213/200000)⟩⟩,
   .regular ⟨.polynomial 3,[49, 7, 144, 11, 30],⟨areaIndex (2,4,9),true,(20679/125000)⟩⟩, .regular ⟨.polynomial 43,[14, 133, 46, 142, 24],⟨areaIndex (0,4,8),true,(76961/500000)⟩⟩,
   .regular ⟨.polynomial 44,[0, 1, 14, 143, 129],⟨areaIndex (4,8,9),true,(103557/1000000)⟩⟩, .regular ⟨.polynomial 45,[14, 139, 2, 9, 119],⟨areaIndex (2,3,4),true,(18473/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(18473/125000)⟩, ⟨areaIndex (4,8,9),true,(103557/1000000)⟩, ⟨areaIndex (0,4,8),true,(76961/500000)⟩,
   ⟨areaIndex (2,4,9),true,(20679/125000)⟩, ⟨areaIndex (0,2,7),true,(22213/200000)⟩, ⟨areaIndex (0,2,3),false,(795497/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(4859/31250)⟩, ⟨areaIndex (4,7,9),true,(346801/1000000)⟩, ⟨areaIndex (4,5,9),true,(447207/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(289409/1000000)⟩, ⟨areaIndex (3,4,5),true,(69173/200000)⟩, ⟨areaIndex (2,5,9),true,(319603/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 46,[15, 136, 145, 26, 27],⟨areaIndex (4,5,8),true,(80837/500000)⟩⟩, .regular ⟨.polynomial 53,[35, 121, 12, 11, 16],⟨areaIndex (3,5,9),false,(313803/500000)⟩⟩,
   .regular ⟨.polynomial 47,[41, 135, 146, 9, 26],⟨areaIndex (2,7,9),true,(70073/500000)⟩⟩, .regular ⟨.polynomial 6,[9, 42, 166, 3, 170, 18, 134],⟨areaIndex (3,5,7),true,(29961/200000)⟩⟩,
   .regular ⟨.polynomial 8,[18, 148, 13, 173, 171, 19, 38],⟨areaIndex (0,4,7),true,(191513/1000000)⟩⟩, .regular ⟨.polynomial 54,[19, 16, 145, 174, 18, 20, 134],⟨areaIndex (2,3,5),true,(452293/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[20, 3, 146, 10, 19, 45, 135],⟨areaIndex (2,3,7),true,(208503/1000000)⟩⟩, .regular ⟨.polynomial 10,[46, 146, 143, 1, 152, 3, 40],⟨areaIndex (2,7,8),true,(37691/250000)⟩⟩,
   .regular ⟨.polynomial 11,[173, 37, 16, 175, 169, 17, 137],⟨areaIndex (3,5,7),true,(79491/500000)⟩⟩, .regular ⟨.polynomial 12,[174, 37, 170, 150, 25, 148, 129],⟨areaIndex (0,3,8),true,(609/5000)⟩⟩,
   .regular ⟨.polynomial 13,[25, 38, 21, 151, 13, 149, 130],⟨areaIndex (2,3,8),true,(39263/250000)⟩⟩, .regular ⟨.polynomial 49,[151, 23, 14, 150, 159, 10, 42],⟨areaIndex (5,8,9),true,(225293/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(225293/1000000)⟩, ⟨areaIndex (2,3,8),true,(39263/250000)⟩, ⟨areaIndex (0,3,8),true,(609/5000)⟩,
   ⟨areaIndex (3,5,7),true,(79491/500000)⟩, ⟨areaIndex (2,7,8),true,(37691/250000)⟩, ⟨areaIndex (2,3,7),true,(208503/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(452293/1000000)⟩, ⟨areaIndex (0,4,7),true,(191513/1000000)⟩, ⟨areaIndex (3,5,7),true,(29961/200000)⟩,
   ⟨areaIndex (2,7,9),true,(70073/500000)⟩, ⟨areaIndex (3,5,9),false,(313803/500000)⟩, ⟨areaIndex (4,5,8),true,(80837/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 19,[16, 32, 4],⟨areaIndex (0,2,8),true,(184407/500000)⟩⟩, .regular ⟨.polynomial 50,[8, 142, 172],⟨areaIndex (4,7,9),false,(595483/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[7, 158, 5],⟨areaIndex (2,3,5),true,(92097/200000)⟩⟩, .regular ⟨.polynomial 23,[160, 7, 151],⟨areaIndex (2,4,7),true,(84191/250000)⟩⟩,
   .regular ⟨.polynomial 24,[160, 8, 46],⟨areaIndex (2,5,8),true,(46367/125000)⟩⟩, .regular ⟨.polynomial 25,[161, 14, 150],⟨areaIndex (2,5,9),true,(163073/500000)⟩⟩,
   .regular ⟨.polynomial 26,[159, 157, 17],⟨areaIndex (3,4,5),true,(173837/500000)⟩⟩, .regular ⟨.polynomial 52,[155, 20, 38],⟨areaIndex (4,7,9),true,(22169/62500)⟩⟩,
   .regular ⟨.polynomial 28,[1],⟨areaIndex (2,3,5),false,(326163/500000)⟩⟩, .regular ⟨.polynomial 28,[6],⟨areaIndex (3,4,5),false,(107903/200000)⟩⟩,
   .regular ⟨.polynomial 29,[22],⟨areaIndex (2,4,5),false,(106527/125000)⟩⟩, .regular ⟨.polynomial 29,[38],⟨areaIndex (2,3,4),false,(136489/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(136489/500000)⟩, ⟨areaIndex (2,4,5),false,(106527/125000)⟩, ⟨areaIndex (3,4,5),false,(107903/200000)⟩,
   ⟨areaIndex (2,3,5),false,(326163/500000)⟩, ⟨areaIndex (4,7,9),true,(22169/62500)⟩, ⟨areaIndex (3,4,5),true,(173837/500000)⟩,
   ⟨areaIndex (2,5,9),true,(163073/500000)⟩, ⟨areaIndex (2,5,8),true,(46367/125000)⟩, ⟨areaIndex (2,4,7),true,(84191/250000)⟩,
   ⟨areaIndex (2,3,5),true,(92097/200000)⟩, ⟨areaIndex (4,7,9),false,(595483/1000000)⟩, ⟨areaIndex (0,2,8),true,(184407/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[29, 17, 191, 28, 42, 7, 163],⟨areaIndex (5,7,8),true,(2659/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[156, 9, 20, 29, 38, 173, 165],⟨areaIndex (3,7,9),true,(251/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[157, 171, 28, 13, 39, 174, 166],⟨areaIndex (3,8,9),true,(12277/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[6, 18, 171, 20, 27, 4],⟨areaIndex (2,4,7),false,(501951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[7, 19, 172, 21, 43, 9],⟨areaIndex (4,5,7),true,(226753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[6, 0, 173, 13, 32, 11],⟨areaIndex (2,7,9),true,(146933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[7, 1, 174, 14, 7],⟨areaIndex (4,5,7),false,(105613/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[3, 167, 23, 176, 48, 26],⟨areaIndex (0,4,8),true,(166443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[4, 168, 24, 177, 47, 3],⟨areaIndex (4,5,8),true,(22089/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[155, 166, 3, 177, 22, 172, 6],⟨areaIndex (3,7,8),true,(104981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[12, 1, 173, 175, 201, 29, 197],⟨areaIndex (0,7,8),true,(109981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[13, 2, 174, 176, 9, 15, 168],⟨areaIndex (7,8,9),true,(8671/50000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(8671/50000)⟩, ⟨areaIndex (0,7,8),true,(109981/1000000)⟩, ⟨areaIndex (3,7,8),true,(104981/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(22089/125000)⟩, ⟨areaIndex (0,4,8),true,(166443/1000000)⟩, ⟨areaIndex (4,5,7),false,(105613/250000)⟩,
   ⟨areaIndex (2,7,9),true,(146933/1000000)⟩, ⟨areaIndex (4,5,7),true,(226753/1000000)⟩, ⟨areaIndex (2,4,7),false,(501951/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(12277/100000)⟩, ⟨areaIndex (3,7,9),true,(251/1250)⟩, ⟨areaIndex (5,7,8),true,(2659/20000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[22, 0, 37, 172, 201, 199, 197],⟨areaIndex (0,5,8),true,(1907/15625)⟩⟩, .regular ⟨.polynomial 30,[2, 173],⟨areaIndex (0,2,4),true,(709831/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 174],⟨areaIndex (0,4,9),true,(709831/1000000)⟩⟩, .regular ⟨.polynomial 32,[175, 14],⟨areaIndex (2,4,5),true,(458/625)⟩⟩,
   .regular ⟨.polynomial 34,[30, 8, 181],⟨areaIndex (0,3,4),true,(381243/1000000)⟩⟩, .regular ⟨.polynomial 35,[208, 200, 15],⟨areaIndex (0,3,9),true,(967/2500)⟩⟩,
   .regular ⟨.polynomial 37,[186, 12, 175],⟨areaIndex (2,5,9),true,(332933/1000000)⟩⟩, .regular ⟨.polynomial 0,[184, 182, 10],⟨areaIndex (3,4,5),true,(45339/125000)⟩⟩,
   .regular ⟨.polynomial 38,[185, 10, 180],⟨areaIndex (3,4,7),true,(290981/1000000)⟩⟩, .regular ⟨.polynomial 39,[12, 46, 33],⟨areaIndex (4,5,9),true,(252781/500000)⟩⟩,
   .regular ⟨.polynomial 40,[182, 47, 10],⟨areaIndex (4,7,9),true,(369977/1000000)⟩⟩, .regular ⟨.polynomial 42,[178, 26, 216, 47, 7],⟨areaIndex (0,2,3),false,(765199/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(765199/1000000)⟩, ⟨areaIndex (4,7,9),true,(369977/1000000)⟩, ⟨areaIndex (4,5,9),true,(252781/500000)⟩,
   ⟨areaIndex (3,4,7),true,(290981/1000000)⟩, ⟨areaIndex (3,4,5),true,(45339/125000)⟩, ⟨areaIndex (2,5,9),true,(332933/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(967/2500)⟩, ⟨areaIndex (0,3,4),true,(381243/1000000)⟩, ⟨areaIndex (2,4,5),true,(458/625)⟩,
   ⟨areaIndex (0,4,9),true,(709831/1000000)⟩, ⟨areaIndex (0,2,4),true,(709831/1000000)⟩, ⟨areaIndex (0,5,8),true,(1907/15625)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 3,[48, 5, 196, 8, 27],⟨areaIndex (2,4,9),true,(89949/500000)⟩⟩, .regular ⟨.polynomial 55,[34, 189, 197, 5, 25],⟨areaIndex (3,5,9),true,(70113/250000)⟩⟩,
   .regular ⟨.polynomial 55,[26, 48, 35, 190, 6],⟨areaIndex (2,3,9),false,(354269/1000000)⟩⟩, .regular ⟨.polynomial 43,[13, 187, 46, 196, 23],⟨areaIndex (0,4,8),true,(83499/500000)⟩⟩,
   .regular ⟨.polynomial 45,[12, 192, 3, 8, 172],⟨areaIndex (2,3,4),true,(157931/1000000)⟩⟩, .regular ⟨.polynomial 46,[13, 189, 198, 24, 25],⟨areaIndex (4,5,8),true,(177783/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[33, 174, 11, 10, 14],⟨areaIndex (3,5,9),false,(587127/1000000)⟩⟩, .regular ⟨.polynomial 56,[50, 199, 218, 39, 24],⟨areaIndex (0,2,7),true,(14537/125000)⟩⟩,
   .regular ⟨.polynomial 47,[40, 189, 200, 9, 25],⟨areaIndex (2,7,9),true,(2431/15625)⟩⟩, .regular ⟨.polynomial 8,[16, 201, 12, 226, 224, 17, 36],⟨areaIndex (0,4,7),true,(200309/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[17, 15, 198, 227, 16, 18, 187],⟨areaIndex (2,3,5),true,(238083/500000)⟩⟩, .regular ⟨.polynomial 48,[18, 2, 199, 3, 17, 43, 188],⟨areaIndex (2,3,7),true,(113859/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(113859/500000)⟩, ⟨areaIndex (2,3,5),true,(238083/500000)⟩, ⟨areaIndex (0,4,7),true,(200309/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(2431/15625)⟩, ⟨areaIndex (0,2,7),true,(14537/125000)⟩, ⟨areaIndex (3,5,9),false,(587127/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(177783/1000000)⟩, ⟨areaIndex (2,3,4),true,(157931/1000000)⟩, ⟨areaIndex (0,4,8),true,(83499/500000)⟩,
   ⟨areaIndex (2,3,9),false,(354269/1000000)⟩, ⟨areaIndex (3,5,9),true,(70113/250000)⟩, ⟨areaIndex (2,4,9),true,(89949/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 10,[44, 199, 196, 1, 205, 51, 38],⟨areaIndex (2,7,8),true,(33507/200000)⟩⟩, .regular ⟨.polynomial 11,[226, 35, 15, 228, 222, 16, 190],⟨areaIndex (3,5,7),true,(20863/125000)⟩⟩,
   .regular ⟨.polynomial 12,[227, 35, 223, 203, 23, 201, 182],⟨areaIndex (0,3,8),true,(30597/250000)⟩⟩, .regular ⟨.polynomial 13,[23, 36, 20, 204, 14, 202, 183],⟨areaIndex (2,3,8),true,(40743/250000)⟩⟩,
   .regular ⟨.polynomial 57,[14, 209, 21, 205, 212, 10, 43],⟨areaIndex (4,8,9),true,(56397/500000)⟩⟩, .regular ⟨.polynomial 19,[9, 30, 4],⟨areaIndex (0,2,8),true,(98453/250000)⟩⟩,
   .regular ⟨.polynomial 50,[8, 195, 225],⟨areaIndex (4,7,9),false,(586687/1000000)⟩⟩, .regular ⟨.polynomial 51,[7, 211, 5],⟨areaIndex (2,3,5),true,(243811/500000)⟩⟩,
   .regular ⟨.polynomial 58,[47, 17, 18],⟨areaIndex (2,5,9),false,(726143/1000000)⟩⟩, .regular ⟨.polynomial 23,[214, 8, 205],⟨areaIndex (2,4,7),true,(70707/200000)⟩⟩,
   .regular ⟨.polynomial 24,[214, 9, 45],⟨areaIndex (2,5,8),true,(78697/200000)⟩⟩, .regular ⟨.polynomial 25,[215, 14, 204],⟨areaIndex (2,5,9),true,(21349/62500)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(21349/62500)⟩, ⟨areaIndex (2,5,8),true,(78697/200000)⟩, ⟨areaIndex (2,4,7),true,(70707/200000)⟩,
   ⟨areaIndex (2,5,9),false,(726143/1000000)⟩, ⟨areaIndex (2,3,5),true,(243811/500000)⟩, ⟨areaIndex (4,7,9),false,(586687/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(98453/250000)⟩, ⟨areaIndex (4,8,9),true,(56397/500000)⟩, ⟨areaIndex (2,3,8),true,(40743/250000)⟩,
   ⟨areaIndex (0,3,8),true,(30597/250000)⟩, ⟨areaIndex (3,5,7),true,(20863/125000)⟩, ⟨areaIndex (2,7,8),true,(33507/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 26,[213, 211, 18],⟨areaIndex (3,4,5),true,(363783/1000000)⟩⟩, .regular ⟨.polynomial 52,[209, 8, 37],⟨areaIndex (4,7,9),true,(189607/500000)⟩⟩,
   .regular ⟨.polynomial 28,[1],⟨areaIndex (2,3,5),false,(636217/1000000)⟩⟩, .regular ⟨.polynomial 28,[7],⟨areaIndex (3,4,5),false,(256189/500000)⟩⟩,
   .regular ⟨.polynomial 29,[23],⟨areaIndex (2,4,5),false,(842069/1000000)⟩⟩, .regular ⟨.polynomial 29,[37],⟨areaIndex (2,3,4),false,(167/625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[30, 18, 245, 22, 41, 7, 217],⟨areaIndex (5,7,8),true,(34541/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[210, 9, 21, 23, 210],⟨areaIndex (0,2,7),false,(163411/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[211, 10, 22, 24, 38, 228, 220],⟨areaIndex (3,7,9),true,(210943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[212, 226, 29, 15, 39, 229, 221],⟨areaIndex (3,8,9),true,(4961/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[7, 20, 226, 22, 7],⟨areaIndex (2,3,7),false,(376313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[8, 21, 227, 23, 30, 6],⟨areaIndex (2,4,7),false,(237493/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(237493/500000)⟩, ⟨areaIndex (2,3,7),false,(376313/1000000)⟩, ⟨areaIndex (3,8,9),true,(4961/40000)⟩,
   ⟨areaIndex (3,7,9),true,(210943/1000000)⟩, ⟨areaIndex (0,2,7),false,(163411/500000)⟩, ⟨areaIndex (5,7,8),true,(34541/250000)⟩,
   ⟨areaIndex (2,3,4),false,(167/625)⟩, ⟨areaIndex (2,4,5),false,(842069/1000000)⟩, ⟨areaIndex (3,4,5),false,(256189/500000)⟩,
   ⟨areaIndex (2,3,5),false,(636217/1000000)⟩, ⟨areaIndex (4,7,9),true,(189607/500000)⟩, ⟨areaIndex (3,4,5),true,(363783/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[9, 22, 228, 24, 6, 8],⟨areaIndex (3,4,7),false,(373161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[10, 23, 229, 25, 45, 12],⟨areaIndex (4,5,7),true,(245417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[9, 0, 230, 16, 37, 14],⟨areaIndex (2,7,9),true,(163279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[10, 1, 231, 17, 10],⟨areaIndex (4,5,7),false,(197767/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,0,2, true⟩,[4, 224, 27, 233, 219, 8],⟨areaIndex (0,2,8),false,(149949/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[5, 225, 28, 234, 51, 31],⟨areaIndex (0,4,8),true,(178201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[6, 226, 29, 235, 50, 4],⟨areaIndex (4,5,8),true,(19153/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,5,9, true⟩,[7, 227, 30, 236, 19, 211, 224],⟨areaIndex (5,8,9),false,(428821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[23, 225, 5, 236, 28, 231, 10],⟨areaIndex (3,7,8),true,(21187/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[17, 2, 232, 234, 260, 35, 256],⟨areaIndex (0,7,8),true,(112477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[18, 3, 233, 235, 13, 20, 227],⟨areaIndex (7,8,9),true,(189037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, true⟩,[10, 231, 2, 236, 17, 12],⟨areaIndex (2,3,8),false,(7861/31250)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(7861/31250)⟩, ⟨areaIndex (7,8,9),true,(189037/1000000)⟩, ⟨areaIndex (0,7,8),true,(112477/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(21187/200000)⟩, ⟨areaIndex (5,8,9),false,(428821/1000000)⟩, ⟨areaIndex (4,5,8),true,(19153/100000)⟩,
   ⟨areaIndex (0,4,8),true,(178201/1000000)⟩, ⟨areaIndex (0,2,8),false,(149949/250000)⟩, ⟨areaIndex (4,5,7),false,(197767/500000)⟩,
   ⟨areaIndex (2,7,9),true,(163279/1000000)⟩, ⟨areaIndex (4,5,7),true,(245417/1000000)⟩, ⟨areaIndex (3,4,7),false,(373161/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[29, 1, 31, 232, 261, 259, 257],⟨areaIndex (0,5,8),true,(30621/250000)⟩⟩, .regular ⟨.polynomial 30,[3, 233],⟨areaIndex (0,2,4),true,(712327/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[4, 234],⟨areaIndex (0,4,9),true,(712327/1000000)⟩⟩, .regular ⟨.polynomial 32,[235, 20],⟨areaIndex (2,4,5),true,(369007/500000)⟩⟩,
   .regular ⟨.polynomial 34,[37, 10, 241],⟨areaIndex (0,3,4),true,(393589/1000000)⟩⟩, .regular ⟨.polynomial 35,[268, 260, 20],⟨areaIndex (0,3,9),true,(396943/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[246, 41, 23],⟨areaIndex (2,5,8),true,(398699/1000000)⟩⟩, .regular ⟨.polynomial 37,[247, 16, 236],⟨areaIndex (2,5,9),true,(349279/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[245, 243, 13],⟨areaIndex (3,4,5),true,(37753/100000)⟩⟩, .regular ⟨.polynomial 38,[246, 12, 241],⟨areaIndex (3,4,7),true,(58387/200000)⟩⟩,
   .regular ⟨.polynomial 40,[242, 41, 11],⟨areaIndex (4,7,9),true,(394831/1000000)⟩⟩, .regular ⟨.polynomial 3,[54, 3, 255, 7, 32],⟨areaIndex (2,4,9),true,(194583/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(194583/1000000)⟩, ⟨areaIndex (4,7,9),true,(394831/1000000)⟩, ⟨areaIndex (3,4,7),true,(58387/200000)⟩,
   ⟨areaIndex (3,4,5),true,(37753/100000)⟩, ⟨areaIndex (2,5,9),true,(349279/1000000)⟩, ⟨areaIndex (2,5,8),true,(398699/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(396943/1000000)⟩, ⟨areaIndex (0,3,4),true,(393589/1000000)⟩, ⟨areaIndex (2,4,5),true,(369007/500000)⟩,
   ⟨areaIndex (0,4,9),true,(712327/1000000)⟩, ⟨areaIndex (0,2,4),true,(712327/1000000)⟩, ⟨areaIndex (0,5,8),true,(30621/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 55,[40, 248, 256, 3, 30],⟨areaIndex (3,5,9),true,(301119/1000000)⟩⟩, .regular ⟨.polynomial 55,[31, 54, 41, 249, 4],⟨areaIndex (2,3,9),false,(11817/40000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 246, 52, 255, 26],⟨areaIndex (0,4,8),true,(178689/1000000)⟩⟩, .regular ⟨.polynomial 45,[11, 251, 3, 6, 231],⟨areaIndex (2,3,4),true,(6729/40000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 248, 257, 26, 28],⟨areaIndex (4,5,8),true,(192551/1000000)⟩⟩, .regular ⟨.polynomial 53,[13, 4, 9, 8, 38],⟨areaIndex (4,5,9),true,(6957/12500)⟩⟩,
   .regular ⟨.polynomial 56,[56, 258, 277, 44, 26],⟨areaIndex (0,2,7),true,(65111/500000)⟩⟩, .regular ⟨.polynomial 47,[45, 248, 259, 8, 27],⟨areaIndex (2,7,9),true,(175959/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[4, 279, 11, 1, 16, 283, 41],⟨areaIndex (0,4,7),true,(13109/62500)⟩⟩, .regular ⟨.polynomial 54,[16, 13, 257, 286, 15, 17, 246],⟨areaIndex (2,3,5),true,(249473/500000)⟩⟩,
   .regular ⟨.polynomial 48,[17, 2, 258, 3, 16, 48, 247],⟨areaIndex (2,3,7),true,(62983/250000)⟩⟩, .regular ⟨.polynomial 10,[49, 258, 255, 1, 264, 57, 43],⟨areaIndex (2,7,8),true,(7401/40000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(7401/40000)⟩, ⟨areaIndex (2,3,7),true,(62983/250000)⟩, ⟨areaIndex (2,3,5),true,(249473/500000)⟩,
   ⟨areaIndex (0,4,7),true,(13109/62500)⟩, ⟨areaIndex (2,7,9),true,(175959/1000000)⟩, ⟨areaIndex (0,2,7),true,(65111/500000)⟩,
   ⟨areaIndex (4,5,9),true,(6957/12500)⟩, ⟨areaIndex (4,5,8),true,(192551/1000000)⟩, ⟨areaIndex (2,3,4),true,(6729/40000)⟩,
   ⟨areaIndex (0,4,8),true,(178689/1000000)⟩, ⟨areaIndex (2,3,9),false,(11817/40000)⟩, ⟨areaIndex (3,5,9),true,(301119/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 11,[285, 39, 6, 287, 281, 14, 249],⟨areaIndex (3,5,7),true,(43417/250000)⟩⟩, .regular ⟨.polynomial 12,[286, 39, 282, 262, 22, 260, 241],⟨areaIndex (0,3,8),true,(122801/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[22, 40, 18, 263, 14, 261, 242],⟨areaIndex (2,3,8),true,(168243/1000000)⟩⟩, .regular ⟨.polynomial 57,[14, 268, 19, 264, 271, 10, 48],⟨areaIndex (4,8,9),true,(123219/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[264, 21, 16, 263, 272, 11, 32],⟨areaIndex (2,3,4),true,(85213/500000)⟩⟩, .regular ⟨.polynomial 60,[36, 3, 29],⟨areaIndex (0,2,3),false,(728547/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[11, 32, 6],⟨areaIndex (0,2,8),true,(106931/250000)⟩⟩, .regular ⟨.polynomial 51,[8, 271, 6],⟨areaIndex (2,3,5),true,(2593/5000)⟩⟩,
   .regular ⟨.polynomial 58,[53, 18, 19],⟨areaIndex (2,5,9),false,(630523/1000000)⟩⟩, .regular ⟨.polynomial 23,[274, 9, 265],⟨areaIndex (2,4,7),true,(14841/40000)⟩⟩,
   .regular ⟨.polynomial 24,[274, 10, 51],⟨areaIndex (2,5,8),true,(416189/1000000)⟩⟩, .regular ⟨.polynomial 25,[275, 15, 264],⟨areaIndex (2,5,9),true,(361959/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(361959/1000000)⟩, ⟨areaIndex (2,5,8),true,(416189/1000000)⟩, ⟨areaIndex (2,4,7),true,(14841/40000)⟩,
   ⟨areaIndex (2,5,9),false,(630523/1000000)⟩, ⟨areaIndex (2,3,5),true,(2593/5000)⟩, ⟨areaIndex (0,2,8),true,(106931/250000)⟩,
   ⟨areaIndex (0,2,3),false,(728547/1000000)⟩, ⟨areaIndex (2,3,4),true,(85213/500000)⟩, ⟨areaIndex (4,8,9),true,(123219/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(168243/1000000)⟩, ⟨areaIndex (0,3,8),true,(122801/1000000)⟩, ⟨areaIndex (3,5,7),true,(43417/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 26,[273, 271, 19],⟨areaIndex (3,4,5),true,(378551/1000000)⟩⟩, .regular ⟨.polynomial 52,[269, 9, 38],⟨areaIndex (4,7,9),true,(50657/125000)⟩⟩,
   .support 61 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [295, 5] ⟨areaIndex (0,2,5),true,(107039/1000000)⟩, .regular ⟨.polynomial 28,[2],⟨areaIndex (2,3,5),false,(621449/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[8],⟨areaIndex (3,4,5),false,(2407/5000)⟩⟩, .regular ⟨.polynomial 29,[12],⟨areaIndex (2,4,5),false,(414787/500000)⟩⟩,
   .regular ⟨.polynomial 29,[38],⟨areaIndex (2,3,4),false,(130993/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[13, 20, 306, 24, 42, 8, 278],⟨areaIndex (5,7,8),true,(144451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[271, 10, 23, 25, 38, 288, 280],⟨areaIndex (3,7,9),true,(221051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[272, 286, 30, 14, 39, 289, 281],⟨areaIndex (3,8,9),true,(15637/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[6, 21, 286, 23, 6],⟨areaIndex (2,3,7),false,(354781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[7, 22, 287, 24, 18, 5],⟨areaIndex (2,4,7),false,(224047/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(224047/500000)⟩, ⟨areaIndex (2,3,7),false,(354781/1000000)⟩, ⟨areaIndex (3,8,9),true,(15637/125000)⟩,
   ⟨areaIndex (3,7,9),true,(221051/1000000)⟩, ⟨areaIndex (5,7,8),true,(144451/1000000)⟩, ⟨areaIndex (2,3,4),false,(130993/500000)⟩,
   ⟨areaIndex (2,4,5),false,(414787/500000)⟩, ⟨areaIndex (3,4,5),false,(2407/5000)⟩, ⟨areaIndex (2,3,5),false,(621449/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(107039/1000000)⟩, ⟨areaIndex (4,7,9),true,(50657/125000)⟩, ⟨areaIndex (3,4,5),true,(378551/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[8, 23, 288, 25, 44, 11],⟨areaIndex (4,5,7),true,(262893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[7, 0, 289, 15, 37, 13],⟨areaIndex (2,7,9),true,(183699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[8, 1, 290, 16, 10, 13],⟨areaIndex (3,5,7),false,(115701/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[9, 2, 291, 17, 9],⟨areaIndex (4,5,7),false,(365549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[4, 284, 28, 293, 50, 31],⟨areaIndex (0,4,8),true,(191371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,3,4, false⟩,[5, 285, 29, 294, 24, 43],⟨areaIndex (3,4,8),true,(95961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[6, 286, 30, 295, 50, 5],⟨areaIndex (4,5,8),true,(207733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,4,9, true⟩,[7, 287, 31, 296, 43, 17],⟨areaIndex (4,8,9),true,(62247/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,5,9, true⟩,[8, 288, 32, 297, 20, 272, 285],⟨areaIndex (5,8,9),false,(79927/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[24, 286, 7, 297, 30, 292, 11],⟨areaIndex (3,7,8),true,(3401/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[17, 3, 293, 4, 13, 20, 287],⟨areaIndex (7,8,9),true,(10429/50000)⟩⟩, .regular ⟨.polynomial 32,[291, 15],⟨areaIndex (2,4,5),true,(744301/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(744301/1000000)⟩, ⟨areaIndex (7,8,9),true,(10429/50000)⟩, ⟨areaIndex (3,7,8),true,(3401/31250)⟩,
   ⟨areaIndex (5,8,9),false,(79927/200000)⟩, ⟨areaIndex (4,8,9),true,(62247/500000)⟩, ⟨areaIndex (4,5,8),true,(207733/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(95961/1000000)⟩, ⟨areaIndex (0,4,8),true,(191371/1000000)⟩, ⟨areaIndex (4,5,7),false,(365549/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(115701/500000)⟩, ⟨areaIndex (2,7,9),true,(183699/1000000)⟩, ⟨areaIndex (4,5,7),true,(262893/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 34,[34, 7, 6],⟨areaIndex (0,3,4),true,(410133/1000000)⟩⟩, .regular ⟨.polynomial 35,[324, 316, 16],⟨areaIndex (0,3,9),true,(407051/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[302, 38, 18],⟨areaIndex (2,5,8),true,(105619/250000)⟩⟩, .regular ⟨.polynomial 37,[303, 13, 292],⟨areaIndex (2,5,9),true,(369699/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[10, 299, 9],⟨areaIndex (3,4,5),true,(198347/500000)⟩⟩, .regular ⟨.polynomial 38,[11, 7, 297],⟨areaIndex (3,4,7),true,(297793/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[298, 10, 7],⟨areaIndex (4,7,9),true,(213037/500000)⟩⟩, .regular ⟨.polynomial 3,[38, 3, 311, 7, 27],⟨areaIndex (2,4,9),true,(21277/100000)⟩⟩,
   .regular ⟨.polynomial 55,[36, 304, 312, 3, 25],⟨areaIndex (3,5,9),true,(324911/1000000)⟩⟩, .regular ⟨.polynomial 45,[9, 305, 1, 4, 285],⟨areaIndex (2,3,4),true,(181873/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[0, 302, 311, 4, 22],⟨areaIndex (3,4,8),true,(3111/31250)⟩⟩, .regular ⟨.polynomial 63,[11, 46, 311, 6, 31],⟨areaIndex (4,5,7),true,(53473/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(53473/200000)⟩, ⟨areaIndex (3,4,8),true,(3111/31250)⟩, ⟨areaIndex (2,3,4),true,(181873/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(324911/1000000)⟩, ⟨areaIndex (2,4,9),true,(21277/100000)⟩, ⟨areaIndex (4,7,9),true,(213037/500000)⟩,
   ⟨areaIndex (3,4,7),true,(297793/1000000)⟩, ⟨areaIndex (3,4,5),true,(198347/500000)⟩, ⟨areaIndex (2,5,9),true,(369699/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(105619/250000)⟩, ⟨areaIndex (0,3,9),true,(407051/1000000)⟩, ⟨areaIndex (0,3,4),true,(410133/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 53,[12, 3, 8, 7, 32],⟨areaIndex (4,5,9),true,(312567/500000)⟩⟩, .regular ⟨.polynomial 56,[52, 313, 332, 39, 21],⟨areaIndex (0,2,7),true,(73877/500000)⟩⟩,
   .regular ⟨.polynomial 47,[40, 303, 314, 7, 22],⟨areaIndex (2,7,9),true,(202791/1000000)⟩⟩, .regular ⟨.polynomial 54,[14, 11, 311, 36, 13, 15, 300],⟨areaIndex (2,3,5),true,(263949/500000)⟩⟩,
   .regular ⟨.polynomial 48,[15, 1, 312, 2, 14, 42, 301],⟨areaIndex (2,3,7),true,(281749/1000000)⟩⟩, .regular ⟨.polynomial 10,[43, 312, 309, 1, 318, 52, 36],⟨areaIndex (2,7,8),true,(20721/100000)⟩⟩,
   .regular ⟨.polynomial 11,[339, 33, 5, 341, 335, 12, 303],⟨areaIndex (3,5,7),true,(183841/1000000)⟩⟩, .regular ⟨.polynomial 15,[3, 311, 0, 320, 319, 8, 32],⟨areaIndex (4,5,8),true,(106333/500000)⟩⟩,
   .regular ⟨.polynomial 64,[10, 309, 316, 320, 324, 8, 29],⟨areaIndex (2,4,9),true,(54481/250000)⟩⟩, .regular ⟨.polynomial 49,[317, 18, 0, 316, 325, 1, 24],⟨areaIndex (2,3,4),true,(99259/500000)⟩⟩,
   .regular ⟨.polynomial 23,[323, 4, 314],⟨areaIndex (2,4,7),true,(39321/100000)⟩⟩, .regular ⟨.polynomial 26,[12, 318, 3],⟨areaIndex (3,4,5),true,(202609/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(202609/500000)⟩, ⟨areaIndex (2,4,7),true,(39321/100000)⟩, ⟨areaIndex (2,3,4),true,(99259/500000)⟩,
   ⟨areaIndex (2,4,9),true,(54481/250000)⟩, ⟨areaIndex (4,5,8),true,(106333/500000)⟩, ⟨areaIndex (3,5,7),true,(183841/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(20721/100000)⟩, ⟨areaIndex (2,3,7),true,(281749/1000000)⟩, ⟨areaIndex (2,3,5),true,(263949/500000)⟩,
   ⟨areaIndex (2,7,9),true,(202791/1000000)⟩, ⟨areaIndex (0,2,7),true,(73877/500000)⟩, ⟨areaIndex (4,5,9),true,(312567/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 65,[13, 26, 316],⟨areaIndex (3,4,7),true,(37673/125000)⟩⟩, .regular ⟨.polynomial 28,[1],⟨areaIndex (2,3,5),false,(297391/500000)⟩⟩,
   .regular ⟨.polynomial 29,[4],⟨areaIndex (2,4,5),false,(400741/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[1, 8, 327, 10, 1],⟨areaIndex (2,3,7),false,(317941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[2, 9, 328, 11, 28, 4],⟨areaIndex (4,5,7),true,(58683/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(58683/200000)⟩, ⟨areaIndex (2,3,7),false,(317941/1000000)⟩, ⟨areaIndex (2,4,5),false,(400741/500000)⟩,
   ⟨areaIndex (2,3,5),false,(297391/500000)⟩, ⟨areaIndex (3,4,7),true,(37673/125000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def zeroTest : BaryTest := ⟨(2,4,5), 7,3,7, true⟩

def zeroInputs : List Endpoint := [⟨areaIndex (2,4,5),false,(400741/500000)⟩, ⟨areaIndex (4,5,7),true,(58683/200000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(39321/100000)⟩, ⟨areaIndex (2,3,7),false,(317941/1000000)⟩, ⟨areaIndex (3,4,7),true,(37673/125000)⟩,
   ⟨areaIndex (3,5,7),true,(183841/1000000)⟩]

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
  have hsub : zeroInputs.all (state25.contains) = true := by decide +kernel
  have hz : ∀ e ∈ zeroInputs, e.Holds (areaVars W) := fun e he =>
    hb26 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))
  have hc : zeroTest.upperAt facts (scalarBox zeroInputs) = some (-39468329/400741000000) := by decide +kernel
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hz) hc
  norm_num [BaryTest.target,zeroTest,Bracket.eval,sgArea,sarea_self₁₃,sarea_self₂₃] at hh


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpppmmpmpStage0
