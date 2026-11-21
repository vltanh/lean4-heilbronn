module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpmpppmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpppmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(356831/500000)), ((21139/200000),(65483/125000)), ((476499/1000000),(881577/1000000)), ((428527/1000000),(907/1000)), ((476499/1000000),(881577/1000000)), ((92613/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((253349/1000000),(731223/1000000)), ((73697/500000),(122657/200000)), ((114003/1000000),(183531/250000)), ((193561/500000),(448199/500000)), ((71/100),(1)), ((119863/1000000),(10696/15625))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,7) false,
   Bracket.fact (1,4,8) true, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(13276336429/15625000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(955685593/1000000000)⟩,
   ⟨areaIndex (2,3,4),false,(523501/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,9),false,(71058437299/100000000000)⟩,
   ⟨areaIndex (0,1,4),false,(389575087503/500000000000)⟩, ⟨areaIndex (0,1,3),false,(50934051127/62500000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (13276336429/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (955685593/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (523501/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (71058437299/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (389575087503/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (50934051127/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 1 2 4 5 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 7 2 3 5 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 7 1 3 5 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 7 8 2 3 4 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 7 9 0 1 3 5

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,2,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,2,4,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,3,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (4,5,7,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def terms20 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (0,2,9) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,3,5) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,2,4) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (1,3,4) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (1,3,8) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (1,4,5) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,4,5) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,5,9) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨8,0,3,4,7⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 0 7 2 3 4 9

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 1 4 2 5 7 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 1 7 2 3 4 9

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (0,3,5,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (0,4,7,8)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (1,3,5,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (2,5,7,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def terms50 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation52 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (1,2,7,8)

def clause54 : Clause := [(relation54.index facts false).getD []]

def terms55 : SignedPoly := [((-1),[(1,2,8),(2,5,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,5)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation56 : Relation := .affine (0,1,3,7)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (2,5,7,9)

def clause57 : Clause := [(relation57.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57]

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
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   clause20_holds S hbox hs,
   clause21_holds S hbox hs,
   clause22_holds S hbox hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   clause50_holds S hs,
   clause51_holds S hs,
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   clause55_holds S hs,
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 41, 20],⟨areaIndex (0,2,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 31, 15],⟨areaIndex (1,5,8),false,(618171/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[57, 45, 55, 52, 11],⟨areaIndex (0,2,5),true,(5871/62500)⟩⟩, .regular ⟨.polynomial 3,[58, 24, 0, 39, 10],⟨areaIndex (1,2,5),true,(5147/50000)⟩⟩,
   .regular ⟨.polynomial 4,[54, 21, 53, 24, 3],⟨areaIndex (2,4,7),true,(105223/1000000)⟩⟩, .regular ⟨.polynomial 5,[56, 20, 51, 27, 8],⟨areaIndex (0,3,9),true,(12391/125000)⟩⟩,
   .regular ⟨.polynomial 6,[29, 21, 28, 22, 9],⟨areaIndex (3,5,9),true,(13981/100000)⟩⟩, .regular ⟨.polynomial 7,[57, 34, 48, 43, 16],⟨areaIndex (2,4,8),true,(58069/500000)⟩⟩,
   .regular ⟨.polynomial 8,[61, 31, 53, 4, 12],⟨areaIndex (0,2,5),true,(23547/250000)⟩⟩, .regular ⟨.polynomial 9,[5, 23, 41, 27, 11],⟨areaIndex (1,5,8),true,(212621/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[31, 24, 28, 26, 12],⟨areaIndex (4,5,8),true,(23671/250000)⟩⟩, .regular ⟨.polynomial 11,[0, 66, 29, 65, 3, 64, 12],⟨areaIndex (0,1,8),true,(110537/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(110537/1000000)⟩, ⟨areaIndex (4,5,8),true,(23671/250000)⟩, ⟨areaIndex (1,5,8),true,(212621/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(23547/250000)⟩, ⟨areaIndex (2,4,8),true,(58069/500000)⟩, ⟨areaIndex (3,5,9),true,(13981/100000)⟩,
   ⟨areaIndex (0,3,9),true,(12391/125000)⟩, ⟨areaIndex (2,4,7),true,(105223/1000000)⟩, ⟨areaIndex (1,2,5),true,(5147/50000)⟩,
   ⟨areaIndex (0,2,5),true,(5871/62500)⟩, ⟨areaIndex (1,5,8),false,(618171/1000000)⟩, ⟨areaIndex (0,2,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[35, 50, 5, 61, 34, 52, 12],⟨areaIndex (0,3,7),true,(101441/1000000)⟩⟩, .regular ⟨.polynomial 13,[45, 30, 27, 48, 43, 32, 11],⟨areaIndex (2,3,7),true,(160373/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[38, 25, 30, 31, 37, 26, 15],⟨areaIndex (3,7,8),true,(19103/200000)⟩⟩, .regular ⟨.polynomial 15,[47, 53, 60, 40, 68, 28, 25],⟨areaIndex (5,7,9),true,(121649/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[65, 3, 2],⟨areaIndex (0,2,3),true,(177407/500000)⟩⟩, .regular ⟨.polynomial 17,[52, 45, 12],⟨areaIndex (1,2,4),true,(291223/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[49, 44, 3],⟨areaIndex (1,3,8),true,(56303/200000)⟩⟩, .regular ⟨.polynomial 19,[8, 31, 30],⟨areaIndex (4,5,7),true,(70171/250000)⟩⟩,
   .regular ⟨.polynomial 20,[66],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩, .regular ⟨.polynomial 21,[54],⟨areaIndex (0,1,4),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 22,[43],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 23,[39],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (0,1,4),false,(721/1000)⟩,
   ⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (4,5,7),true,(70171/250000)⟩, ⟨areaIndex (1,3,8),true,(56303/200000)⟩,
   ⟨areaIndex (1,2,4),true,(291223/1000000)⟩, ⟨areaIndex (0,2,3),true,(177407/500000)⟩, ⟨areaIndex (5,7,9),true,(121649/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(19103/200000)⟩, ⟨areaIndex (2,3,7),true,(160373/1000000)⟩, ⟨areaIndex (0,3,7),true,(101441/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[47],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 24,[46],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[5, 57, 13, 78, 73, 60, 48],⟨areaIndex (2,7,9),true,(116991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[5, 54, 68, 15, 82, 34],⟨areaIndex (0,2,8),false,(642157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[6, 55, 69, 16, 78, 10],⟨areaIndex (2,4,8),true,(127081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[7, 56, 70, 17, 23, 58, 44],⟨areaIndex (3,8,9),true,(9379/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[38, 55, 68, 82, 76, 63, 45],⟨areaIndex (3,4,7),true,(70843/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[39, 56, 69, 83, 75, 12, 1],⟨areaIndex (3,7,8),true,(4711/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,2,4, false⟩,[4, 49, 71, 81, 82, 3],⟨areaIndex (2,4,7),true,(1858/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[37, 47, 23, 14, 70, 56],⟨areaIndex (2,3,8),true,(41209/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[38, 48, 24, 15, 30, 10],⟨areaIndex (2,5,8),false,(22171/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[11, 49, 53, 1, 26, 80],⟨areaIndex (0,5,8),true,(2387/25000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(2387/25000)⟩, ⟨areaIndex (2,5,8),false,(22171/40000)⟩, ⟨areaIndex (2,3,8),true,(41209/200000)⟩,
   ⟨areaIndex (2,4,7),true,(1858/15625)⟩, ⟨areaIndex (3,7,8),true,(4711/40000)⟩, ⟨areaIndex (3,4,7),true,(70843/500000)⟩,
   ⟨areaIndex (3,8,9),true,(9379/100000)⟩, ⟨areaIndex (2,4,8),true,(127081/1000000)⟩, ⟨areaIndex (0,2,8),false,(642157/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(116991/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[12, 50, 54, 2, 32, 68],⟨areaIndex (1,5,8),true,(112017/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[13, 51, 55, 3, 13],⟨areaIndex (2,3,8),false,(107/200)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[14, 52, 56, 4, 59, 54],⟨areaIndex (4,5,8),true,(99767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[40, 19, 58, 6, 13, 14],⟨areaIndex (3,4,7),false,(6843/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[41, 1, 58, 11, 14, 15],⟨areaIndex (3,4,8),false,(104579/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[42, 2, 59, 12, 63, 56, 34],⟨areaIndex (3,8,9),true,(99747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 53, 59, 61, 63, 13],⟨areaIndex (2,4,7),true,(68883/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 54, 60, 62, 65, 36, 1],⟨areaIndex (3,7,9),true,(50993/500000)⟩⟩,
   .regular ⟨.polynomial 25,[61, 12],⟨areaIndex (2,3,5),true,(5741/8000)⟩⟩, .regular ⟨.polynomial 26,[94, 83, 18],⟨areaIndex (0,2,9),true,(302991/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[90, 10, 60],⟨areaIndex (0,3,5),true,(7037/25000)⟩⟩, .regular ⟨.polynomial 28,[82, 75, 4],⟨areaIndex (1,2,4),true,(161883/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(161883/500000)⟩, ⟨areaIndex (0,3,5),true,(7037/25000)⟩, ⟨areaIndex (0,2,9),true,(302991/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(5741/8000)⟩, ⟨areaIndex (3,7,9),true,(50993/500000)⟩, ⟨areaIndex (2,4,7),true,(68883/500000)⟩,
   ⟨areaIndex (3,8,9),true,(99747/1000000)⟩, ⟨areaIndex (3,4,8),false,(104579/500000)⟩, ⟨areaIndex (3,4,7),false,(6843/25000)⟩,
   ⟨areaIndex (4,5,8),true,(99767/1000000)⟩, ⟨areaIndex (2,3,8),false,(107/200)⟩, ⟨areaIndex (1,5,8),true,(112017/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[79, 76, 17],⟨areaIndex (1,3,4),true,(163843/500000)⟩⟩, .regular ⟨.polynomial 30,[80, 75, 17],⟨areaIndex (1,3,8),true,(12151/40000)⟩⟩,
   .regular ⟨.polynomial 31,[77, 13, 11],⟨areaIndex (1,4,5),true,(416801/1000000)⟩⟩, .regular ⟨.polynomial 32,[52, 8, 70],⟨areaIndex (4,5,7),false,(650811/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[71, 25, 36],⟨areaIndex (2,5,9),true,(8291/25000)⟩⟩, .regular ⟨.polynomial 2,[108, 96, 106, 103, 31],⟨areaIndex (0,2,5),true,(101513/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[109, 75, 0, 6, 61],⟨areaIndex (1,2,5),true,(110493/1000000)⟩⟩, .regular ⟨.polynomial 34,[7, 77, 89, 79, 32],⟨areaIndex (1,2,3),true,(13439/100000)⟩⟩,
   .regular ⟨.polynomial 35,[80, 3, 78, 77, 32],⟨areaIndex (2,4,9),true,(5723/50000)⟩⟩, .regular ⟨.polynomial 5,[40, 72, 103, 79, 31],⟨areaIndex (0,3,9),true,(192629/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[2, 73, 9, 80, 32],⟨areaIndex (1,3,9),true,(70217/500000)⟩⟩, .regular ⟨.polynomial 37,[3, 73, 9, 14, 63],⟨areaIndex (2,3,8),true,(116391/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(116391/500000)⟩, ⟨areaIndex (1,3,9),true,(70217/500000)⟩, ⟨areaIndex (0,3,9),true,(192629/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(5723/50000)⟩, ⟨areaIndex (1,2,3),true,(13439/100000)⟩, ⟨areaIndex (1,2,5),true,(110493/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(101513/1000000)⟩, ⟨areaIndex (2,5,9),true,(8291/25000)⟩, ⟨areaIndex (4,5,7),false,(650811/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(416801/1000000)⟩, ⟨areaIndex (1,3,8),true,(12151/40000)⟩, ⟨areaIndex (1,3,4),true,(163843/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 6,[15, 75, 82, 76, 34],⟨areaIndex (3,5,9),true,(123183/500000)⟩⟩, .regular ⟨.polynomial 9,[6, 75, 93, 79, 37],⟨areaIndex (1,5,8),true,(224809/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[49, 90, 104, 93, 22],⟨areaIndex (0,1,7),true,(129259/1000000)⟩⟩, .regular ⟨.polynomial 39,[94, 20, 91, 49, 23],⟨areaIndex (1,2,7),true,(6331/62500)⟩⟩,
   .regular ⟨.polynomial 40,[108, 91, 105, 14, 23],⟨areaIndex (0,1,8),true,(88211/500000)⟩⟩, .regular ⟨.polynomial 41,[113, 79, 109, 83, 27],⟨areaIndex (0,5,8),true,(48499/500000)⟩⟩,
   .regular ⟨.polynomial 42,[110, 78, 107, 34, 25],⟨areaIndex (0,7,8),true,(46859/500000)⟩⟩, .regular ⟨.polynomial 43,[91, 105, 82, 116, 89, 109, 44],⟨areaIndex (0,3,7),true,(2981/20000)⟩⟩,
   .regular ⟨.polynomial 44,[87, 95, 85, 17, 86, 96, 73],⟨areaIndex (5,7,8),true,(23637/250000)⟩⟩, .regular ⟨.polynomial 45,[84, 5, 12, 100, 91, 97, 43],⟨areaIndex (1,7,9),true,(93837/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[102, 108, 23, 0, 123, 26, 49],⟨areaIndex (5,7,9),true,(69653/500000)⟩⟩, .regular ⟨.polynomial 46,[115, 5, 85],⟨areaIndex (0,3,5),true,(141499/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(141499/500000)⟩, ⟨areaIndex (5,7,9),true,(69653/500000)⟩, ⟨areaIndex (1,7,9),true,(93837/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(23637/250000)⟩, ⟨areaIndex (0,3,7),true,(2981/20000)⟩, ⟨areaIndex (0,7,8),true,(46859/500000)⟩,
   ⟨areaIndex (0,5,8),true,(48499/500000)⟩, ⟨areaIndex (0,1,8),true,(88211/500000)⟩, ⟨areaIndex (1,2,7),true,(6331/62500)⟩,
   ⟨areaIndex (0,1,7),true,(129259/1000000)⟩, ⟨areaIndex (1,5,8),true,(224809/1000000)⟩, ⟨areaIndex (3,5,9),true,(123183/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 47,[113, 5, 84],⟨areaIndex (0,4,7),true,(139859/500000)⟩⟩, .regular ⟨.polynomial 17,[9, 101, 30],⟨areaIndex (1,2,4),true,(166031/500000)⟩⟩,
   .regular ⟨.polynomial 48,[78, 24, 88],⟨areaIndex (1,5,8),false,(148349/250000)⟩⟩, .regular ⟨.polynomial 49,[94, 92, 6],⟨areaIndex (2,5,8),true,(70137/250000)⟩⟩,
   .regular ⟨.polynomial 19,[37, 88, 7],⟨areaIndex (4,5,7),true,(57463/200000)⟩⟩, .regular ⟨.polynomial 21,[28],⟨areaIndex (0,1,4),false,(336157/500000)⟩⟩,
   .regular ⟨.polynomial 50,[22],⟨areaIndex (1,2,5),true,(13439/100000)⟩⟩, .regular ⟨.polynomial 23,[34],⟨areaIndex (3,4,5),false,(2259/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[59, 111, 12, 17, 34, 114, 102],⟨areaIndex (2,7,9),true,(60043/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[3, 108, 122, 16, 131, 7],⟨areaIndex (2,4,8),true,(141933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[4, 109, 123, 17, 24, 23, 97],⟨areaIndex (3,8,9),true,(56671/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[91, 13, 121, 20, 129, 34, 98],⟨areaIndex (3,4,7),true,(148277/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(148277/1000000)⟩, ⟨areaIndex (3,8,9),true,(56671/500000)⟩, ⟨areaIndex (2,4,8),true,(141933/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(60043/500000)⟩, ⟨areaIndex (3,4,5),false,(2259/8000)⟩, ⟨areaIndex (1,2,5),true,(13439/100000)⟩,
   ⟨areaIndex (0,1,4),false,(336157/500000)⟩, ⟨areaIndex (4,5,7),true,(57463/200000)⟩, ⟨areaIndex (2,5,8),true,(70137/250000)⟩,
   ⟨areaIndex (1,5,8),false,(148349/250000)⟩, ⟨areaIndex (1,2,4),true,(166031/500000)⟩, ⟨areaIndex (0,4,7),true,(139859/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[92, 14, 122, 21, 128, 34, 1],⟨areaIndex (3,7,8),true,(62143/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[89, 99, 23, 35, 6, 61],⟨areaIndex (2,5,8),false,(530931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[62, 100, 10, 26, 32, 14],⟨areaIndex (0,5,8),true,(12243/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[63, 101, 11, 27, 8, 119],⟨areaIndex (1,5,8),true,(228443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[64, 102, 12, 28, 109, 104],⟨areaIndex (4,5,8),true,(49963/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[90, 12, 108, 46, 63, 9],⟨areaIndex (3,4,7),false,(67507/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[91, 1, 14, 8, 64, 10],⟨areaIndex (3,4,8),false,(204817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[92, 2, 15, 9, 113, 106, 30],⟨areaIndex (3,8,9),true,(117691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 23, 109, 111, 113, 10],⟨areaIndex (2,4,7),true,(5857/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[7, 24, 110, 112, 115, 32, 1],⟨areaIndex (3,7,9),true,(124189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[42, 25, 106, 5, 109, 33, 0],⟨areaIndex (3,8,9),true,(14963/125000)⟩⟩, .regular ⟨.polynomial 51,[121, 26],⟨areaIndex (1,3,5),true,(347199/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(347199/500000)⟩, ⟨areaIndex (3,8,9),true,(14963/125000)⟩, ⟨areaIndex (3,7,9),true,(124189/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(5857/40000)⟩, ⟨areaIndex (3,8,9),true,(117691/1000000)⟩, ⟨areaIndex (3,4,8),false,(204817/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(67507/250000)⟩, ⟨areaIndex (4,5,8),true,(49963/500000)⟩, ⟨areaIndex (1,5,8),true,(228443/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(12243/125000)⟩, ⟨areaIndex (2,5,8),false,(530931/1000000)⟩, ⟨areaIndex (3,7,8),true,(62143/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 25,[113, 11],⟨areaIndex (2,3,5),true,(90517/125000)⟩⟩, .regular ⟨.polynomial 26,[146, 135, 16],⟨areaIndex (0,2,9),true,(153043/500000)⟩⟩,
   .regular ⟨.polynomial 27,[142, 11, 112],⟨areaIndex (0,3,5),true,(35493/125000)⟩⟩, .regular ⟨.polynomial 28,[35, 127, 6],⟨areaIndex (1,2,4),true,(340721/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[131, 128, 16],⟨areaIndex (1,3,4),true,(334277/1000000)⟩⟩, .regular ⟨.polynomial 30,[132, 127, 16],⟨areaIndex (1,3,8),true,(155143/500000)⟩⟩,
   .regular ⟨.polynomial 31,[129, 14, 13],⟨areaIndex (1,4,5),true,(421369/1000000)⟩⟩, .regular ⟨.polynomial 32,[104, 10, 122],⟨areaIndex (4,5,7),false,(80269/125000)⟩⟩,
   .regular ⟨.polynomial 33,[123, 23, 33],⟨areaIndex (2,5,9),true,(44049/125000)⟩⟩, .regular ⟨.polynomial 2,[160, 148, 158, 155, 27],⟨areaIndex (0,2,5),true,(1701/15625)⟩⟩,
   .regular ⟨.polynomial 34,[6, 128, 140, 130, 83],⟨areaIndex (1,2,3),true,(139543/1000000)⟩⟩, .regular ⟨.polynomial 35,[131, 2, 129, 128, 83],⟨areaIndex (2,4,9),true,(11717/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(11717/100000)⟩, ⟨areaIndex (1,2,3),true,(139543/1000000)⟩, ⟨areaIndex (0,2,5),true,(1701/15625)⟩,
   ⟨areaIndex (2,5,9),true,(44049/125000)⟩, ⟨areaIndex (4,5,7),false,(80269/125000)⟩, ⟨areaIndex (1,4,5),true,(421369/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(155143/500000)⟩, ⟨areaIndex (1,3,4),true,(334277/1000000)⟩, ⟨areaIndex (1,2,4),true,(340721/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(35493/125000)⟩, ⟨areaIndex (0,2,9),true,(153043/500000)⟩, ⟨areaIndex (2,3,5),true,(90517/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 52,[11, 125, 48, 127, 22],⟨areaIndex (2,3,7),true,(167617/1000000)⟩⟩, .regular ⟨.polynomial 37,[2, 123, 7, 12, 113],⟨areaIndex (2,3,8),true,(120013/500000)⟩⟩,
   .regular ⟨.polynomial 6,[13, 125, 132, 126, 84],⟨areaIndex (3,5,9),true,(49669/200000)⟩⟩, .regular ⟨.polynomial 53,[5, 125, 12, 35, 87],⟨areaIndex (0,5,8),true,(9899/100000)⟩⟩,
   .regular ⟨.polynomial 9,[33, 126, 16, 36, 88],⟨areaIndex (1,5,8),true,(114283/500000)⟩⟩, .regular ⟨.polynomial 38,[45, 141, 40, 144, 23],⟨areaIndex (0,1,7),true,(147671/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[145, 21, 142, 5, 24],⟨areaIndex (1,2,7),true,(54079/500000)⟩⟩, .regular ⟨.polynomial 40,[159, 142, 156, 13, 24],⟨areaIndex (0,1,8),true,(183117/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[160, 128, 157, 31, 25],⟨areaIndex (0,7,8),true,(98661/1000000)⟩⟩, .regular ⟨.polynomial 43,[141, 155, 132, 166, 139, 44, 94],⟨areaIndex (0,3,7),true,(37317/250000)⟩⟩,
   .regular ⟨.polynomial 44,[137, 145, 135, 15, 42, 146, 123],⟨areaIndex (5,7,8),true,(95281/1000000)⟩⟩, .regular ⟨.polynomial 45,[134, 4, 11, 150, 141, 147, 93],⟨areaIndex (1,7,9),true,(48373/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(48373/500000)⟩, ⟨areaIndex (5,7,8),true,(95281/1000000)⟩, ⟨areaIndex (0,3,7),true,(37317/250000)⟩,
   ⟨areaIndex (0,7,8),true,(98661/1000000)⟩, ⟨areaIndex (0,1,8),true,(183117/1000000)⟩, ⟨areaIndex (1,2,7),true,(54079/500000)⟩,
   ⟨areaIndex (0,1,7),true,(147671/1000000)⟩, ⟨areaIndex (1,5,8),true,(114283/500000)⟩, ⟨areaIndex (0,5,8),true,(9899/100000)⟩,
   ⟨areaIndex (3,5,9),true,(49669/200000)⟩, ⟨areaIndex (2,3,8),true,(120013/500000)⟩, ⟨areaIndex (2,3,7),true,(167617/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 13,[24, 137, 134, 5, 18, 139, 45],⟨areaIndex (2,3,7),true,(17441/100000)⟩⟩, .regular ⟨.polynomial 15,[25, 159, 22, 1, 174, 27, 100],⟨areaIndex (5,7,9),true,(143687/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[166, 10, 136],⟨areaIndex (0,3,5),true,(28499/100000)⟩⟩, .regular ⟨.polynomial 47,[164, 6, 135],⟨areaIndex (0,4,7),true,(284661/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 152, 31],⟨areaIndex (1,2,4),true,(347583/1000000)⟩⟩, .regular ⟨.polynomial 54,[10, 151, 142],⟨areaIndex (1,2,8),true,(147079/500000)⟩⟩,
   .regular ⟨.polynomial 48,[130, 24, 140],⟨areaIndex (1,5,8),false,(117377/200000)⟩⟩, .regular ⟨.polynomial 49,[146, 144, 8],⟨areaIndex (2,5,8),true,(281281/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[39, 140, 9],⟨areaIndex (4,5,7),true,(288207/1000000)⟩⟩, .regular ⟨.polynomial 21,[28],⟨areaIndex (0,1,4),false,(665723/1000000)⟩⟩,
   .support 55 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [4, 44] ⟨areaIndex (1,2,5),true,(141491/1000000)⟩, .regular ⟨.polynomial 23,[34],⟨areaIndex (3,4,5),false,(34483/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(34483/125000)⟩, ⟨areaIndex (1,2,5),true,(141491/1000000)⟩, ⟨areaIndex (0,1,4),false,(665723/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(288207/1000000)⟩, ⟨areaIndex (2,5,8),true,(281281/1000000)⟩, ⟨areaIndex (1,5,8),false,(117377/200000)⟩,
   ⟨areaIndex (1,2,8),true,(147079/500000)⟩, ⟨areaIndex (1,2,4),true,(347583/1000000)⟩, ⟨areaIndex (0,4,7),true,(284661/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(28499/100000)⟩, ⟨areaIndex (5,7,9),true,(143687/1000000)⟩, ⟨areaIndex (2,3,7),true,(17441/100000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[111, 163, 14, 18, 34, 166, 154],⟨areaIndex (2,7,9),true,(24097/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[3, 160, 174, 17, 183, 8],⟨areaIndex (2,4,8),true,(72753/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[142, 14, 172, 20, 180, 33, 149],⟨areaIndex (3,4,7),true,(149901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[143, 15, 173, 21, 179, 33, 40],⟨areaIndex (3,7,8),true,(126987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[140, 150, 23, 34, 5, 112],⟨areaIndex (2,5,8),false,(5243/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[113, 151, 9, 27, 31, 14],⟨areaIndex (0,5,8),true,(12443/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[114, 152, 10, 28, 7, 42],⟨areaIndex (1,5,8),true,(7183/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[115, 153, 11, 29, 113, 7],⟨areaIndex (3,4,8),false,(25391/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[116, 154, 12, 30, 161, 156],⟨areaIndex (4,5,8),true,(100001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[142, 12, 160, 48, 115, 9],⟨areaIndex (3,4,7),false,(134357/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 23, 159, 161, 163, 8],⟨areaIndex (2,4,7),true,(148911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 24, 160, 162, 165, 32, 48],⟨areaIndex (3,7,9),true,(125291/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(125291/1000000)⟩, ⟨areaIndex (2,4,7),true,(148911/1000000)⟩, ⟨areaIndex (3,4,7),false,(134357/500000)⟩,
   ⟨areaIndex (4,5,8),true,(100001/1000000)⟩, ⟨areaIndex (3,4,8),false,(25391/125000)⟩, ⟨areaIndex (1,5,8),true,(7183/31250)⟩,
   ⟨areaIndex (0,5,8),true,(12443/125000)⟩, ⟨areaIndex (2,5,8),false,(5243/10000)⟩, ⟨areaIndex (3,7,8),true,(126987/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(149901/1000000)⟩, ⟨areaIndex (2,4,8),true,(72753/500000)⟩, ⟨areaIndex (2,7,9),true,(24097/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[40, 25, 156, 3, 159, 33, 0],⟨areaIndex (3,8,9),true,(60263/500000)⟩⟩, .regular ⟨.polynomial 51,[171, 26],⟨areaIndex (1,3,5),true,(695131/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[163, 10],⟨areaIndex (2,3,5),true,(726837/1000000)⟩⟩, .regular ⟨.polynomial 26,[196, 185, 14],⟨areaIndex (0,2,9),true,(61297/200000)⟩⟩,
   .regular ⟨.polynomial 27,[192, 10, 162],⟨areaIndex (0,3,5),true,(35693/125000)⟩⟩, .regular ⟨.polynomial 28,[34, 177, 6],⟨areaIndex (1,2,4),true,(350069/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[181, 178, 15],⟨areaIndex (1,3,4),true,(335901/1000000)⟩⟩, .regular ⟨.polynomial 30,[182, 177, 15],⟨areaIndex (1,3,8),true,(312987/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[179, 13, 11],⟨areaIndex (1,4,5),true,(422857/1000000)⟩⟩, .regular ⟨.polynomial 32,[154, 10, 172],⟨areaIndex (4,5,7),false,(319833/500000)⟩⟩,
   .regular ⟨.polynomial 33,[173, 21, 32],⟨areaIndex (2,5,9),true,(89293/250000)⟩⟩, .regular ⟨.polynomial 2,[210, 198, 208, 205, 25],⟨areaIndex (0,2,5),true,(54971/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(54971/500000)⟩, ⟨areaIndex (2,5,9),true,(89293/250000)⟩, ⟨areaIndex (4,5,7),false,(319833/500000)⟩,
   ⟨areaIndex (1,4,5),true,(422857/1000000)⟩, ⟨areaIndex (1,3,8),true,(312987/1000000)⟩, ⟨areaIndex (1,3,4),true,(335901/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(350069/1000000)⟩, ⟨areaIndex (0,3,5),true,(35693/125000)⟩, ⟨areaIndex (0,2,9),true,(61297/200000)⟩,
   ⟨areaIndex (2,3,5),true,(726837/1000000)⟩, ⟨areaIndex (1,3,5),true,(695131/1000000)⟩, ⟨areaIndex (3,8,9),true,(60263/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 34,[6, 178, 190, 180, 133],⟨areaIndex (1,2,3),true,(8899/62500)⟩⟩, .regular ⟨.polynomial 35,[181, 2, 179, 178, 133],⟨areaIndex (2,4,9),true,(58897/500000)⟩⟩,
   .regular ⟨.polynomial 37,[1, 172, 6, 11, 162],⟨areaIndex (2,3,8),true,(121561/500000)⟩⟩, .regular ⟨.polynomial 6,[12, 174, 181, 175, 133],⟨areaIndex (3,5,9),true,(124583/500000)⟩⟩,
   .regular ⟨.polynomial 53,[4, 174, 11, 32, 136],⟨areaIndex (0,5,8),true,(49913/500000)⟩⟩, .regular ⟨.polynomial 9,[30, 175, 15, 33, 137],⟨areaIndex (1,5,8),true,(230083/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[44, 190, 38, 193, 20],⟨areaIndex (0,1,7),true,(150179/1000000)⟩⟩, .regular ⟨.polynomial 39,[194, 20, 191, 42, 21],⟨areaIndex (1,2,7),true,(111899/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[208, 191, 205, 12, 24],⟨areaIndex (0,1,8),true,(46469/250000)⟩⟩, .regular ⟨.polynomial 42,[209, 177, 206, 29, 25],⟨areaIndex (0,7,8),true,(50359/500000)⟩⟩,
   .regular ⟨.polynomial 43,[190, 204, 181, 215, 188, 42, 143],⟨areaIndex (0,3,7),true,(15077/100000)⟩⟩, .regular ⟨.polynomial 44,[186, 194, 184, 14, 39, 195, 172],⟨areaIndex (5,7,8),true,(95547/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(95547/1000000)⟩, ⟨areaIndex (0,3,7),true,(15077/100000)⟩, ⟨areaIndex (0,7,8),true,(50359/500000)⟩,
   ⟨areaIndex (0,1,8),true,(46469/250000)⟩, ⟨areaIndex (1,2,7),true,(111899/1000000)⟩, ⟨areaIndex (0,1,7),true,(150179/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(230083/1000000)⟩, ⟨areaIndex (0,5,8),true,(49913/500000)⟩, ⟨areaIndex (3,5,9),true,(124583/500000)⟩,
   ⟨areaIndex (2,3,8),true,(121561/500000)⟩, ⟨areaIndex (2,4,9),true,(58897/500000)⟩, ⟨areaIndex (1,2,3),true,(8899/62500)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 45,[183, 4, 10, 199, 190, 196, 142],⟨areaIndex (1,7,9),true,(98073/1000000)⟩⟩, .regular ⟨.polynomial 13,[23, 186, 183, 5, 17, 188, 42],⟨areaIndex (2,3,7),true,(88741/500000)⟩⟩,
   .regular ⟨.polynomial 15,[24, 208, 21, 1, 223, 26, 149],⟨areaIndex (5,7,9),true,(18083/125000)⟩⟩, .regular ⟨.polynomial 46,[215, 10, 185],⟨areaIndex (0,3,5),true,(142913/500000)⟩⟩,
   .regular ⟨.polynomial 47,[213, 6, 184],⟨areaIndex (0,4,7),true,(143359/500000)⟩⟩, .regular ⟨.polynomial 17,[9, 201, 30],⟨areaIndex (1,2,4),true,(35381/100000)⟩⟩,
   .regular ⟨.polynomial 54,[10, 200, 191],⟨areaIndex (1,2,8),true,(297899/1000000)⟩⟩, .regular ⟨.polynomial 48,[179, 23, 189],⟨areaIndex (1,5,8),false,(73023/125000)⟩⟩,
   .regular ⟨.polynomial 49,[195, 193, 8],⟨areaIndex (2,5,8),true,(281547/1000000)⟩⟩, .regular ⟨.polynomial 19,[36, 189, 9],⟨areaIndex (4,5,7),true,(72137/250000)⟩⟩,
   .regular ⟨.polynomial 21,[27],⟨areaIndex (0,1,4),false,(664099/1000000)⟩⟩, .support 55 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [4, 42] ⟨areaIndex (1,2,5),true,(72611/500000)⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(72611/500000)⟩, ⟨areaIndex (0,1,4),false,(664099/1000000)⟩, ⟨areaIndex (4,5,7),true,(72137/250000)⟩,
   ⟨areaIndex (2,5,8),true,(281547/1000000)⟩, ⟨areaIndex (1,5,8),false,(73023/125000)⟩, ⟨areaIndex (1,2,8),true,(297899/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(35381/100000)⟩, ⟨areaIndex (0,4,7),true,(143359/500000)⟩, ⟨areaIndex (0,3,5),true,(142913/500000)⟩,
   ⟨areaIndex (5,7,9),true,(18083/125000)⟩, ⟨areaIndex (2,3,7),true,(88741/500000)⟩, ⟨areaIndex (1,7,9),true,(98073/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 23,[33],⟨areaIndex (3,4,5),false,(273163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[160, 212, 14, 18, 33, 215, 203],⟨areaIndex (2,7,9),true,(15067/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[3, 209, 223, 17, 232, 8],⟨areaIndex (2,4,8),true,(73367/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[191, 14, 221, 20, 229, 32, 198],⟨areaIndex (3,4,7),true,(150461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[192, 15, 222, 21, 228, 32, 39],⟨areaIndex (3,7,8),true,(127609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[189, 199, 23, 33, 5, 161],⟨areaIndex (2,5,8),false,(20859/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[162, 200, 9, 27, 30, 14],⟨areaIndex (0,5,8),true,(99997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[163, 201, 10, 28, 7, 41],⟨areaIndex (1,5,8),true,(23067/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[164, 202, 11, 29, 162, 7],⟨areaIndex (3,4,8),false,(202211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[165, 203, 12, 30, 210, 205],⟨areaIndex (4,5,8),true,(25007/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[191, 12, 209, 47, 164, 9],⟨areaIndex (3,4,7),false,(268173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 23, 208, 210, 212, 8],⟨areaIndex (2,4,7),true,(9371/62500)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(9371/62500)⟩, ⟨areaIndex (3,4,7),false,(268173/1000000)⟩, ⟨areaIndex (4,5,8),true,(25007/250000)⟩,
   ⟨areaIndex (3,4,8),false,(202211/1000000)⟩, ⟨areaIndex (1,5,8),true,(23067/100000)⟩, ⟨areaIndex (0,5,8),true,(99997/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(20859/40000)⟩, ⟨areaIndex (3,7,8),true,(127609/1000000)⟩, ⟨areaIndex (3,4,7),true,(150461/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(73367/500000)⟩, ⟨areaIndex (2,7,9),true,(15067/125000)⟩, ⟨areaIndex (3,4,5),false,(273163/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 24, 209, 211, 214, 32, 47],⟨areaIndex (3,7,9),true,(125759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[39, 25, 205, 3, 208, 33, 0],⟨areaIndex (3,8,9),true,(120827/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[220, 26],⟨areaIndex (1,3,5),true,(695397/1000000)⟩⟩, .regular ⟨.polynomial 25,[212, 10],⟨areaIndex (2,3,5),true,(727459/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[245, 234, 14],⟨areaIndex (0,2,9),true,(38317/125000)⟩⟩, .regular ⟨.polynomial 27,[241, 10, 211],⟨areaIndex (0,3,5),true,(285997/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[34, 226, 6],⟨areaIndex (1,2,4),true,(70967/200000)⟩⟩, .regular ⟨.polynomial 29,[230, 227, 15],⟨areaIndex (1,3,4),true,(336461/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[231, 226, 15],⟨areaIndex (1,3,8),true,(313609/1000000)⟩⟩, .regular ⟨.polynomial 31,[228, 13, 11],⟨areaIndex (1,4,5),true,(211849/500000)⟩⟩,
   .regular ⟨.polynomial 32,[203, 10, 221],⟨areaIndex (4,5,7),false,(638641/1000000)⟩⟩, .regular ⟨.polynomial 33,[222, 21, 32],⟨areaIndex (2,5,9),true,(1791/5000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(1791/5000)⟩, ⟨areaIndex (4,5,7),false,(638641/1000000)⟩, ⟨areaIndex (1,4,5),true,(211849/500000)⟩,
   ⟨areaIndex (1,3,8),true,(313609/1000000)⟩, ⟨areaIndex (1,3,4),true,(336461/1000000)⟩, ⟨areaIndex (1,2,4),true,(70967/200000)⟩,
   ⟨areaIndex (0,3,5),true,(285997/1000000)⟩, ⟨areaIndex (0,2,9),true,(38317/125000)⟩, ⟨areaIndex (2,3,5),true,(727459/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(695397/1000000)⟩, ⟨areaIndex (3,8,9),true,(120827/1000000)⟩, ⟨areaIndex (3,7,9),true,(125759/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 34,[5, 226, 238, 228, 181],⟨areaIndex (1,2,3),true,(143833/1000000)⟩⟩, .regular ⟨.polynomial 35,[229, 1, 227, 226, 181],⟨areaIndex (2,4,9),true,(14741/125000)⟩⟩,
   .regular ⟨.polynomial 37,[1, 220, 5, 10, 210],⟨areaIndex (2,3,8),true,(243911/1000000)⟩⟩, .regular ⟨.polynomial 6,[11, 222, 229, 223, 181],⟨areaIndex (3,5,9),true,(49871/200000)⟩⟩,
   .regular ⟨.polynomial 8,[261, 12, 10, 28, 212],⟨areaIndex (0,2,5),true,(11027/100000)⟩⟩, .regular ⟨.polynomial 53,[0, 223, 11, 32, 185],⟨areaIndex (0,5,8),true,(25021/250000)⟩⟩,
   .regular ⟨.polynomial 9,[30, 224, 15, 33, 186],⟨areaIndex (1,5,8),true,(7211/31250)⟩⟩, .regular ⟨.polynomial 38,[44, 239, 38, 242, 20],⟨areaIndex (0,1,7),true,(37929/250000)⟩⟩,
   .regular ⟨.polynomial 39,[243, 20, 240, 42, 21],⟨areaIndex (1,2,7),true,(22709/200000)⟩⟩, .regular ⟨.polynomial 40,[257, 240, 254, 12, 24],⟨areaIndex (0,1,8),true,(37401/200000)⟩⟩,
   .regular ⟨.polynomial 42,[258, 226, 255, 29, 25],⟨areaIndex (0,7,8),true,(101461/1000000)⟩⟩, .regular ⟨.polynomial 43,[239, 253, 230, 264, 237, 42, 192],⟨areaIndex (0,3,7),true,(30279/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(30279/200000)⟩, ⟨areaIndex (0,7,8),true,(101461/1000000)⟩, ⟨areaIndex (0,1,8),true,(37401/200000)⟩,
   ⟨areaIndex (1,2,7),true,(22709/200000)⟩, ⟨areaIndex (0,1,7),true,(37929/250000)⟩, ⟨areaIndex (1,5,8),true,(7211/31250)⟩,
   ⟨areaIndex (0,5,8),true,(25021/250000)⟩, ⟨areaIndex (0,2,5),true,(11027/100000)⟩, ⟨areaIndex (3,5,9),true,(49871/200000)⟩,
   ⟨areaIndex (2,3,8),true,(243911/1000000)⟩, ⟨areaIndex (2,4,9),true,(14741/125000)⟩, ⟨areaIndex (1,2,3),true,(143833/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 44,[235, 243, 233, 14, 39, 244, 221],⟨areaIndex (5,7,8),true,(299/3125)⟩⟩, .regular ⟨.polynomial 45,[232, 4, 11, 248, 239, 245, 191],⟨areaIndex (1,7,9),true,(49307/500000)⟩⟩,
   .regular ⟨.polynomial 13,[23, 235, 232, 5, 17, 237, 42],⟨areaIndex (2,3,7),true,(89353/500000)⟩⟩, .regular ⟨.polynomial 15,[24, 257, 21, 1, 272, 26, 198],⟨areaIndex (5,7,9),true,(29007/200000)⟩⟩,
   .regular ⟨.polynomial 46,[264, 10, 234],⟨areaIndex (0,3,5),true,(71521/250000)⟩⟩, .regular ⟨.polynomial 47,[262, 6, 233],⟨areaIndex (0,4,7),true,(287461/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 250, 30],⟨areaIndex (1,2,4),true,(356481/1000000)⟩⟩, .regular ⟨.polynomial 54,[10, 249, 240],⟨areaIndex (1,2,8),true,(59909/200000)⟩⟩,
   .regular ⟨.polynomial 48,[228, 23, 238],⟨areaIndex (1,5,8),false,(291781/500000)⟩⟩, .regular ⟨.polynomial 49,[244, 242, 8],⟨areaIndex (2,5,8),true,(3521/12500)⟩⟩,
   .regular ⟨.polynomial 19,[36, 238, 9],⟨areaIndex (4,5,7),true,(72177/250000)⟩⟩, .regular ⟨.polynomial 21,[27],⟨areaIndex (0,1,4),false,(663539/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(663539/1000000)⟩, ⟨areaIndex (4,5,7),true,(72177/250000)⟩, ⟨areaIndex (2,5,8),true,(3521/12500)⟩,
   ⟨areaIndex (1,5,8),false,(291781/500000)⟩, ⟨areaIndex (1,2,8),true,(59909/200000)⟩, ⟨areaIndex (1,2,4),true,(356481/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(287461/1000000)⟩, ⟨areaIndex (0,3,5),true,(71521/250000)⟩, ⟨areaIndex (5,7,9),true,(29007/200000)⟩,
   ⟨areaIndex (2,3,7),true,(89353/500000)⟩, ⟨areaIndex (1,7,9),true,(49307/500000)⟩, ⟨areaIndex (5,7,8),true,(299/3125)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.support 55 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [4, 42] ⟨areaIndex (1,2,5),true,(146851/1000000)⟩, .regular ⟨.polynomial 23,[33],⟨areaIndex (3,4,5),false,(272541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[209, 261, 14, 18, 33, 264, 252],⟨areaIndex (2,7,9),true,(120543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[3, 258, 272, 17, 281, 8],⟨areaIndex (2,4,8),true,(4601/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[240, 14, 270, 20, 278, 32, 247],⟨areaIndex (3,4,7),true,(37669/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[241, 15, 271, 21, 277, 32, 39],⟨areaIndex (3,7,8),true,(63907/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[238, 248, 23, 33, 5, 210],⟨areaIndex (2,5,8),false,(32547/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[211, 249, 9, 28, 26, 14],⟨areaIndex (0,5,8),true,(100153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[212, 250, 10, 29, 7, 41],⟨areaIndex (1,5,8),true,(231021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[213, 251, 11, 30, 211, 7],⟨areaIndex (3,4,8),false,(201971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[214, 252, 12, 31, 259, 254],⟨areaIndex (4,5,8),true,(50021/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[240, 12, 258, 47, 213, 9],⟨areaIndex (3,4,7),false,(268029/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(268029/1000000)⟩, ⟨areaIndex (4,5,8),true,(50021/500000)⟩, ⟨areaIndex (3,4,8),false,(201971/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(231021/1000000)⟩, ⟨areaIndex (0,5,8),true,(100153/1000000)⟩, ⟨areaIndex (2,5,8),false,(32547/62500)⟩,
   ⟨areaIndex (3,7,8),true,(63907/500000)⟩, ⟨areaIndex (3,4,7),true,(37669/250000)⟩, ⟨areaIndex (2,4,8),true,(4601/31250)⟩,
   ⟨areaIndex (2,7,9),true,(120543/1000000)⟩, ⟨areaIndex (3,4,5),false,(272541/1000000)⟩, ⟨areaIndex (1,2,5),true,(146851/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 23, 257, 259, 261, 8],⟨areaIndex (2,4,7),true,(150233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 24, 258, 260, 263, 33, 47],⟨areaIndex (3,7,9),true,(31473/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[39, 25, 254, 3, 257, 34, 0],⟨areaIndex (3,8,9),true,(120921/1000000)⟩⟩, .regular ⟨.polynomial 51,[269, 26],⟨areaIndex (1,3,5),true,(69553/100000)⟩⟩,
   .regular ⟨.polynomial 25,[261, 10],⟨areaIndex (2,3,5),true,(45479/62500)⟩⟩, .regular ⟨.polynomial 26,[294, 283, 14],⟨areaIndex (0,2,9),true,(306543/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[290, 10, 260],⟨areaIndex (0,3,5),true,(286153/1000000)⟩⟩, .regular ⟨.polynomial 28,[34, 275, 6],⟨areaIndex (1,2,4),true,(178389/500000)⟩⟩,
   .regular ⟨.polynomial 29,[279, 276, 15],⟨areaIndex (1,3,4),true,(84169/250000)⟩⟩, .regular ⟨.polynomial 30,[280, 275, 15],⟨areaIndex (1,3,8),true,(156907/500000)⟩⟩,
   .regular ⟨.polynomial 31,[277, 13, 11],⟨areaIndex (1,4,5),true,(424063/1000000)⟩⟩, .regular ⟨.polynomial 32,[252, 10, 270],⟨areaIndex (4,5,7),false,(79793/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(79793/125000)⟩, ⟨areaIndex (1,4,5),true,(424063/1000000)⟩, ⟨areaIndex (1,3,8),true,(156907/500000)⟩,
   ⟨areaIndex (1,3,4),true,(84169/250000)⟩, ⟨areaIndex (1,2,4),true,(178389/500000)⟩, ⟨areaIndex (0,3,5),true,(286153/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(306543/1000000)⟩, ⟨areaIndex (2,3,5),true,(45479/62500)⟩, ⟨areaIndex (1,3,5),true,(69553/100000)⟩,
   ⟨areaIndex (3,8,9),true,(120921/1000000)⟩, ⟨areaIndex (3,7,9),true,(31473/250000)⟩, ⟨areaIndex (2,4,7),true,(150233/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 33,[271, 21, 32],⟨areaIndex (2,5,9),true,(179289/500000)⟩⟩, .regular ⟨.polynomial 34,[5, 275, 287, 277, 230],⟨areaIndex (1,2,3),true,(144423/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[278, 1, 276, 275, 230],⟨areaIndex (2,4,9),true,(117977/1000000)⟩⟩, .regular ⟨.polynomial 37,[1, 269, 5, 10, 259],⟨areaIndex (2,3,8),true,(122091/500000)⟩⟩,
   .regular ⟨.polynomial 6,[11, 271, 278, 272, 230],⟨areaIndex (3,5,9),true,(249417/1000000)⟩⟩, .regular ⟨.polynomial 8,[310, 12, 10, 28, 261],⟨areaIndex (0,2,5),true,(110783/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[0, 272, 11, 32, 234],⟨areaIndex (0,5,8),true,(100227/1000000)⟩⟩, .regular ⟨.polynomial 9,[30, 273, 15, 33, 235],⟨areaIndex (1,5,8),true,(115531/500000)⟩⟩,
   .regular ⟨.polynomial 38,[44, 288, 38, 291, 20],⟨areaIndex (0,1,7),true,(152273/1000000)⟩⟩, .regular ⟨.polynomial 39,[292, 20, 289, 42, 21],⟨areaIndex (1,2,7),true,(57067/500000)⟩⟩,
   .regular ⟨.polynomial 40,[306, 289, 303, 12, 24],⟨areaIndex (0,1,8),true,(93661/500000)⟩⟩, .regular ⟨.polynomial 42,[307, 275, 304, 29, 25],⟨areaIndex (0,7,8),true,(25419/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(25419/250000)⟩, ⟨areaIndex (0,1,8),true,(93661/500000)⟩, ⟨areaIndex (1,2,7),true,(57067/500000)⟩,
   ⟨areaIndex (0,1,7),true,(152273/1000000)⟩, ⟨areaIndex (1,5,8),true,(115531/500000)⟩, ⟨areaIndex (0,5,8),true,(100227/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(110783/1000000)⟩, ⟨areaIndex (3,5,9),true,(249417/1000000)⟩, ⟨areaIndex (2,3,8),true,(122091/500000)⟩,
   ⟨areaIndex (2,4,9),true,(117977/1000000)⟩, ⟨areaIndex (1,2,3),true,(144423/1000000)⟩, ⟨areaIndex (2,5,9),true,(179289/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 43,[288, 302, 279, 313, 286, 42, 241],⟨areaIndex (0,3,7),true,(151621/1000000)⟩⟩, .regular ⟨.polynomial 44,[284, 292, 282, 14, 39, 293, 270],⟨areaIndex (5,7,8),true,(4787/50000)⟩⟩,
   .regular ⟨.polynomial 45,[281, 4, 11, 297, 288, 294, 240],⟨areaIndex (1,7,9),true,(12351/125000)⟩⟩, .regular ⟨.polynomial 13,[23, 284, 281, 5, 17, 286, 42],⟨areaIndex (2,3,7),true,(44761/250000)⟩⟩,
   .regular ⟨.polynomial 15,[24, 306, 21, 1, 321, 26, 247],⟨areaIndex (5,7,9),true,(9073/62500)⟩⟩, .regular ⟨.polynomial 46,[313, 10, 283],⟨areaIndex (0,3,5),true,(286227/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[311, 6, 282],⟨areaIndex (0,4,7),true,(71919/250000)⟩⟩, .regular ⟨.polynomial 17,[9, 299, 30],⟨areaIndex (1,2,4),true,(357367/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[10, 298, 289],⟨areaIndex (1,2,8),true,(150067/500000)⟩⟩, .regular ⟨.polynomial 48,[277, 23, 287],⟨areaIndex (1,5,8),false,(583357/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[293, 291, 8],⟨areaIndex (2,5,8),true,(14087/50000)⟩⟩, .regular ⟨.polynomial 21,[26],⟨areaIndex (0,1,4),false,(165831/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(165831/250000)⟩, ⟨areaIndex (2,5,8),true,(14087/50000)⟩, ⟨areaIndex (1,5,8),false,(583357/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(150067/500000)⟩, ⟨areaIndex (1,2,4),true,(357367/1000000)⟩, ⟨areaIndex (0,4,7),true,(71919/250000)⟩,
   ⟨areaIndex (0,3,5),true,(286227/1000000)⟩, ⟨areaIndex (5,7,9),true,(9073/62500)⟩, ⟨areaIndex (2,3,7),true,(44761/250000)⟩,
   ⟨areaIndex (1,7,9),true,(12351/125000)⟩, ⟨areaIndex (5,7,8),true,(4787/50000)⟩, ⟨areaIndex (0,3,7),true,(151621/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.support 55 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [3, 41] ⟨areaIndex (1,2,5),true,(18419/125000)⟩, .regular ⟨.polynomial 23,[32],⟨areaIndex (3,4,5),false,(17021/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[257, 309, 13, 17, 32, 312, 300],⟨areaIndex (2,7,9),true,(3767/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[3, 306, 320, 16, 329, 7],⟨areaIndex (2,4,8),true,(36851/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[288, 13, 318, 19, 326, 31, 295],⟨areaIndex (3,4,7),true,(30151/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[289, 14, 319, 20, 325, 31, 38],⟨areaIndex (3,7,8),true,(127883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[288, 3, 320, 331, 12, 37, 25],⟨areaIndex (3,5,7),true,(159949/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[287, 297, 23, 33, 6, 259],⟨areaIndex (2,5,8),false,(520517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[260, 1, 303, 16, 258, 6],⟨areaIndex (3,4,7),false,(267979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[261, 299, 10, 29, 27, 15],⟨areaIndex (0,5,8),true,(100269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[262, 300, 11, 30, 9, 42],⟨areaIndex (1,5,8),true,(5779/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[263, 301, 12, 31, 261, 9],⟨areaIndex (3,4,8),false,(40377/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(40377/200000)⟩, ⟨areaIndex (1,5,8),true,(5779/25000)⟩, ⟨areaIndex (0,5,8),true,(100269/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(267979/1000000)⟩, ⟨areaIndex (2,5,8),false,(520517/1000000)⟩, ⟨areaIndex (3,5,7),true,(159949/500000)⟩,
   ⟨areaIndex (3,7,8),true,(127883/1000000)⟩, ⟨areaIndex (3,4,7),true,(30151/200000)⟩, ⟨areaIndex (2,4,8),true,(36851/250000)⟩,
   ⟨areaIndex (2,7,9),true,(3767/31250)⟩, ⟨areaIndex (3,4,5),false,(17021/62500)⟩, ⟨areaIndex (1,2,5),true,(18419/125000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[264, 302, 13, 32, 309, 304],⟨areaIndex (4,5,8),true,(6253/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 23, 306, 308, 310, 9],⟨areaIndex (2,4,7),true,(37583/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 24, 307, 309, 312, 33, 47],⟨areaIndex (3,7,9),true,(25187/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[39, 25, 303, 2, 306, 34, 0],⟨areaIndex (3,8,9),true,(2419/20000)⟩⟩,
   .regular ⟨.polynomial 51,[318, 26],⟨areaIndex (1,3,5),true,(69559/100000)⟩⟩, .regular ⟨.polynomial 25,[310, 11],⟨areaIndex (2,3,5),true,(727733/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[338, 8, 308],⟨areaIndex (0,3,5),true,(286269/1000000)⟩⟩, .regular ⟨.polynomial 28,[33, 323, 5],⟨areaIndex (1,2,4),true,(178733/500000)⟩⟩,
   .regular ⟨.polynomial 29,[327, 324, 15],⟨areaIndex (1,3,4),true,(67351/200000)⟩⟩, .regular ⟨.polynomial 30,[328, 323, 15],⟨areaIndex (1,3,8),true,(313883/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[325, 11, 9],⟨areaIndex (1,4,5),true,(26513/62500)⟩⟩, .regular ⟨.polynomial 32,[300, 9, 318],⟨areaIndex (4,5,7),false,(127649/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(127649/200000)⟩, ⟨areaIndex (1,4,5),true,(26513/62500)⟩, ⟨areaIndex (1,3,8),true,(313883/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(67351/200000)⟩, ⟨areaIndex (1,2,4),true,(178733/500000)⟩, ⟨areaIndex (0,3,5),true,(286269/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(727733/1000000)⟩, ⟨areaIndex (1,3,5),true,(69559/100000)⟩, ⟨areaIndex (3,8,9),true,(2419/20000)⟩,
   ⟨areaIndex (3,7,9),true,(25187/200000)⟩, ⟨areaIndex (2,4,7),true,(37583/250000)⟩, ⟨areaIndex (4,5,8),true,(6253/62500)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 33,[319, 21, 31],⟨areaIndex (2,5,9),true,(44839/125000)⟩⟩, .regular ⟨.polynomial 34,[5, 323, 335, 325, 278],⟨areaIndex (1,2,3),true,(18079/125000)⟩⟩,
   .regular ⟨.polynomial 35,[326, 1, 324, 323, 278],⟨areaIndex (2,4,9),true,(23599/200000)⟩⟩, .regular ⟨.polynomial 37,[1, 317, 5, 9, 307],⟨areaIndex (2,3,8),true,(122137/500000)⟩⟩,
   .regular ⟨.polynomial 6,[10, 319, 326, 320, 278],⟨areaIndex (3,5,9),true,(124719/500000)⟩⟩, .regular ⟨.polynomial 8,[358, 11, 10, 28, 309],⟨areaIndex (0,2,5),true,(13869/125000)⟩⟩,
   .regular ⟨.polynomial 53,[0, 320, 11, 31, 282],⟨areaIndex (0,5,8),true,(100299/1000000)⟩⟩, .regular ⟨.polynomial 9,[30, 321, 14, 32, 283],⟨areaIndex (1,5,8),true,(115589/500000)⟩⟩,
   .regular ⟨.polynomial 38,[43, 336, 37, 339, 23],⟨areaIndex (0,1,7),true,(76227/500000)⟩⟩, .regular ⟨.polynomial 39,[340, 19, 337, 41, 24],⟨areaIndex (1,2,7),true,(114307/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[354, 337, 351, 12, 22],⟨areaIndex (0,1,8),true,(93717/500000)⟩⟩, .regular ⟨.polynomial 42,[355, 323, 352, 29, 23],⟨areaIndex (0,7,8),true,(101751/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(101751/1000000)⟩, ⟨areaIndex (0,1,8),true,(93717/500000)⟩, ⟨areaIndex (1,2,7),true,(114307/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(76227/500000)⟩, ⟨areaIndex (1,5,8),true,(115589/500000)⟩, ⟨areaIndex (0,5,8),true,(100299/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(13869/125000)⟩, ⟨areaIndex (3,5,9),true,(124719/500000)⟩, ⟨areaIndex (2,3,8),true,(122137/500000)⟩,
   ⟨areaIndex (2,4,9),true,(23599/200000)⟩, ⟨areaIndex (1,2,3),true,(18079/125000)⟩, ⟨areaIndex (2,5,9),true,(44839/125000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 43,[336, 350, 327, 361, 334, 41, 289],⟨areaIndex (0,3,7),true,(75843/500000)⟩⟩, .regular ⟨.polynomial 44,[332, 340, 330, 14, 38, 341, 318],⟨areaIndex (5,7,8),true,(23941/250000)⟩⟩,
   .regular ⟨.polynomial 45,[329, 4, 11, 345, 336, 342, 288],⟨areaIndex (1,7,9),true,(49433/500000)⟩⟩, .regular ⟨.polynomial 13,[22, 332, 329, 5, 17, 334, 41],⟨areaIndex (2,3,7),true,(35831/200000)⟩⟩,
   .regular ⟨.polynomial 15,[23, 354, 21, 1, 369, 25, 295],⟨areaIndex (5,7,9),true,(7261/50000)⟩⟩, .regular ⟨.polynomial 56,[8, 4, 348],⟨areaIndex (0,1,3),true,(19857/50000)⟩⟩,
   .regular ⟨.polynomial 46,[362, 11, 332],⟨areaIndex (0,3,5),true,(286299/1000000)⟩⟩, .regular ⟨.polynomial 47,[360, 7, 331],⟨areaIndex (0,4,7),true,(287751/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[10, 348, 30],⟨areaIndex (1,2,4),true,(357639/1000000)⟩⟩, .regular ⟨.polynomial 54,[11, 347, 338],⟨areaIndex (1,2,8),true,(300307/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[326, 24, 336],⟨areaIndex (1,5,8),false,(72911/125000)⟩⟩, .regular ⟨.polynomial 49,[342, 340, 9],⟨areaIndex (2,5,8),true,(70441/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(70441/250000)⟩, ⟨areaIndex (1,5,8),false,(72911/125000)⟩, ⟨areaIndex (1,2,8),true,(300307/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(357639/1000000)⟩, ⟨areaIndex (0,4,7),true,(287751/1000000)⟩, ⟨areaIndex (0,3,5),true,(286299/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(19857/50000)⟩, ⟨areaIndex (5,7,9),true,(7261/50000)⟩, ⟨areaIndex (2,3,7),true,(35831/200000)⟩,
   ⟨areaIndex (1,7,9),true,(49433/500000)⟩, ⟨areaIndex (5,7,8),true,(23941/250000)⟩, ⟨areaIndex (0,3,7),true,(75843/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 57,[343, 45, 7],⟨areaIndex (2,5,9),true,(89691/250000)⟩⟩, .regular ⟨.polynomial 21,[28],⟨areaIndex (0,1,4),false,(132649/200000)⟩⟩,
   .support 55 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [4, 42] ⟨areaIndex (1,2,5),true,(73753/500000)⟩, .regular ⟨.polynomial 23,[33],⟨areaIndex (3,4,5),false,(272267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[2, 355, 369, 17, 378, 7],⟨areaIndex (2,4,8),true,(7373/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[337, 14, 367, 20, 375, 32, 344],⟨areaIndex (3,4,7),true,(150781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[338, 15, 368, 21, 374, 32, 38],⟨areaIndex (3,7,8),true,(25581/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[337, 52, 369, 380, 12, 37, 26],⟨areaIndex (3,5,7),true,(159967/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[336, 346, 24, 34, 5, 308],⟨areaIndex (2,5,8),false,(13011/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[309, 1, 352, 17, 307, 5],⟨areaIndex (3,4,7),false,(267961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[310, 348, 10, 30, 389, 16, 387],⟨areaIndex (0,1,8),true,(93741/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[311, 349, 11, 31, 29, 16],⟨areaIndex (0,5,8),true,(25079/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(25079/250000)⟩, ⟨areaIndex (0,1,8),true,(93741/500000)⟩, ⟨areaIndex (3,4,7),false,(267961/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(13011/25000)⟩, ⟨areaIndex (3,5,7),true,(159967/500000)⟩, ⟨areaIndex (3,7,8),true,(25581/200000)⟩,
   ⟨areaIndex (3,4,7),true,(150781/1000000)⟩, ⟨areaIndex (2,4,8),true,(7373/50000)⟩, ⟨areaIndex (3,4,5),false,(272267/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(73753/500000)⟩, ⟨areaIndex (0,1,4),false,(132649/200000)⟩, ⟨areaIndex (2,5,9),true,(89691/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[312, 350, 12, 32, 9, 43],⟨areaIndex (1,5,8),true,(231213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[313, 351, 13, 33, 311, 9],⟨areaIndex (3,4,8),false,(40371/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[314, 352, 14, 34, 359, 354],⟨areaIndex (4,5,8),true,(2001/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 25, 356, 358, 360, 10],⟨areaIndex (2,4,7),true,(37591/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[7, 26, 357, 359, 362, 35, 48],⟨areaIndex (3,7,9),true,(125949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[41, 27, 353, 2, 356, 36, 0],⟨areaIndex (3,8,9),true,(120959/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[368, 28],⟨areaIndex (1,3,5),true,(347807/500000)⟩⟩, .regular ⟨.polynomial 25,[360, 12],⟨areaIndex (2,3,5),true,(145551/200000)⟩⟩,
   .regular ⟨.polynomial 27,[388, 8, 358],⟨areaIndex (0,3,5),true,(71579/250000)⟩⟩, .regular ⟨.polynomial 28,[35, 373, 5],⟨areaIndex (1,2,4),true,(357671/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[377, 374, 16],⟨areaIndex (1,3,4),true,(336781/1000000)⟩⟩, .regular ⟨.polynomial 30,[378, 373, 16],⟨areaIndex (1,3,8),true,(62781/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(62781/200000)⟩, ⟨areaIndex (1,3,4),true,(336781/1000000)⟩, ⟨areaIndex (1,2,4),true,(357671/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(71579/250000)⟩, ⟨areaIndex (2,3,5),true,(145551/200000)⟩, ⟨areaIndex (1,3,5),true,(347807/500000)⟩,
   ⟨areaIndex (3,8,9),true,(120959/1000000)⟩, ⟨areaIndex (3,7,9),true,(125949/1000000)⟩, ⟨areaIndex (2,4,7),true,(37591/250000)⟩,
   ⟨areaIndex (4,5,8),true,(2001/20000)⟩, ⟨areaIndex (3,4,8),false,(40371/200000)⟩, ⟨areaIndex (1,5,8),true,(231213/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 31,[375, 11, 9],⟨areaIndex (1,4,5),true,(424263/1000000)⟩⟩, .regular ⟨.polynomial 32,[350, 9, 368],⟨areaIndex (4,5,7),false,(638213/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 372, 384, 374, 327],⟨areaIndex (1,2,3),true,(28939/200000)⟩⟩, .regular ⟨.polynomial 35,[375, 26, 373, 372, 327],⟨areaIndex (2,4,9),true,(59001/500000)⟩⟩,
   .regular ⟨.polynomial 37,[1, 366, 4, 8, 356],⟨areaIndex (2,3,8),true,(244303/1000000)⟩⟩, .regular ⟨.polynomial 6,[9, 368, 375, 369, 327],⟨areaIndex (3,5,9),true,(49889/200000)⟩⟩,
   .regular ⟨.polynomial 8,[407, 10, 9, 27, 358],⟨areaIndex (0,2,5),true,(22201/200000)⟩⟩, .regular ⟨.polynomial 53,[0, 369, 10, 31, 331],⟨areaIndex (0,5,8),true,(100327/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[29, 370, 13, 32, 332],⟨areaIndex (1,5,8),true,(11561/50000)⟩⟩, .regular ⟨.polynomial 38,[44, 385, 37, 388, 23],⟨areaIndex (0,1,7),true,(152513/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[389, 18, 386, 42, 24],⟨areaIndex (1,2,7),true,(28591/250000)⟩⟩, .regular ⟨.polynomial 42,[403, 371, 400, 28, 21],⟨areaIndex (0,7,8),true,(6361/62500)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(6361/62500)⟩, ⟨areaIndex (1,2,7),true,(28591/250000)⟩, ⟨areaIndex (0,1,7),true,(152513/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(11561/50000)⟩, ⟨areaIndex (0,5,8),true,(100327/1000000)⟩, ⟨areaIndex (0,2,5),true,(22201/200000)⟩,
   ⟨areaIndex (3,5,9),true,(49889/200000)⟩, ⟨areaIndex (2,3,8),true,(244303/1000000)⟩, ⟨areaIndex (2,4,9),true,(59001/500000)⟩,
   ⟨areaIndex (1,2,3),true,(28939/200000)⟩, ⟨areaIndex (4,5,7),false,(638213/1000000)⟩, ⟨areaIndex (1,4,5),true,(424263/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 43,[384, 398, 375, 409, 382, 40, 337],⟨areaIndex (0,3,7),true,(151709/1000000)⟩⟩, .regular ⟨.polynomial 44,[380, 388, 378, 12, 37, 389, 366],⟨areaIndex (5,7,8),true,(47887/500000)⟩⟩,
   .regular ⟨.polynomial 45,[377, 3, 10, 393, 384, 390, 336],⟨areaIndex (1,7,9),true,(19777/200000)⟩⟩, .regular ⟨.polynomial 13,[20, 380, 377, 4, 15, 382, 40],⟨areaIndex (2,3,7),true,(22399/125000)⟩⟩,
   .regular ⟨.polynomial 15,[21, 402, 19, 1, 417, 23, 343],⟨areaIndex (5,7,9),true,(145239/1000000)⟩⟩, .regular ⟨.polynomial 56,[7, 4, 396],⟨areaIndex (0,1,3),true,(198611/500000)⟩⟩,
   .regular ⟨.polynomial 46,[410, 10, 380],⟨areaIndex (0,3,5),true,(286327/1000000)⟩⟩, .regular ⟨.polynomial 47,[408, 7, 379],⟨areaIndex (0,4,7),true,(8993/31250)⟩⟩,
   .regular ⟨.polynomial 17,[9, 396, 28],⟨areaIndex (1,2,4),true,(11179/31250)⟩⟩, .regular ⟨.polynomial 54,[10, 395, 386],⟨areaIndex (1,2,8),true,(75091/250000)⟩⟩,
   .regular ⟨.polynomial 48,[374, 22, 384],⟨areaIndex (1,5,8),false,(291633/500000)⟩⟩, .regular ⟨.polynomial 49,[390, 388, 9],⟨areaIndex (2,5,8),true,(140887/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(140887/500000)⟩, ⟨areaIndex (1,5,8),false,(291633/500000)⟩, ⟨areaIndex (1,2,8),true,(75091/250000)⟩,
   ⟨areaIndex (1,2,4),true,(11179/31250)⟩, ⟨areaIndex (0,4,7),true,(8993/31250)⟩, ⟨areaIndex (0,3,5),true,(286327/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(198611/500000)⟩, ⟨areaIndex (5,7,9),true,(145239/1000000)⟩, ⟨areaIndex (2,3,7),true,(22399/125000)⟩,
   ⟨areaIndex (1,7,9),true,(19777/200000)⟩, ⟨areaIndex (5,7,8),true,(47887/500000)⟩, ⟨areaIndex (0,3,7),true,(151709/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 57,[391, 93, 7],⟨areaIndex (2,5,9),true,(358783/1000000)⟩⟩, .regular ⟨.polynomial 21,[26],⟨areaIndex (0,1,4),false,(663219/1000000)⟩⟩,
   .support 55 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [4, 41] ⟨areaIndex (1,2,5),true,(147557/1000000)⟩, .regular ⟨.polynomial 23,[31],⟨areaIndex (3,4,5),false,(54449/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[2, 403, 417, 41, 426, 7],⟨areaIndex (2,4,8),true,(73739/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[385, 14, 415, 19, 423, 30, 392],⟨areaIndex (3,4,7),true,(150789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[386, 15, 416, 20, 422, 30, 36],⟨areaIndex (3,7,8),true,(15989/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[385, 100, 417, 428, 12, 35, 25],⟨areaIndex (3,5,7),true,(319947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[384, 394, 23, 32, 5, 356],⟨areaIndex (2,5,8),false,(104083/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[357, 1, 400, 17, 355, 5],⟨areaIndex (3,4,7),false,(66989/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[358, 396, 10, 29, 437, 16, 435],⟨areaIndex (0,1,8),true,(187511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[359, 397, 11, 30, 28, 16],⟨areaIndex (0,5,8),true,(50167/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(50167/500000)⟩, ⟨areaIndex (0,1,8),true,(187511/1000000)⟩, ⟨areaIndex (3,4,7),false,(66989/250000)⟩,
   ⟨areaIndex (2,5,8),false,(104083/200000)⟩, ⟨areaIndex (3,5,7),true,(319947/1000000)⟩, ⟨areaIndex (3,7,8),true,(15989/125000)⟩,
   ⟨areaIndex (3,4,7),true,(150789/1000000)⟩, ⟨areaIndex (2,4,8),true,(73739/500000)⟩, ⟨areaIndex (3,4,5),false,(54449/200000)⟩,
   ⟨areaIndex (1,2,5),true,(147557/1000000)⟩, ⟨areaIndex (0,1,4),false,(663219/1000000)⟩, ⟨areaIndex (2,5,9),true,(358783/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[360, 398, 12, 31, 9, 41],⟨areaIndex (1,5,8),true,(231233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[361, 399, 13, 32, 406, 401],⟨areaIndex (4,5,8),true,(100051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 24, 403, 405, 407, 9],⟨areaIndex (2,4,7),true,(1203/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 25, 404, 406, 409, 33, 45],⟨areaIndex (3,7,9),true,(125953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[38, 26, 400, 2, 403, 34, 0],⟨areaIndex (3,8,9),true,(120963/1000000)⟩⟩, .regular ⟨.polynomial 51,[415, 27],⟨areaIndex (1,3,5),true,(86953/125000)⟩⟩,
   .regular ⟨.polynomial 25,[407, 11],⟨areaIndex (2,3,5),true,(363881/500000)⟩⟩, .regular ⟨.polynomial 27,[435, 7, 405],⟨areaIndex (0,3,5),true,(143167/500000)⟩⟩,
   .regular ⟨.polynomial 28,[33, 420, 5],⟨areaIndex (1,2,4),true,(357739/1000000)⟩⟩, .regular ⟨.polynomial 29,[424, 421, 15],⟨areaIndex (1,3,4),true,(336789/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[425, 420, 15],⟨areaIndex (1,3,8),true,(39239/125000)⟩⟩, .regular ⟨.polynomial 31,[422, 10, 9],⟨areaIndex (1,4,5),true,(106071/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(106071/250000)⟩, ⟨areaIndex (1,3,8),true,(39239/125000)⟩, ⟨areaIndex (1,3,4),true,(336789/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(357739/1000000)⟩, ⟨areaIndex (0,3,5),true,(143167/500000)⟩, ⟨areaIndex (2,3,5),true,(363881/500000)⟩,
   ⟨areaIndex (1,3,5),true,(86953/125000)⟩, ⟨areaIndex (3,8,9),true,(120963/1000000)⟩, ⟨areaIndex (3,7,9),true,(125953/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(1203/8000)⟩, ⟨areaIndex (4,5,8),true,(100051/1000000)⟩, ⟨areaIndex (1,5,8),true,(231233/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 34,[3, 418, 430, 420, 373],⟨areaIndex (1,2,3),true,(28943/200000)⟩⟩, .regular ⟨.polynomial 35,[421, 24, 419, 418, 373],⟨areaIndex (2,4,9),true,(29501/250000)⟩⟩,
   .regular ⟨.polynomial 37,[1, 412, 3, 7, 402],⟨areaIndex (2,3,8),true,(244313/1000000)⟩⟩, .regular ⟨.polynomial 6,[8, 414, 421, 415, 373],⟨areaIndex (3,5,9),true,(249447/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[453, 9, 8, 25, 404],⟨areaIndex (0,2,5),true,(111023/1000000)⟩⟩, .regular ⟨.polynomial 53,[0, 415, 9, 29, 377],⟨areaIndex (0,5,8),true,(50169/500000)⟩⟩,
   .regular ⟨.polynomial 9,[27, 416, 12, 30, 378],⟨areaIndex (1,5,8),true,(57809/250000)⟩⟩, .regular ⟨.polynomial 38,[42, 431, 35, 434, 21],⟨areaIndex (0,1,7),true,(38133/250000)⟩⟩,
   .regular ⟨.polynomial 39,[435, 17, 432, 40, 22],⟨areaIndex (1,2,7),true,(114383/1000000)⟩⟩, .regular ⟨.polynomial 43,[429, 443, 420, 454, 427, 37, 382],⟨areaIndex (0,3,7),true,(151717/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[425, 433, 423, 10, 34, 434, 411],⟨areaIndex (5,7,8),true,(95777/1000000)⟩⟩, .regular ⟨.polynomial 45,[422, 2, 9, 438, 429, 435, 381],⟨areaIndex (1,7,9),true,(24723/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(24723/250000)⟩, ⟨areaIndex (5,7,8),true,(95777/1000000)⟩, ⟨areaIndex (0,3,7),true,(151717/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(114383/1000000)⟩, ⟨areaIndex (0,1,7),true,(38133/250000)⟩, ⟨areaIndex (1,5,8),true,(57809/250000)⟩,
   ⟨areaIndex (0,5,8),true,(50169/500000)⟩, ⟨areaIndex (0,2,5),true,(111023/1000000)⟩, ⟨areaIndex (3,5,9),true,(249447/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(244313/1000000)⟩, ⟨areaIndex (2,4,9),true,(29501/250000)⟩, ⟨areaIndex (1,2,3),true,(28943/200000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 13,[18, 425, 422, 3, 13, 427, 37],⟨areaIndex (2,3,7),true,(35841/200000)⟩⟩, .regular ⟨.polynomial 56,[5, 3, 440],⟨areaIndex (0,1,3),true,(397249/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[454, 8, 424],⟨areaIndex (0,3,5),true,(143169/500000)⟩⟩, .regular ⟨.polynomial 17,[6, 439, 24],⟨areaIndex (1,2,4),true,(178879/500000)⟩⟩,
   .regular ⟨.polynomial 54,[7, 438, 429],⟨areaIndex (1,2,8),true,(300383/1000000)⟩⟩, .regular ⟨.polynomial 49,[432, 430, 6],⟨areaIndex (2,5,8),true,(281777/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[20],⟨areaIndex (0,1,4),false,(663211/1000000)⟩⟩, .support 55 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [2, 34] ⟨areaIndex (1,2,5),true,(147573/1000000)⟩,
   .regular ⟨.polynomial 23,[25],⟨areaIndex (3,4,5),false,(136119/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[2, 444, 458, 34, 467, 5],⟨areaIndex (2,4,8),true,(36871/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[426, 10, 456, 14, 464, 24, 433],⟨areaIndex (3,4,7),true,(18849/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[427, 11, 457, 15, 463, 24, 30],⟨areaIndex (3,7,8),true,(25583/200000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(25583/200000)⟩, ⟨areaIndex (3,4,7),true,(18849/125000)⟩, ⟨areaIndex (2,4,8),true,(36871/250000)⟩,
   ⟨areaIndex (3,4,5),false,(136119/500000)⟩, ⟨areaIndex (1,2,5),true,(147573/1000000)⟩, ⟨areaIndex (0,1,4),false,(663211/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(281777/1000000)⟩, ⟨areaIndex (1,2,8),true,(300383/1000000)⟩, ⟨areaIndex (1,2,4),true,(178879/500000)⟩,
   ⟨areaIndex (0,3,5),true,(143169/500000)⟩, ⟨areaIndex (0,1,3),true,(397249/1000000)⟩, ⟨areaIndex (2,3,7),true,(35841/200000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[426, 141, 458, 469, 9, 29, 20],⟨areaIndex (3,5,7),true,(319951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[425, 435, 18, 26, 5, 397],⟨areaIndex (2,5,8),false,(520407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[398, 1, 441, 13, 396, 5],⟨areaIndex (3,4,7),false,(133977/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[399, 437, 9, 24, 478, 13, 476],⟨areaIndex (0,1,8),true,(586/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[400, 438, 10, 25, 8, 34],⟨areaIndex (1,5,8),true,(5781/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[401, 439, 11, 26, 446, 441],⟨areaIndex (4,5,8),true,(25013/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[4, 19, 443, 445, 447, 8],⟨areaIndex (2,4,7),true,(75189/500000)⟩⟩, .regular ⟨.polynomial 51,[453, 20],⟨areaIndex (1,3,5),true,(695627/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[445, 8],⟨areaIndex (2,3,5),true,(145553/200000)⟩⟩, .regular ⟨.polynomial 29,[460, 457, 10],⟨areaIndex (1,3,4),true,(42099/125000)⟩⟩,
   .regular ⟨.polynomial 30,[461, 456, 10],⟨areaIndex (1,3,8),true,(62783/200000)⟩⟩, .regular ⟨.polynomial 31,[458, 6, 5],⟨areaIndex (1,4,5),true,(106073/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(106073/250000)⟩, ⟨areaIndex (1,3,8),true,(62783/200000)⟩, ⟨areaIndex (1,3,4),true,(42099/125000)⟩,
   ⟨areaIndex (2,3,5),true,(145553/200000)⟩, ⟨areaIndex (1,3,5),true,(695627/1000000)⟩, ⟨areaIndex (2,4,7),true,(75189/500000)⟩,
   ⟨areaIndex (4,5,8),true,(25013/250000)⟩, ⟨areaIndex (1,5,8),true,(5781/25000)⟩, ⟨areaIndex (0,1,8),true,(586/3125)⟩,
   ⟨areaIndex (3,4,7),false,(133977/500000)⟩, ⟨areaIndex (2,5,8),false,(520407/1000000)⟩, ⟨areaIndex (3,5,7),true,(319951/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 6,[3, 447, 454, 448, 406],⟨areaIndex (3,5,9),true,(31181/125000)⟩⟩, .regular ⟨.polynomial 9,[17, 447, 5, 19, 409],⟨areaIndex (1,5,8),true,(231241/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[465, 7, 462, 25, 11],⟨areaIndex (1,2,7),true,(114389/1000000)⟩⟩, .regular ⟨.polynomial 44,[454, 462, 452, 3, 21, 463, 440],⟨areaIndex (5,7,8),true,(95779/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[1, 464, 9],⟨areaIndex (1,2,4),true,(357767/1000000)⟩⟩, .regular ⟨.polynomial 54,[2, 463, 454],⟨areaIndex (1,2,8),true,(300389/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[8],⟨areaIndex (0,1,4),false,(82901/125000)⟩⟩, .support 55 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [1, 17] ⟨areaIndex (1,2,5),true,(147579/1000000)⟩,
   .regular ⟨.polynomial 23,[11],⟨areaIndex (3,4,5),false,(54447/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[2, 468, 482, 17, 491, 4],⟨areaIndex (2,4,8),true,(73743/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[446, 456, 8, 11, 2, 418],⟨areaIndex (2,5,8),false,(130101/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[0, 7, 460, 462, 464, 1],⟨areaIndex (2,4,7),true,(150379/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(150379/1000000)⟩, ⟨areaIndex (2,5,8),false,(130101/250000)⟩, ⟨areaIndex (2,4,8),true,(73743/500000)⟩,
   ⟨areaIndex (3,4,5),false,(54447/200000)⟩, ⟨areaIndex (1,2,5),true,(147579/1000000)⟩, ⟨areaIndex (0,1,4),false,(82901/125000)⟩,
   ⟨areaIndex (1,2,8),true,(300389/1000000)⟩, ⟨areaIndex (1,2,4),true,(357767/1000000)⟩, ⟨areaIndex (5,7,8),true,(95779/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(114389/1000000)⟩, ⟨areaIndex (1,5,8),true,(231241/1000000)⟩, ⟨areaIndex (3,5,9),true,(31181/125000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(357767/1000000)⟩, ⟨areaIndex (1,2,7),true,(114389/1000000)⟩, ⟨areaIndex (1,2,8),true,(300389/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(695627/1000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(145553/200000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,7),true,(150379/1000000)⟩, ⟨areaIndex (2,4,8),true,(73743/500000)⟩,
   ⟨areaIndex (3,4,5),false,(54447/200000)⟩, ⟨areaIndex (3,5,9),true,(31181/125000)⟩]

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
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hsub : exported.all (state36.contains) = true := by decide +kernel
  intro e he
  exact hb37 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpppmpStage1
