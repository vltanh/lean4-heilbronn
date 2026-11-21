module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpmpmmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpmmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(824963/1000000)), ((21139/200000),(106263/200000)), ((455957/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((53829/125000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((133931/500000),(747711/1000000)), ((212863/1000000),(667273/1000000)), ((21133/200000),(46729/62500)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(13507/25000))]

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
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,4,8) true, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,9),false,(855357076369/1000000000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,7),false,(670490372007/1000000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(897284932349/1000000000000)⟩,
   ⟨areaIndex (0,1,9),false,(158974686063/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116807/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (855357076369/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false false
      [((-1),[4, 9]), ((1),[0, 4]), ((1),[8]), ((-1),[0, 8])] (670490372007/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (897284932349/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (158974686063/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,2,4,7,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,2,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 9 2 4 7 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 8 0 4 7 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 3 5 0 1 4 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,1,4,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,2,7,8)

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (1,2,4,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,4,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def terms16 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation21 : Relation := .fan (0,1,4) 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (0,3,9) 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .fan (0,4,7) 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .fan (1,2,4) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (1,2,8) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (1,3,4) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (1,4,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (2,5,8) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 1 7 2 3 4 9

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 4 9 0 3 5 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 7 8 0 2 4 9

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (0,3,4,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def terms42 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation44 : Relation := .six 3 8 0 4 5 9

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (0,2,3,4)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 2 7 0 3 4 9

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 7 9 0 1 2 4

def clause47 : Clause := [(relation47.index facts false).getD []]

def terms48 : SignedPoly := [((-1),[(3,7,9),(2,3,9)]), ((-1023/1000),[(3,7,9)]), ((1023/1000),[(2,3,7)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 7) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   clause16_holds S hbox hs,
   clause17_holds S hbox hs,
   clause18_holds S hbox hs,
   clause19_holds S hs,
   clause20_holds S hs,
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   clause42_holds S hs,
   clause43_holds S hs,
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   clause48_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 44, 23],⟨areaIndex (0,2,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 45, 12],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[57, 45, 56, 52, 9],⟨areaIndex (0,1,9),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 3,[55, 42, 53, 48, 7],⟨areaIndex (0,2,7),true,(25703/250000)⟩⟩,
   .regular ⟨.polynomial 4,[59, 28, 55, 42, 11],⟨areaIndex (1,2,5),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 5,[60, 27, 57, 40, 8],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩,
   .regular ⟨.polynomial 6,[58, 25, 2, 29, 5],⟨areaIndex (2,4,7),true,(21307/200000)⟩⟩, .regular ⟨.polynomial 7,[59, 19, 51, 0, 12],⟨areaIndex (2,4,8),true,(111037/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 23, 51, 33, 14],⟨areaIndex (2,4,9),true,(93141/1000000)⟩⟩, .regular ⟨.polynomial 9,[21, 3, 28, 52, 1, 48, 7],⟨areaIndex (2,4,7),true,(7531/62500)⟩⟩,
   .regular ⟨.polynomial 10,[55, 28, 49, 2, 53, 29, 9],⟨areaIndex (4,7,9),true,(144937/1000000)⟩⟩, .regular ⟨.polynomial 11,[65, 25, 41, 60, 55, 44, 11],⟨areaIndex (0,1,8),true,(125473/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(125473/1000000)⟩, ⟨areaIndex (4,7,9),true,(144937/1000000)⟩, ⟨areaIndex (2,4,7),true,(7531/62500)⟩,
   ⟨areaIndex (2,4,9),true,(93141/1000000)⟩, ⟨areaIndex (2,4,8),true,(111037/1000000)⟩, ⟨areaIndex (2,4,7),true,(21307/200000)⟩,
   ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (1,2,5),true,(25661/250000)⟩, ⟨areaIndex (0,2,7),true,(25703/250000)⟩,
   ⟨areaIndex (0,1,9),true,(25661/250000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (0,2,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[0, 56, 42],⟨areaIndex (0,1,4),true,(311473/1000000)⟩⟩, .regular ⟨.polynomial 13,[9, 53, 32],⟨areaIndex (0,2,8),true,(72203/250000)⟩⟩,
   .regular ⟨.polynomial 14,[51, 45, 4],⟨areaIndex (1,2,4),true,(4789/15625)⟩⟩, .regular ⟨.polynomial 15,[46, 43, 4],⟨areaIndex (1,4,9),true,(330937/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[50],⟨areaIndex (0,1,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 17,[41],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 18,[33],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 19,[36],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 20,[44],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[4, 51, 65, 9, 76, 28],⟨areaIndex (0,2,8),false,(642157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[5, 52, 66, 10, 19, 26],⟨areaIndex (0,8,9),false,(159961/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[6, 53, 67, 11, 75, 8],⟨areaIndex (2,4,8),true,(129051/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(129051/1000000)⟩, ⟨areaIndex (0,8,9),false,(159961/250000)⟩, ⟨areaIndex (0,2,8),false,(642157/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (4,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (0,1,4),false,(721/1000)⟩, ⟨areaIndex (1,4,9),true,(330937/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(4789/15625)⟩, ⟨areaIndex (0,2,8),true,(72203/250000)⟩, ⟨areaIndex (0,1,4),true,(311473/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[7, 54, 68, 12, 75, 19, 25],⟨areaIndex (2,5,8),false,(628917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[8, 55, 69, 13, 68, 9],⟨areaIndex (4,8,9),true,(33051/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[34, 52, 74, 22, 67, 46, 40],⟨areaIndex (5,7,8),true,(56139/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[34, 3, 71, 13, 74, 52, 42],⟨areaIndex (3,8,9),true,(120227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[6, 47, 68, 24, 75, 53, 0],⟨areaIndex (3,7,9),true,(15537/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[7, 48, 69, 25, 72, 20, 3],⟨areaIndex (4,7,9),true,(93207/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[34, 0, 69, 75, 34],⟨areaIndex (0,4,7),false,(600723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[8, 41, 70, 71, 86, 67, 66],⟨areaIndex (1,2,7),true,(60017/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[33, 45, 52, 8, 87, 19, 85],⟨areaIndex (0,1,8),true,(162141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 6, 52, 54, 57, 9],⟨areaIndex (2,4,7),true,(121707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[9, 7, 53, 55, 61, 51, 50],⟨areaIndex (3,4,7),true,(125043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[35, 48, 49, 51, 83, 80, 77],⟨areaIndex (0,7,8),true,(61309/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(61309/500000)⟩, ⟨areaIndex (3,4,7),true,(125043/1000000)⟩, ⟨areaIndex (2,4,7),true,(121707/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(162141/1000000)⟩, ⟨areaIndex (1,2,7),true,(60017/500000)⟩, ⟨areaIndex (0,4,7),false,(600723/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(93207/500000)⟩, ⟨areaIndex (3,7,9),true,(15537/125000)⟩, ⟨areaIndex (3,8,9),true,(120227/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(56139/500000)⟩, ⟨areaIndex (4,8,9),true,(33051/250000)⟩, ⟨areaIndex (2,5,8),false,(628917/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 21,[3, 80, 66],⟨areaIndex (0,1,4),true,(348141/1000000)⟩⟩, .regular ⟨.polynomial 22,[85, 76, 8],⟨areaIndex (0,3,9),true,(38787/125000)⟩⟩,
   .regular ⟨.polynomial 23,[82, 2, 50],⟨areaIndex (0,4,7),true,(154309/500000)⟩⟩, .regular ⟨.polynomial 24,[7, 70, 5],⟨areaIndex (1,2,4),true,(334741/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[8, 69, 59],⟨areaIndex (1,2,8),true,(153017/500000)⟩⟩, .regular ⟨.polynomial 26,[73, 72, 6],⟨areaIndex (1,3,4),true,(311043/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[73, 70, 12],⟨areaIndex (1,4,9),true,(186207/500000)⟩⟩, .regular ⟨.polynomial 28,[64, 62, 16],⟨areaIndex (2,5,8),true,(149139/500000)⟩⟩,
   .regular ⟨.polynomial 29,[99, 90, 97, 96, 27],⟨areaIndex (0,2,5),true,(101513/1000000)⟩⟩, .regular ⟨.polynomial 2,[100, 88, 8, 39, 52],⟨areaIndex (0,1,9),true,(1726/15625)⟩⟩,
   .regular ⟨.polynomial 30,[99, 89, 0, 92, 29],⟨areaIndex (0,5,9),true,(20753/200000)⟩⟩, .regular ⟨.polynomial 3,[99, 86, 41, 8, 51],⟨areaIndex (0,2,7),true,(106409/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(106409/1000000)⟩, ⟨areaIndex (0,5,9),true,(20753/200000)⟩, ⟨areaIndex (0,1,9),true,(1726/15625)⟩,
   ⟨areaIndex (0,2,5),true,(101513/1000000)⟩, ⟨areaIndex (2,5,8),true,(149139/500000)⟩, ⟨areaIndex (1,4,9),true,(186207/500000)⟩,
   ⟨areaIndex (1,3,4),true,(311043/1000000)⟩, ⟨areaIndex (1,2,8),true,(153017/500000)⟩, ⟨areaIndex (1,2,4),true,(334741/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(154309/500000)⟩, ⟨areaIndex (0,3,9),true,(38787/125000)⟩, ⟨areaIndex (0,1,4),true,(348141/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 4,[103, 72, 3, 8, 55],⟨areaIndex (1,2,5),true,(111757/1000000)⟩⟩, .regular ⟨.polynomial 5,[104, 40, 101, 84, 52],⟨areaIndex (0,2,9),true,(94349/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 75, 85, 77, 32],⟨areaIndex (1,2,3),true,(68863/500000)⟩⟩, .regular ⟨.polynomial 32,[2, 42, 86, 75, 54],⟨areaIndex (2,5,9),true,(96601/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[79, 0, 77, 76, 32],⟨areaIndex (2,4,9),true,(105383/1000000)⟩⟩, .regular ⟨.polynomial 34,[105, 83, 97, 13, 36],⟨areaIndex (2,4,8),true,(66347/500000)⟩⟩,
   .regular ⟨.polynomial 35,[98, 11, 97, 84, 37],⟨areaIndex (4,8,9),true,(68777/500000)⟩⟩, .regular ⟨.polynomial 36,[79, 70, 2, 72, 36],⟨areaIndex (2,3,4),true,(29837/250000)⟩⟩,
   .regular ⟨.polynomial 37,[91, 71, 13, 81, 38],⟨areaIndex (1,3,9),true,(141449/1000000)⟩⟩, .regular ⟨.polynomial 9,[69, 7, 76, 100, 3, 96, 34],⟨areaIndex (2,4,7),true,(133871/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[73, 26, 5, 90, 83, 89, 37],⟨areaIndex (1,7,9),true,(96773/1000000)⟩⟩, .regular ⟨.polynomial 39,[108, 4, 73, 102, 100, 74, 40],⟨areaIndex (0,3,8),true,(21847/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(21847/200000)⟩, ⟨areaIndex (1,7,9),true,(96773/1000000)⟩, ⟨areaIndex (2,4,7),true,(133871/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(141449/1000000)⟩, ⟨areaIndex (2,3,4),true,(29837/250000)⟩, ⟨areaIndex (4,8,9),true,(68777/500000)⟩,
   ⟨areaIndex (2,4,8),true,(66347/500000)⟩, ⟨areaIndex (2,4,9),true,(105383/1000000)⟩, ⟨areaIndex (2,5,9),true,(96601/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(68863/500000)⟩, ⟨areaIndex (0,2,9),true,(94349/1000000)⟩, ⟨areaIndex (1,2,5),true,(111757/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[7, 24, 103, 79, 10, 72, 67],⟨areaIndex (7,8,9),true,(48911/500000)⟩⟩, .regular ⟨.polynomial 41,[1, 105, 77],⟨areaIndex (0,3,4),true,(59047/200000)⟩⟩,
   .regular ⟨.polynomial 14,[30, 93, 4],⟨areaIndex (1,2,4),true,(69381/200000)⟩⟩, .regular ⟨.polynomial 15,[94, 4, 33],⟨areaIndex (1,4,9),true,(376187/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[22],⟨areaIndex (0,1,4),false,(688957/1000000)⟩⟩, .regular ⟨.polynomial 42,[14],⟨areaIndex (1,2,5),true,(68863/500000)⟩⟩,
   .regular ⟨.polynomial 20,[10],⟨areaIndex (2,4,5),false,(220163/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[2, 97, 111, 34, 122, 74],⟨areaIndex (0,2,8),false,(631021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[3, 98, 112, 35, 22, 72],⟨areaIndex (0,8,9),false,(627613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,9, true⟩,[4, 99, 113, 36, 78, 71],⟨areaIndex (1,8,9),false,(731731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[5, 100, 114, 37, 122, 7],⟨areaIndex (2,4,8),true,(35127/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[6, 101, 115, 38, 33, 14, 86],⟨areaIndex (3,8,9),true,(16109/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(16109/125000)⟩, ⟨areaIndex (2,4,8),true,(35127/250000)⟩, ⟨areaIndex (1,8,9),false,(731731/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(627613/1000000)⟩, ⟨areaIndex (0,2,8),false,(631021/1000000)⟩, ⟨areaIndex (2,4,5),false,(220163/250000)⟩,
   ⟨areaIndex (1,2,5),true,(68863/500000)⟩, ⟨areaIndex (0,1,4),false,(688957/1000000)⟩, ⟨areaIndex (1,4,9),true,(376187/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(69381/200000)⟩, ⟨areaIndex (0,3,4),true,(59047/200000)⟩, ⟨areaIndex (7,8,9),true,(48911/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[7, 102, 116, 39, 115, 8],⟨areaIndex (4,8,9),true,(7223/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[81, 99, 121, 25, 114, 29, 87],⟨areaIndex (5,7,8),true,(28569/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[6, 93, 38, 26, 12, 18, 90],⟨areaIndex (3,4,7),true,(5117/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[7, 94, 39, 27, 37, 100, 3],⟨areaIndex (3,7,9),true,(65537/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[8, 95, 40, 28, 119, 23, 3],⟨areaIndex (4,7,9),true,(198723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[46, 89, 41, 121, 39, 92, 1],⟨areaIndex (3,8,9),true,(66267/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[82, 1, 117, 39, 82],⟨areaIndex (0,4,7),false,(294207/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[10, 18, 118, 43, 134, 38, 114],⟨areaIndex (1,2,7),true,(124567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[10, 19, 21, 109, 133, 121, 33],⟨areaIndex (0,5,7),true,(2949/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[14, 94, 37, 10, 136, 44, 134],⟨areaIndex (0,1,8),true,(22427/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[82, 95, 96, 98, 130, 43, 1],⟨areaIndex (0,7,8),true,(1993/15625)⟩⟩, .regular ⟨.polynomial 43,[95, 22],⟨areaIndex (0,4,9),true,(87209/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(87209/125000)⟩, ⟨areaIndex (0,7,8),true,(1993/15625)⟩, ⟨areaIndex (0,1,8),true,(22427/125000)⟩,
   ⟨areaIndex (0,5,7),true,(2949/31250)⟩, ⟨areaIndex (1,2,7),true,(124567/1000000)⟩, ⟨areaIndex (0,4,7),false,(294207/500000)⟩,
   ⟨areaIndex (3,8,9),true,(66267/500000)⟩, ⟨areaIndex (4,7,9),true,(198723/1000000)⟩, ⟨areaIndex (3,7,9),true,(65537/500000)⟩,
   ⟨areaIndex (3,4,7),true,(5117/40000)⟩, ⟨areaIndex (5,7,8),true,(28569/250000)⟩, ⟨areaIndex (4,8,9),true,(7223/50000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 21,[2, 128, 114],⟨areaIndex (0,1,4),true,(45677/125000)⟩⟩, .regular ⟨.polynomial 22,[133, 124, 9],⟨areaIndex (0,3,9),true,(158537/500000)⟩⟩,
   .regular ⟨.polynomial 23,[130, 3, 98],⟨areaIndex (0,4,7),true,(19597/62500)⟩⟩, .regular ⟨.polynomial 24,[7, 118, 29],⟨areaIndex (1,2,4),true,(175719/500000)⟩⟩,
   .regular ⟨.polynomial 25,[8, 117, 107],⟨areaIndex (1,2,8),true,(310567/1000000)⟩⟩, .regular ⟨.polynomial 26,[121, 120, 14],⟨areaIndex (1,3,4),true,(12557/40000)⟩⟩,
   .regular ⟨.polynomial 28,[111, 109, 16],⟨areaIndex (2,5,8),true,(75069/250000)⟩⟩, .regular ⟨.polynomial 2,[146, 7, 6, 41, 98],⟨areaIndex (0,1,9),true,(112707/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[145, 8, 0, 138, 27],⟨areaIndex (0,5,9),true,(10939/100000)⟩⟩, .regular ⟨.polynomial 3,[145, 132, 43, 6, 97],⟨areaIndex (0,2,7),true,(106943/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[149, 41, 146, 129, 97],⟨areaIndex (0,2,9),true,(11977/125000)⟩⟩, .regular ⟨.polynomial 31,[7, 120, 130, 39, 77],⟨areaIndex (1,2,3),true,(71541/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(71541/500000)⟩, ⟨areaIndex (0,2,9),true,(11977/125000)⟩, ⟨areaIndex (0,2,7),true,(106943/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(10939/100000)⟩, ⟨areaIndex (0,1,9),true,(112707/1000000)⟩, ⟨areaIndex (2,5,8),true,(75069/250000)⟩,
   ⟨areaIndex (1,3,4),true,(12557/40000)⟩, ⟨areaIndex (1,2,8),true,(310567/1000000)⟩, ⟨areaIndex (1,2,4),true,(175719/500000)⟩,
   ⟨areaIndex (0,4,7),true,(19597/62500)⟩, ⟨areaIndex (0,3,9),true,(158537/500000)⟩, ⟨areaIndex (0,1,4),true,(45677/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 32,[30, 43, 131, 120, 99],⟨areaIndex (2,5,9),true,(101891/1000000)⟩⟩, .regular ⟨.polynomial 33,[41, 0, 122, 121, 77],⟨areaIndex (2,4,9),true,(106383/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[150, 128, 142, 10, 33],⟨areaIndex (2,4,8),true,(441/3125)⟩⟩, .regular ⟨.polynomial 36,[123, 114, 1, 116, 80],⟨areaIndex (2,3,4),true,(119703/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[112, 5, 119, 16, 1, 139, 31],⟨areaIndex (2,4,7),true,(13849/100000)⟩⟩, .regular ⟨.polynomial 38,[116, 21, 3, 133, 126, 132, 80],⟨areaIndex (1,7,9),true,(19691/200000)⟩⟩,
   .regular ⟨.polynomial 44,[148, 24, 9, 118, 18, 116, 83],⟨areaIndex (0,3,8),true,(27753/250000)⟩⟩, .regular ⟨.polynomial 40,[5, 20, 19, 122, 8, 115, 110],⟨areaIndex (7,8,9),true,(99099/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[111, 42, 83],⟨areaIndex (0,2,3),false,(446171/500000)⟩⟩, .regular ⟨.polynomial 41,[2, 149, 121],⟨areaIndex (0,3,4),true,(74253/250000)⟩⟩,
   .regular ⟨.polynomial 14,[26, 137, 5],⟨areaIndex (1,2,4),true,(356057/1000000)⟩⟩, .regular ⟨.polynomial 15,[138, 5, 30],⟨areaIndex (1,4,9),true,(195089/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(195089/500000)⟩, ⟨areaIndex (1,2,4),true,(356057/1000000)⟩, ⟨areaIndex (0,3,4),true,(74253/250000)⟩,
   ⟨areaIndex (0,2,3),false,(446171/500000)⟩, ⟨areaIndex (7,8,9),true,(99099/1000000)⟩, ⟨areaIndex (0,3,8),true,(27753/250000)⟩,
   ⟨areaIndex (1,7,9),true,(19691/200000)⟩, ⟨areaIndex (2,4,7),true,(13849/100000)⟩, ⟨areaIndex (2,3,4),true,(119703/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(441/3125)⟩, ⟨areaIndex (2,4,9),true,(106383/1000000)⟩, ⟨areaIndex (2,5,9),true,(101891/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 16,[18],⟨areaIndex (0,1,4),false,(27443/40000)⟩⟩, .regular ⟨.polynomial 16,[24],⟨areaIndex (1,3,4),false,(79323/125000)⟩⟩,
   .regular ⟨.polynomial 42,[14],⟨areaIndex (1,2,5),true,(71541/500000)⟩⟩, .regular ⟨.polynomial 20,[11],⟨areaIndex (2,4,5),false,(880297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[3, 142, 156, 30, 167, 119],⟨areaIndex (0,2,8),false,(629969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[4, 143, 157, 31, 21, 117],⟨areaIndex (0,8,9),false,(78281/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,9, true⟩,[5, 144, 158, 32, 123, 116],⟨areaIndex (1,8,9),false,(182803/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[6, 145, 159, 33, 167, 8],⟨areaIndex (2,4,8),true,(142339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[7, 146, 160, 34, 32, 8],⟨areaIndex (4,8,9),true,(73731/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[12, 143, 165, 23, 158, 26, 131],⟨areaIndex (5,7,8),true,(57301/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[5, 137, 35, 24, 12, 18, 134],⟨areaIndex (3,4,7),true,(32131/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[6, 138, 36, 25, 33, 144, 41],⟨areaIndex (3,7,9),true,(13279/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(13279/100000)⟩, ⟨areaIndex (3,4,7),true,(32131/250000)⟩, ⟨areaIndex (5,7,8),true,(57301/500000)⟩,
   ⟨areaIndex (4,8,9),true,(73731/500000)⟩, ⟨areaIndex (2,4,8),true,(142339/1000000)⟩, ⟨areaIndex (1,8,9),false,(182803/250000)⟩,
   ⟨areaIndex (0,8,9),false,(78281/125000)⟩, ⟨areaIndex (0,2,8),false,(629969/1000000)⟩, ⟨areaIndex (2,4,5),false,(880297/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(71541/500000)⟩, ⟨areaIndex (1,3,4),false,(79323/125000)⟩, ⟨areaIndex (0,1,4),false,(27443/40000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[7, 139, 37, 26, 36, 22, 3],⟨areaIndex (4,7,9),true,(100323/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[42, 133, 38, 165, 35, 136, 1],⟨areaIndex (3,8,9),true,(8419/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[126, 1, 161, 35, 126],⟨areaIndex (0,4,7),false,(586491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[9, 19, 162, 40, 178, 34, 158],⟨areaIndex (1,2,7),true,(125309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[14, 5, 155, 156, 159, 149, 26],⟨areaIndex (2,7,9),true,(94961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[10, 21, 23, 154, 178, 166, 32],⟨areaIndex (0,5,7),true,(23771/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[14, 139, 35, 10, 181, 41, 179],⟨areaIndex (0,1,8),true,(185923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[127, 140, 141, 143, 175, 40, 1],⟨areaIndex (0,7,8),true,(128451/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[140, 24],⟨areaIndex (0,4,9),true,(698949/1000000)⟩⟩, .regular ⟨.polynomial 21,[2, 173, 159],⟨areaIndex (0,1,4),true,(371923/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[178, 169, 10],⟨areaIndex (0,3,9),true,(31879/100000)⟩⟩, .regular ⟨.polynomial 23,[175, 3, 143],⟨areaIndex (0,4,7),true,(314451/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(314451/1000000)⟩, ⟨areaIndex (0,3,9),true,(31879/100000)⟩, ⟨areaIndex (0,1,4),true,(371923/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(698949/1000000)⟩, ⟨areaIndex (0,7,8),true,(128451/1000000)⟩, ⟨areaIndex (0,1,8),true,(185923/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(23771/250000)⟩, ⟨areaIndex (2,7,9),true,(94961/1000000)⟩, ⟨areaIndex (1,2,7),true,(125309/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(586491/1000000)⟩, ⟨areaIndex (3,8,9),true,(8419/62500)⟩, ⟨areaIndex (4,7,9),true,(100323/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 24,[8, 163, 31],⟨areaIndex (1,2,4),true,(356799/1000000)⟩⟩, .regular ⟨.polynomial 25,[9, 162, 152],⟨areaIndex (1,2,8),true,(311309/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[166, 165, 15],⟨areaIndex (1,3,4),true,(78631/250000)⟩⟩, .regular ⟨.polynomial 28,[156, 154, 17],⟨areaIndex (2,5,8),true,(150301/500000)⟩⟩,
   .regular ⟨.polynomial 2,[191, 7, 6, 41, 143],⟨areaIndex (0,1,9),true,(114157/1000000)⟩⟩, .regular ⟨.polynomial 30,[190, 8, 0, 183, 28],⟨areaIndex (0,5,9),true,(110219/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[190, 177, 43, 6, 142],⟨areaIndex (0,2,7),true,(26891/250000)⟩⟩, .regular ⟨.polynomial 5,[194, 41, 191, 174, 142],⟨areaIndex (0,2,9),true,(1499/15625)⟩⟩,
   .regular ⟨.polynomial 31,[7, 165, 175, 40, 122],⟨areaIndex (1,2,3),true,(144819/1000000)⟩⟩, .regular ⟨.polynomial 32,[30, 43, 176, 165, 144],⟨areaIndex (2,5,9),true,(102803/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[42, 0, 167, 166, 122],⟨areaIndex (2,4,9),true,(21317/200000)⟩⟩, .regular ⟨.polynomial 34,[195, 173, 187, 10, 34],⟨areaIndex (2,4,8),true,(142439/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(142439/1000000)⟩, ⟨areaIndex (2,4,9),true,(21317/200000)⟩, ⟨areaIndex (2,5,9),true,(102803/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(144819/1000000)⟩, ⟨areaIndex (0,2,9),true,(1499/15625)⟩, ⟨areaIndex (0,2,7),true,(26891/250000)⟩,
   ⟨areaIndex (0,5,9),true,(110219/1000000)⟩, ⟨areaIndex (0,1,9),true,(114157/1000000)⟩, ⟨areaIndex (2,5,8),true,(150301/500000)⟩,
   ⟨areaIndex (1,3,4),true,(78631/250000)⟩, ⟨areaIndex (1,2,8),true,(311309/1000000)⟩, ⟨areaIndex (1,2,4),true,(356799/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 36,[168, 159, 1, 161, 125],⟨areaIndex (2,3,4),true,(59887/500000)⟩⟩, .regular ⟨.polynomial 9,[157, 5, 164, 16, 1, 184, 31],⟨areaIndex (2,4,7),true,(27839/200000)⟩⟩,
   .regular ⟨.polynomial 46,[40, 21, 161, 7, 15, 0, 150],⟨areaIndex (2,3,7),true,(23457/250000)⟩⟩, .regular ⟨.polynomial 44,[193, 25, 9, 163, 18, 161, 128],⟨areaIndex (0,3,8),true,(55759/500000)⟩⟩,
   .regular ⟨.polynomial 40,[5, 20, 19, 167, 8, 160, 155],⟨areaIndex (7,8,9),true,(12423/125000)⟩⟩, .regular ⟨.polynomial 47,[204, 28, 16, 188, 19, 24, 156],⟨areaIndex (1,7,9),true,(24717/250000)⟩⟩,
   .regular ⟨.polynomial 45,[157, 44, 129],⟨areaIndex (0,2,3),false,(178113/200000)⟩⟩, .regular ⟨.polynomial 41,[3, 195, 167],⟨areaIndex (0,3,4),true,(148759/500000)⟩⟩,
   .regular ⟨.polynomial 14,[28, 183, 6],⟨areaIndex (1,2,4),true,(5586/15625)⟩⟩, .regular ⟨.polynomial 15,[184, 3, 32],⟨areaIndex (1,4,9),true,(196257/500000)⟩⟩,
   .regular ⟨.polynomial 16,[19],⟨areaIndex (0,1,4),false,(171369/250000)⟩⟩, .regular ⟨.polynomial 16,[25],⟨areaIndex (1,3,4),false,(628077/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(628077/1000000)⟩, ⟨areaIndex (0,1,4),false,(171369/250000)⟩, ⟨areaIndex (1,4,9),true,(196257/500000)⟩,
   ⟨areaIndex (1,2,4),true,(5586/15625)⟩, ⟨areaIndex (0,3,4),true,(148759/500000)⟩, ⟨areaIndex (0,2,3),false,(178113/200000)⟩,
   ⟨areaIndex (1,7,9),true,(24717/250000)⟩, ⟨areaIndex (7,8,9),true,(12423/125000)⟩, ⟨areaIndex (0,3,8),true,(55759/500000)⟩,
   ⟨areaIndex (2,3,7),true,(23457/250000)⟩, ⟨areaIndex (2,4,7),true,(27839/200000)⟩, ⟨areaIndex (2,3,4),true,(59887/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 42,[15],⟨areaIndex (1,2,5),true,(144819/1000000)⟩⟩, .regular ⟨.polynomial 20,[12],⟨areaIndex (2,4,5),false,(440113/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[3, 188, 202, 31, 213, 165],⟨areaIndex (0,2,8),false,(629749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[4, 189, 203, 32, 22, 163],⟨areaIndex (0,8,9),false,(625829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,9, true⟩,[5, 190, 204, 33, 169, 162],⟨areaIndex (1,8,9),false,(22847/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[6, 191, 205, 34, 213, 8],⟨areaIndex (2,4,8),true,(142659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[7, 192, 206, 35, 33, 8],⟨areaIndex (4,8,9),true,(148081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[12, 16, 211, 24, 204, 27, 177],⟨areaIndex (5,7,8),true,(114679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[5, 183, 36, 25, 12, 19, 180],⟨areaIndex (3,4,7),true,(128663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[6, 184, 37, 26, 34, 190, 43],⟨areaIndex (3,7,9),true,(133467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[7, 185, 38, 27, 37, 23, 3],⟨areaIndex (4,7,9),true,(201151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[44, 179, 39, 211, 36, 182, 1],⟨areaIndex (3,8,9),true,(6761/50000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(6761/50000)⟩, ⟨areaIndex (4,7,9),true,(201151/1000000)⟩, ⟨areaIndex (3,7,9),true,(133467/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(128663/1000000)⟩, ⟨areaIndex (5,7,8),true,(114679/1000000)⟩, ⟨areaIndex (4,8,9),true,(148081/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(142659/1000000)⟩, ⟨areaIndex (1,8,9),false,(22847/31250)⟩, ⟨areaIndex (0,8,9),false,(625829/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(629749/1000000)⟩, ⟨areaIndex (2,4,5),false,(440113/500000)⟩, ⟨areaIndex (1,2,5),true,(144819/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[172, 1, 207, 36, 172],⟨areaIndex (0,4,7),false,(292993/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[9, 20, 208, 41, 224, 35, 204],⟨areaIndex (1,2,7),true,(125441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[14, 5, 201, 202, 205, 195, 27],⟨areaIndex (2,7,9),true,(95011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[10, 22, 21, 200, 224, 212, 33],⟨areaIndex (0,5,7),true,(9519/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[14, 185, 36, 10, 227, 42, 225],⟨areaIndex (0,1,8),true,(188253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[173, 186, 187, 189, 221, 41, 1],⟨areaIndex (0,7,8),true,(128611/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[186, 25],⟨areaIndex (0,4,9),true,(349617/500000)⟩⟩, .regular ⟨.polynomial 21,[2, 219, 205],⟨areaIndex (0,1,4),true,(374253/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[224, 215, 10],⟨areaIndex (0,3,9),true,(319467/1000000)⟩⟩, .regular ⟨.polynomial 23,[221, 3, 189],⟨areaIndex (0,4,7),true,(314611/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[8, 209, 32],⟨areaIndex (1,2,4),true,(89409/250000)⟩⟩, .regular ⟨.polynomial 25,[9, 208, 198],⟨areaIndex (1,2,8),true,(311441/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(311441/1000000)⟩, ⟨areaIndex (1,2,4),true,(89409/250000)⟩, ⟨areaIndex (0,4,7),true,(314611/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(319467/1000000)⟩, ⟨areaIndex (0,1,4),true,(374253/1000000)⟩, ⟨areaIndex (0,4,9),true,(349617/500000)⟩,
   ⟨areaIndex (0,7,8),true,(128611/1000000)⟩, ⟨areaIndex (0,1,8),true,(188253/1000000)⟩, ⟨areaIndex (0,5,7),true,(9519/100000)⟩,
   ⟨areaIndex (2,7,9),true,(95011/1000000)⟩, ⟨areaIndex (1,2,7),true,(125441/1000000)⟩, ⟨areaIndex (0,4,7),false,(292993/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 26,[212, 211, 15],⟨areaIndex (1,3,4),true,(314663/1000000)⟩⟩, .regular ⟨.polynomial 28,[202, 200, 17],⟨areaIndex (2,5,8),true,(300679/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[237, 7, 6, 42, 189],⟨areaIndex (0,1,9),true,(114491/1000000)⟩⟩, .regular ⟨.polynomial 30,[236, 8, 0, 229, 28],⟨areaIndex (0,5,9),true,(110399/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[236, 223, 44, 6, 188],⟨areaIndex (0,2,7),true,(13453/125000)⟩⟩, .regular ⟨.polynomial 5,[240, 42, 237, 220, 188],⟨areaIndex (0,2,9),true,(2399/25000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 211, 221, 41, 168],⟨areaIndex (1,2,3),true,(29019/200000)⟩⟩, .regular ⟨.polynomial 32,[30, 44, 222, 211, 190],⟨areaIndex (2,5,9),true,(103079/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[43, 0, 213, 212, 168],⟨areaIndex (2,4,9),true,(106641/1000000)⟩⟩, .regular ⟨.polynomial 33,[169, 171, 44, 1, 213],⟨areaIndex (2,3,9),false,(75029/250000)⟩⟩,
   .regular ⟨.polynomial 34,[242, 220, 234, 11, 35],⟨areaIndex (2,4,8),true,(142677/1000000)⟩⟩, .regular ⟨.polynomial 36,[215, 206, 2, 208, 172],⟨areaIndex (2,3,4),true,(59897/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(59897/500000)⟩, ⟨areaIndex (2,4,8),true,(142677/1000000)⟩, ⟨areaIndex (2,3,9),false,(75029/250000)⟩,
   ⟨areaIndex (2,4,9),true,(106641/1000000)⟩, ⟨areaIndex (2,5,9),true,(103079/1000000)⟩, ⟨areaIndex (1,2,3),true,(29019/200000)⟩,
   ⟨areaIndex (0,2,9),true,(2399/25000)⟩, ⟨areaIndex (0,2,7),true,(13453/125000)⟩, ⟨areaIndex (0,5,9),true,(110399/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(114491/1000000)⟩, ⟨areaIndex (2,5,8),true,(300679/1000000)⟩, ⟨areaIndex (1,3,4),true,(314663/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 9,[204, 6, 211, 17, 1, 231, 32],⟨areaIndex (2,4,7),true,(13937/100000)⟩⟩, .regular ⟨.polynomial 44,[239, 25, 9, 209, 18, 207, 174],⟨areaIndex (0,3,8),true,(55817/500000)⟩⟩,
   .regular ⟨.polynomial 40,[5, 20, 19, 213, 8, 206, 201],⟨areaIndex (7,8,9),true,(24861/250000)⟩⟩, .regular ⟨.polynomial 47,[250, 28, 16, 234, 19, 24, 202],⟨areaIndex (1,7,9),true,(49641/500000)⟩⟩,
   .regular ⟨.polynomial 45,[203, 44, 175],⟨areaIndex (0,2,3),false,(890059/1000000)⟩⟩, .regular ⟨.polynomial 41,[3, 241, 213],⟨areaIndex (0,3,4),true,(148817/500000)⟩⟩,
   .regular ⟨.polynomial 14,[28, 229, 5],⟨areaIndex (1,2,4),true,(357811/1000000)⟩⟩, .regular ⟨.polynomial 15,[230, 3, 32],⟨areaIndex (1,4,9),true,(393433/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[19],⟨areaIndex (0,1,4),false,(685337/1000000)⟩⟩, .regular ⟨.polynomial 16,[25],⟨areaIndex (1,3,4),false,(625747/1000000)⟩⟩,
   .support 48 ⟨areaIndex (3,7,9), areaIndex (2,3,9), areaIndex (2,3,7), (1023/1000)⟩ [36, 12] ⟨areaIndex (2,3,7),true,(94311/1000000)⟩, .regular ⟨.polynomial 42,[16],⟨areaIndex (1,2,5),true,(29019/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(29019/200000)⟩, ⟨areaIndex (2,3,7),true,(94311/1000000)⟩, ⟨areaIndex (1,3,4),false,(625747/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(685337/1000000)⟩, ⟨areaIndex (1,4,9),true,(393433/1000000)⟩, ⟨areaIndex (1,2,4),true,(357811/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(148817/500000)⟩, ⟨areaIndex (0,2,3),false,(890059/1000000)⟩, ⟨areaIndex (1,7,9),true,(49641/500000)⟩,
   ⟨areaIndex (7,8,9),true,(24861/250000)⟩, ⟨areaIndex (0,3,8),true,(55817/500000)⟩, ⟨areaIndex (2,4,7),true,(13937/100000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 20,[12],⟨areaIndex (2,4,5),false,(440103/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[4, 235, 249, 32, 260, 212],⟨areaIndex (0,2,8),false,(314849/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[5, 236, 250, 33, 23, 210],⟨areaIndex (0,8,9),false,(625733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,9, true⟩,[6, 237, 251, 34, 216, 209],⟨areaIndex (1,8,9),false,(365539/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[7, 238, 252, 35, 260, 9],⟨areaIndex (2,4,8),true,(14273/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[8, 239, 253, 36, 34, 9],⟨areaIndex (4,8,9),true,(74137/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[13, 7, 258, 25, 251, 28, 224],⟨areaIndex (5,7,8),true,(114699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[5, 230, 37, 26, 13, 19, 227],⟨areaIndex (3,4,7),true,(64347/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[6, 231, 38, 27, 35, 237, 44],⟨areaIndex (3,7,9),true,(66831/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[7, 232, 39, 28, 38, 24, 3],⟨areaIndex (4,7,9),true,(50319/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[45, 226, 40, 258, 37, 229, 1],⟨areaIndex (3,8,9),true,(27079/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[219, 1, 254, 37, 219],⟨areaIndex (0,4,7),false,(585861/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(585861/1000000)⟩, ⟨areaIndex (3,8,9),true,(27079/200000)⟩, ⟨areaIndex (4,7,9),true,(50319/250000)⟩,
   ⟨areaIndex (3,7,9),true,(66831/500000)⟩, ⟨areaIndex (3,4,7),true,(64347/500000)⟩, ⟨areaIndex (5,7,8),true,(114699/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(74137/500000)⟩, ⟨areaIndex (2,4,8),true,(14273/100000)⟩, ⟨areaIndex (1,8,9),false,(365539/500000)⟩,
   ⟨areaIndex (0,8,9),false,(625733/1000000)⟩, ⟨areaIndex (0,2,8),false,(314849/500000)⟩, ⟨areaIndex (2,4,5),false,(440103/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[9, 21, 255, 42, 271, 36, 251],⟨areaIndex (1,2,7),true,(25093/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[15, 5, 248, 249, 252, 242, 28],⟨areaIndex (2,7,9),true,(95027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[10, 23, 22, 247, 271, 259, 34],⟨areaIndex (0,5,7),true,(95213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[14, 232, 37, 10, 274, 43, 272],⟨areaIndex (0,1,8),true,(47269/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[220, 233, 234, 236, 268, 42, 1],⟨areaIndex (0,7,8),true,(128641/1000000)⟩⟩, .regular ⟨.polynomial 43,[233, 26],⟨areaIndex (0,4,9),true,(349647/500000)⟩⟩,
   .regular ⟨.polynomial 21,[2, 266, 252],⟨areaIndex (0,1,4),true,(93769/250000)⟩⟩, .regular ⟨.polynomial 22,[271, 262, 10],⟨areaIndex (0,3,9),true,(159831/500000)⟩⟩,
   .regular ⟨.polynomial 23,[268, 3, 236],⟨areaIndex (0,4,7),true,(314641/1000000)⟩⟩, .regular ⟨.polynomial 24,[8, 256, 32],⟨areaIndex (1,2,4),true,(71567/200000)⟩⟩,
   .regular ⟨.polynomial 25,[9, 255, 245],⟨areaIndex (1,2,8),true,(62293/200000)⟩⟩, .regular ⟨.polynomial 26,[259, 258, 15],⟨areaIndex (1,3,4),true,(157347/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(157347/500000)⟩, ⟨areaIndex (1,2,8),true,(62293/200000)⟩, ⟨areaIndex (1,2,4),true,(71567/200000)⟩,
   ⟨areaIndex (0,4,7),true,(314641/1000000)⟩, ⟨areaIndex (0,3,9),true,(159831/500000)⟩, ⟨areaIndex (0,1,4),true,(93769/250000)⟩,
   ⟨areaIndex (0,4,9),true,(349647/500000)⟩, ⟨areaIndex (0,7,8),true,(128641/1000000)⟩, ⟨areaIndex (0,1,8),true,(47269/250000)⟩,
   ⟨areaIndex (0,5,7),true,(95213/1000000)⟩, ⟨areaIndex (2,7,9),true,(95027/1000000)⟩, ⟨areaIndex (1,2,7),true,(25093/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 28,[249, 247, 17],⟨areaIndex (2,5,8),true,(300699/1000000)⟩⟩, .regular ⟨.polynomial 2,[284, 7, 6, 43, 236],⟨areaIndex (0,1,9),true,(114597/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[283, 8, 0, 276, 29],⟨areaIndex (0,5,9),true,(27611/250000)⟩⟩, .regular ⟨.polynomial 3,[283, 270, 45, 6, 235],⟨areaIndex (0,2,7),true,(26909/250000)⟩⟩,
   .regular ⟨.polynomial 5,[287, 43, 284, 267, 235],⟨areaIndex (0,2,9),true,(95967/1000000)⟩⟩, .regular ⟨.polynomial 31,[7, 258, 268, 41, 215],⟨areaIndex (1,2,3),true,(145161/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[30, 45, 269, 258, 237],⟨areaIndex (2,5,9),true,(103127/1000000)⟩⟩, .regular ⟨.polynomial 33,[43, 0, 260, 259, 215],⟨areaIndex (2,4,9),true,(106651/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[216, 218, 44, 1, 260],⟨areaIndex (2,3,9),false,(37513/125000)⟩⟩, .regular ⟨.polynomial 34,[289, 267, 281, 11, 36],⟨areaIndex (2,4,8),true,(142733/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[262, 253, 2, 255, 219],⟨areaIndex (2,3,4),true,(59899/500000)⟩⟩, .regular ⟨.polynomial 9,[251, 6, 258, 17, 1, 278, 32],⟨areaIndex (2,4,7),true,(13941/100000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(13941/100000)⟩, ⟨areaIndex (2,3,4),true,(59899/500000)⟩, ⟨areaIndex (2,4,8),true,(142733/1000000)⟩,
   ⟨areaIndex (2,3,9),false,(37513/125000)⟩, ⟨areaIndex (2,4,9),true,(106651/1000000)⟩, ⟨areaIndex (2,5,9),true,(103127/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(145161/1000000)⟩, ⟨areaIndex (0,2,9),true,(95967/1000000)⟩, ⟨areaIndex (0,2,7),true,(26909/250000)⟩,
   ⟨areaIndex (0,5,9),true,(27611/250000)⟩, ⟨areaIndex (0,1,9),true,(114597/1000000)⟩, ⟨areaIndex (2,5,8),true,(300699/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 44,[286, 25, 9, 256, 18, 254, 221],⟨areaIndex (0,3,8),true,(111667/1000000)⟩⟩, .regular ⟨.polynomial 40,[5, 20, 19, 260, 8, 253, 248],⟨areaIndex (7,8,9),true,(1554/15625)⟩⟩,
   .regular ⟨.polynomial 47,[297, 28, 16, 281, 19, 24, 249],⟨areaIndex (1,7,9),true,(24853/250000)⟩⟩, .regular ⟨.polynomial 45,[250, 45, 222],⟨areaIndex (0,2,3),false,(889943/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[3, 288, 260],⟨areaIndex (0,3,4),true,(297667/1000000)⟩⟩, .regular ⟨.polynomial 14,[28, 276, 5],⟨areaIndex (1,2,4),true,(2863/8000)⟩⟩,
   .regular ⟨.polynomial 15,[277, 3, 32],⟨areaIndex (1,4,9),true,(49211/125000)⟩⟩, .regular ⟨.polynomial 16,[19],⟨areaIndex (0,1,4),false,(342653/500000)⟩⟩,
   .regular ⟨.polynomial 16,[25],⟨areaIndex (1,3,4),false,(156231/250000)⟩⟩, .support 48 ⟨areaIndex (3,7,9), areaIndex (2,3,9), areaIndex (2,3,7), (1023/1000)⟩ [36, 12] ⟨areaIndex (2,3,7),true,(94451/1000000)⟩,
   .regular ⟨.polynomial 42,[16],⟨areaIndex (1,2,5),true,(145161/1000000)⟩⟩, .regular ⟨.polynomial 20,[12],⟨areaIndex (2,4,5),false,(440101/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(440101/500000)⟩, ⟨areaIndex (1,2,5),true,(145161/1000000)⟩, ⟨areaIndex (2,3,7),true,(94451/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(156231/250000)⟩, ⟨areaIndex (0,1,4),false,(342653/500000)⟩, ⟨areaIndex (1,4,9),true,(49211/125000)⟩,
   ⟨areaIndex (1,2,4),true,(2863/8000)⟩, ⟨areaIndex (0,3,4),true,(297667/1000000)⟩, ⟨areaIndex (0,2,3),false,(889943/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(24853/250000)⟩, ⟨areaIndex (7,8,9),true,(1554/15625)⟩, ⟨areaIndex (0,3,8),true,(111667/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[4, 282, 296, 32, 307, 259],⟨areaIndex (0,2,8),false,(629687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[5, 283, 297, 33, 23, 257],⟨areaIndex (0,8,9),false,(625707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,9, true⟩,[6, 284, 298, 34, 263, 256],⟨areaIndex (1,8,9),false,(731073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[7, 285, 299, 35, 307, 9],⟨areaIndex (2,4,8),true,(28549/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[8, 286, 300, 36, 34, 9],⟨areaIndex (4,8,9),true,(148323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[13, 7, 305, 25, 298, 28, 271],⟨areaIndex (5,7,8),true,(7169/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[5, 277, 37, 26, 13, 19, 274],⟨areaIndex (3,4,7),true,(64351/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[6, 278, 38, 27, 35, 284, 44],⟨areaIndex (3,7,9),true,(133723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[7, 279, 39, 28, 38, 24, 3],⟨areaIndex (4,7,9),true,(201303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[45, 273, 40, 305, 37, 276, 1],⟨areaIndex (3,8,9),true,(33861/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,2, false⟩,[266, 1, 301, 37, 314, 29],⟨areaIndex (0,2,7),true,(107639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[9, 21, 302, 42, 318, 36, 298],⟨areaIndex (1,2,7),true,(12547/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(12547/100000)⟩, ⟨areaIndex (0,2,7),true,(107639/1000000)⟩, ⟨areaIndex (3,8,9),true,(33861/250000)⟩,
   ⟨areaIndex (4,7,9),true,(201303/1000000)⟩, ⟨areaIndex (3,7,9),true,(133723/1000000)⟩, ⟨areaIndex (3,4,7),true,(64351/500000)⟩,
   ⟨areaIndex (5,7,8),true,(7169/62500)⟩, ⟨areaIndex (4,8,9),true,(148323/1000000)⟩, ⟨areaIndex (2,4,8),true,(28549/200000)⟩,
   ⟨areaIndex (1,8,9),false,(731073/1000000)⟩, ⟨areaIndex (0,8,9),false,(625707/1000000)⟩, ⟨areaIndex (0,2,8),false,(629687/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[15, 5, 295, 296, 299, 289, 28],⟨areaIndex (2,7,9),true,(95031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[10, 23, 22, 294, 318, 306, 34],⟨areaIndex (0,5,7),true,(95219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[14, 279, 37, 10, 321, 43, 319],⟨areaIndex (0,1,8),true,(47341/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[267, 280, 281, 283, 315, 42, 1],⟨areaIndex (0,7,8),true,(64323/500000)⟩⟩,
   .regular ⟨.polynomial 43,[280, 26],⟨areaIndex (0,4,9),true,(349653/500000)⟩⟩, .regular ⟨.polynomial 21,[2, 313, 299],⟨areaIndex (0,1,4),true,(93841/250000)⟩⟩,
   .regular ⟨.polynomial 23,[314, 2, 282],⟨areaIndex (0,4,7),true,(157323/500000)⟩⟩, .regular ⟨.polynomial 24,[7, 302, 31],⟨areaIndex (1,2,4),true,(8947/25000)⟩⟩,
   .regular ⟨.polynomial 25,[8, 301, 291],⟨areaIndex (1,2,8),true,(31147/100000)⟩⟩, .regular ⟨.polynomial 26,[305, 304, 14],⟨areaIndex (1,3,4),true,(157351/500000)⟩⟩,
   .regular ⟨.polynomial 28,[295, 293, 16],⟨areaIndex (2,5,8),true,(9397/31250)⟩⟩, .regular ⟨.polynomial 2,[330, 6, 5, 42, 282],⟨areaIndex (0,1,9),true,(114633/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(114633/1000000)⟩, ⟨areaIndex (2,5,8),true,(9397/31250)⟩, ⟨areaIndex (1,3,4),true,(157351/500000)⟩,
   ⟨areaIndex (1,2,8),true,(31147/100000)⟩, ⟨areaIndex (1,2,4),true,(8947/25000)⟩, ⟨areaIndex (0,4,7),true,(157323/500000)⟩,
   ⟨areaIndex (0,1,4),true,(93841/250000)⟩, ⟨areaIndex (0,4,9),true,(349653/500000)⟩, ⟨areaIndex (0,7,8),true,(64323/500000)⟩,
   ⟨areaIndex (0,1,8),true,(47341/250000)⟩, ⟨areaIndex (0,5,7),true,(95219/1000000)⟩, ⟨areaIndex (2,7,9),true,(95031/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 30,[329, 7, 0, 322, 28],⟨areaIndex (0,5,9),true,(13807/125000)⟩⟩, .regular ⟨.polynomial 5,[332, 41, 329, 312, 280],⟨areaIndex (0,2,9),true,(2999/31250)⟩⟩,
   .regular ⟨.polynomial 32,[27, 42, 313, 302, 281],⟨areaIndex (2,5,9),true,(51569/500000)⟩⟩, .regular ⟨.polynomial 33,[40, 0, 304, 303, 259],⟨areaIndex (2,4,9),true,(53327/500000)⟩⟩,
   .regular ⟨.polynomial 34,[332, 310, 324, 8, 32],⟨areaIndex (2,4,8),true,(71373/500000)⟩⟩, .regular ⟨.polynomial 36,[305, 296, 1, 298, 262],⟨areaIndex (2,3,4),true,(119799/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[294, 4, 301, 13, 1, 321, 28],⟨areaIndex (2,4,7),true,(139419/1000000)⟩⟩, .regular ⟨.polynomial 44,[329, 21, 6, 299, 14, 297, 264],⟨areaIndex (0,3,8),true,(4467/40000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 16, 15, 303, 6, 296, 291],⟨areaIndex (7,8,9),true,(99459/1000000)⟩⟩, .regular ⟨.polynomial 47,[340, 24, 13, 324, 15, 20, 292],⟨areaIndex (1,7,9),true,(24863/250000)⟩⟩,
   .regular ⟨.polynomial 41,[2, 330, 302],⟨areaIndex (0,3,4),true,(11907/40000)⟩⟩, .regular ⟨.polynomial 14,[23, 318, 4],⟨areaIndex (1,2,4),true,(357889/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(357889/1000000)⟩, ⟨areaIndex (0,3,4),true,(11907/40000)⟩, ⟨areaIndex (1,7,9),true,(24863/250000)⟩,
   ⟨areaIndex (7,8,9),true,(99459/1000000)⟩, ⟨areaIndex (0,3,8),true,(4467/40000)⟩, ⟨areaIndex (2,4,7),true,(139419/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(119799/1000000)⟩, ⟨areaIndex (2,4,8),true,(71373/500000)⟩, ⟨areaIndex (2,4,9),true,(53327/500000)⟩,
   ⟨areaIndex (2,5,9),true,(51569/500000)⟩, ⟨areaIndex (0,2,9),true,(2999/31250)⟩, ⟨areaIndex (0,5,9),true,(13807/125000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 16,[14],⟨areaIndex (0,1,4),false,(342649/500000)⟩⟩, .regular ⟨.polynomial 20,[7],⟨areaIndex (2,4,5),false,(880201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[1, 320, 334, 23, 345, 297],⟨areaIndex (0,2,8),false,(157421/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[2, 321, 335, 24, 15, 295],⟨areaIndex (0,8,9),false,(625699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,9, true⟩,[3, 322, 336, 25, 301, 294],⟨areaIndex (1,8,9),false,(731071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[4, 323, 337, 26, 345, 5],⟨areaIndex (2,4,8),true,(142749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[3, 313, 26, 31, 7, 12, 310],⟨areaIndex (3,4,7),true,(2011/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[3, 10, 334, 27, 350, 22, 330],⟨areaIndex (1,2,7),true,(3921/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[3, 11, 10, 325, 349, 337, 19],⟨areaIndex (0,5,7),true,(4761/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[7, 310, 22, 3, 352, 27, 350],⟨areaIndex (0,1,8),true,(23683/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[298, 311, 312, 314, 346, 27, 1],⟨areaIndex (0,7,8),true,(128647/1000000)⟩⟩, .regular ⟨.polynomial 43,[311, 14],⟨areaIndex (0,4,9),true,(699309/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(699309/1000000)⟩, ⟨areaIndex (0,7,8),true,(128647/1000000)⟩, ⟨areaIndex (0,1,8),true,(23683/125000)⟩,
   ⟨areaIndex (0,5,7),true,(4761/50000)⟩, ⟨areaIndex (1,2,7),true,(3921/31250)⟩, ⟨areaIndex (3,4,7),true,(2011/15625)⟩,
   ⟨areaIndex (2,4,8),true,(142749/1000000)⟩, ⟨areaIndex (1,8,9),false,(731071/1000000)⟩, ⟨areaIndex (0,8,9),false,(625699/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(157421/250000)⟩, ⟨areaIndex (2,4,5),false,(880201/1000000)⟩, ⟨areaIndex (0,1,4),false,(342649/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 21,[2, 344, 330],⟨areaIndex (0,1,4),true,(46933/125000)⟩⟩, .regular ⟨.polynomial 24,[5, 332, 18],⟨areaIndex (1,2,4),true,(357891/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[334, 333, 7],⟨areaIndex (1,3,4),true,(19669/62500)⟩⟩, .regular ⟨.polynomial 2,[358, 3, 2, 25, 310],⟨areaIndex (0,1,9),true,(28661/250000)⟩⟩,
   .regular ⟨.polynomial 5,[359, 24, 356, 339, 307],⟨areaIndex (0,2,9),true,(95969/1000000)⟩⟩, .regular ⟨.polynomial 31,[3, 330, 340, 23, 287],⟨areaIndex (1,2,3),true,(7259/50000)⟩⟩,
   .regular ⟨.polynomial 9,[318, 1, 325, 6, 12, 345, 14],⟨areaIndex (2,4,7),true,(69711/500000)⟩⟩, .regular ⟨.polynomial 14,[11, 338, 0],⟨areaIndex (1,2,4),true,(178947/500000)⟩⟩,
   .regular ⟨.polynomial 16,[5],⟨areaIndex (0,1,4),false,(42831/62500)⟩⟩, .regular ⟨.polynomial 42,[3],⟨areaIndex (1,2,5),true,(7259/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[1, 340, 354, 12, 6, 314],⟨areaIndex (0,8,9),false,(625697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[2, 341, 355, 13, 363, 3],⟨areaIndex (2,4,8),true,(571/4000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(571/4000)⟩, ⟨areaIndex (0,8,9),false,(625697/1000000)⟩, ⟨areaIndex (1,2,5),true,(7259/50000)⟩,
   ⟨areaIndex (0,1,4),false,(42831/62500)⟩, ⟨areaIndex (1,2,4),true,(178947/500000)⟩, ⟨areaIndex (2,4,7),true,(69711/500000)⟩,
   ⟨areaIndex (1,2,3),true,(7259/50000)⟩, ⟨areaIndex (0,2,9),true,(95969/1000000)⟩, ⟨areaIndex (0,1,9),true,(28661/250000)⟩,
   ⟨areaIndex (1,3,4),true,(19669/62500)⟩, ⟨areaIndex (1,2,4),true,(357891/1000000)⟩, ⟨areaIndex (0,1,4),true,(46933/125000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 32,[2, 32, 347, 336, 315],⟨areaIndex (2,5,9),true,(51571/500000)⟩⟩, .regular ⟨.polynomial 33,[31, 0, 338, 337, 293],⟨areaIndex (2,4,9),true,(21331/200000)⟩⟩,
   .regular ⟨.polynomial 9,[326, 9, 333, 14, 2, 353, 3],⟨areaIndex (2,4,7),true,(139423/1000000)⟩⟩, .regular ⟨.polynomial 40,[1, 16, 15, 334, 10, 327, 322],⟨areaIndex (7,8,9),true,(4973/50000)⟩⟩,
   .regular ⟨.polynomial 14,[20, 347, 1],⟨areaIndex (1,2,4),true,(71579/200000)⟩⟩, .regular ⟨.polynomial 43,[329, 1],⟨areaIndex (0,4,9),true,(69931/100000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(69931/100000)⟩, ⟨areaIndex (1,2,4),true,(71579/200000)⟩, ⟨areaIndex (7,8,9),true,(4973/50000)⟩,
   ⟨areaIndex (2,4,7),true,(139423/1000000)⟩, ⟨areaIndex (2,4,9),true,(21331/200000)⟩, ⟨areaIndex (2,5,9),true,(51571/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(69931/100000)⟩, ⟨areaIndex (1,2,4),true,(71579/200000)⟩,
   ⟨areaIndex (2,4,7),true,(139423/1000000)⟩, ⟨areaIndex (2,4,8),true,(571/4000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state26.contains) = true := by decide +kernel
  intro e he
  exact hb27 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpmmmpStage0
