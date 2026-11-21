module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpmpmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpmpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(837971/1000000)), ((21139/200000),(57397/100000)), ((53829/125000),(881577/1000000)), ((83193/200000),(907/1000)), ((53829/125000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((118821/500000),(763437/1000000)), ((119863/1000000),(667273/1000000)), ((21133/200000),(763429/1000000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(180689/250000))]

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
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) true, Bracket.fact (1,4,7) false,
   Bracket.fact (1,4,8) true, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,4),false,(71171/125000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(898825378733/1000000000000)⟩, ⟨areaIndex (0,1,9),false,(33031734023/40000000000)⟩, ⟨areaIndex (0,1,4),false,(831735745397/1000000000000)⟩,
   ⟨areaIndex (0,1,2),false,(325083307711/500000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (71171/125000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (898825378733/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (33031734023/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (831735745397/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (325083307711/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 2 4 0 3 5 8

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 2 4 0 5 7 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 3 5 0 1 4 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (0,1,4,8)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (0,3,4,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (1,2,4,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (2,5,7,9)

def clause12 : Clause := [(relation12.index facts true).getD []]

def terms13 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation19 : Relation := .fan (0,1,4) 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (0,2,8) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (0,2,9) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (0,4,7) 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .fan (1,2,4) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (1,3,4) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,5,8) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (2,5,9) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (4,5,7) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 0 7 2 3 4 9

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 0 8 2 3 4 9

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 1 3 0 4 7 9

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 1 7 2 3 4 9

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 2 7 3 4 5 9

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 5 7 2 3 4 9

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 5 8 2 3 4 9

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 7 9 0 2 4 5

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 7 9 2 3 4 5

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (0,1,3,7)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (0,4,8,9)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (1,4,7,9)

def clause47 : Clause := [(relation47.index facts true).getD []]

def terms48 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation49 : Relation := .fan (0,4,9) 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (0,1,3) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨0,1,3,5,8⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (0,2,7,9)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .fan (4,5,9) 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (0,2,3,4)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨2,3,4,7,9⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   clause13_holds S hbox hs,
   clause14_holds S hbox hs,
   clause15_holds S hbox hs,
   clause16_holds S hbox hs,
   clause17_holds S hs,
   clause18_holds S hs,
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   clause48_holds S hs,
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 42, 22],⟨areaIndex (0,2,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[56, 24, 50, 38, 6],⟨areaIndex (1,2,5),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 2,[52, 26, 49, 29, 8],⟨areaIndex (2,4,9),true,(54283/500000)⟩⟩, .regular ⟨.polynomial 3,[53, 22, 51, 25, 2],⟨areaIndex (2,4,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[30, 19, 28, 21, 6],⟨areaIndex (3,5,9),true,(56757/500000)⟩⟩, .regular ⟨.polynomial 5,[55, 35, 47, 42, 13],⟨areaIndex (2,4,8),true,(21759/200000)⟩⟩,
   .regular ⟨.polynomial 6,[52, 0, 20, 56, 46, 33, 7],⟨areaIndex (0,3,8),true,(97181/1000000)⟩⟩, .regular ⟨.polynomial 7,[48, 4, 45, 30, 46, 3, 12],⟨areaIndex (5,7,9),true,(19153/200000)⟩⟩,
   .regular ⟨.polynomial 8,[61, 22, 38, 54, 50, 41, 8],⟨areaIndex (0,1,8),true,(125473/1000000)⟩⟩, .regular ⟨.polynomial 9,[0, 51, 39],⟨areaIndex (0,1,4),true,(311473/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 52, 26],⟨areaIndex (0,3,4),true,(283181/1000000)⟩⟩, .regular ⟨.polynomial 11,[47, 42, 7],⟨areaIndex (1,2,4),true,(291223/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(291223/1000000)⟩, ⟨areaIndex (0,3,4),true,(283181/1000000)⟩, ⟨areaIndex (0,1,4),true,(311473/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(125473/1000000)⟩, ⟨areaIndex (5,7,9),true,(19153/200000)⟩, ⟨areaIndex (0,3,8),true,(97181/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(21759/200000)⟩, ⟨areaIndex (3,5,9),true,(56757/500000)⟩, ⟨areaIndex (2,4,7),true,(105223/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(54283/500000)⟩, ⟨areaIndex (1,2,5),true,(25661/250000)⟩, ⟨areaIndex (0,2,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[33, 30, 4],⟨areaIndex (2,5,9),true,(56353/200000)⟩⟩, .regular ⟨.polynomial 13,[2],⟨areaIndex (0,1,3),false,(716819/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[48],⟨areaIndex (0,1,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 15,[38],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 16,[3],⟨areaIndex (4,5,9),false,(143647/200000)⟩⟩, .regular ⟨.polynomial 17,[34],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 18,[41],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[5, 51, 64, 70, 66, 54, 43],⟨areaIndex (2,7,9),true,(117131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[5, 50, 62, 11, 70, 8],⟨areaIndex (2,4,8),true,(127081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[6, 51, 63, 12, 70, 19, 22],⟨areaIndex (2,5,8),false,(628917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[29, 50, 60, 73, 11, 56, 37],⟨areaIndex (3,4,7),true,(27073/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[27, 3, 61, 71, 69, 49, 18],⟨areaIndex (3,5,7),true,(34757/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(34757/250000)⟩, ⟨areaIndex (3,4,7),true,(27073/200000)⟩, ⟨areaIndex (2,5,8),false,(628917/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(127081/1000000)⟩, ⟨areaIndex (2,7,9),true,(117131/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (4,5,9),false,(143647/200000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩,
   ⟨areaIndex (0,1,4),false,(721/1000)⟩, ⟨areaIndex (0,1,3),false,(716819/1000000)⟩, ⟨areaIndex (2,5,9),true,(56353/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[28, 4, 62, 72, 64, 44, 34],⟨areaIndex (5,7,8),true,(4717/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[7, 1, 46, 50, 80, 79, 77],⟨areaIndex (0,1,7),true,(116991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[27, 39, 46, 5, 81, 16, 78],⟨areaIndex (0,1,8),true,(162141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[28, 40, 47, 6, 51, 42, 22],⟨areaIndex (3,8,9),true,(95957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 3, 47, 49, 51, 7],⟨areaIndex (2,4,7),true,(24283/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[7, 4, 48, 50, 53, 24, 1],⟨areaIndex (3,7,9),true,(9647/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[30, 43, 44, 46, 75, 73, 71],⟨areaIndex (0,7,8),true,(61309/500000)⟩⟩, .regular ⟨.polynomial 19,[4, 73, 61],⟨areaIndex (0,1,4),true,(348141/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[80, 1, 51],⟨areaIndex (0,2,8),true,(154309/500000)⟩⟩, .regular ⟨.polynomial 21,[81, 71, 13],⟨areaIndex (0,2,9),true,(303131/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[76, 3, 46],⟨areaIndex (0,4,7),true,(154309/500000)⟩⟩, .regular ⟨.polynomial 23,[71, 66, 6],⟨areaIndex (1,2,4),true,(61483/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(61483/200000)⟩, ⟨areaIndex (0,4,7),true,(154309/500000)⟩, ⟨areaIndex (0,2,9),true,(303131/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(154309/500000)⟩, ⟨areaIndex (0,1,4),true,(348141/1000000)⟩, ⟨areaIndex (0,7,8),true,(61309/500000)⟩,
   ⟨areaIndex (3,7,9),true,(9647/100000)⟩, ⟨areaIndex (2,4,7),true,(24283/200000)⟩, ⟨areaIndex (3,8,9),true,(95957/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(162141/1000000)⟩, ⟨areaIndex (0,1,7),true,(116991/1000000)⟩, ⟨areaIndex (5,7,8),true,(4717/40000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 24,[68, 67, 13],⟨areaIndex (1,3,4),true,(64273/200000)⟩⟩, .regular ⟨.polynomial 25,[58, 56, 12],⟨areaIndex (2,5,8),true,(12157/40000)⟩⟩,
   .regular ⟨.polynomial 26,[59, 18, 30],⟨areaIndex (2,5,9),true,(38237/125000)⟩⟩, .regular ⟨.polynomial 27,[52, 51, 14],⟨areaIndex (4,5,7),true,(12157/40000)⟩⟩,
   .regular ⟨.polynomial 28,[95, 84, 92, 90, 25],⟨areaIndex (0,2,5),true,(101513/1000000)⟩⟩, .regular ⟨.polynomial 29,[46, 23, 0, 68, 64],⟨areaIndex (0,2,3),false,(898553/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 66, 77, 69, 26],⟨areaIndex (1,2,3),true,(129421/1000000)⟩⟩, .regular ⟨.polynomial 31,[70, 4, 67, 66, 25],⟨areaIndex (2,4,9),true,(1747/12500)⟩⟩,
   .regular ⟨.polynomial 32,[1, 59, 7, 68, 25],⟨areaIndex (1,3,9),true,(137003/1000000)⟩⟩, .regular ⟨.polynomial 4,[71, 60, 69, 62, 26],⟨areaIndex (3,5,9),true,(105607/500000)⟩⟩,
   .regular ⟨.polynomial 5,[96, 76, 88, 10, 31],⟨areaIndex (2,4,8),true,(12917/100000)⟩⟩, .regular ⟨.polynomial 33,[97, 62, 36, 3, 28],⟨areaIndex (0,4,9),true,(340259/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(340259/1000000)⟩, ⟨areaIndex (2,4,8),true,(12917/100000)⟩, ⟨areaIndex (3,5,9),true,(105607/500000)⟩,
   ⟨areaIndex (1,3,9),true,(137003/1000000)⟩, ⟨areaIndex (2,4,9),true,(1747/12500)⟩, ⟨areaIndex (1,2,3),true,(129421/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(898553/1000000)⟩, ⟨areaIndex (0,2,5),true,(101513/1000000)⟩, ⟨areaIndex (4,5,7),true,(12157/40000)⟩,
   ⟨areaIndex (2,5,9),true,(38237/125000)⟩, ⟨areaIndex (2,5,8),true,(12157/40000)⟩, ⟨areaIndex (1,3,4),true,(64273/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 34,[71, 63, 4, 65, 31],⟨areaIndex (2,3,4),true,(18019/125000)⟩⟩, .regular ⟨.polynomial 35,[15, 64, 1, 73, 33],⟨areaIndex (0,3,9),true,(9777/50000)⟩⟩,
   .regular ⟨.polynomial 36,[1, 88, 65, 98, 74, 15, 34],⟨areaIndex (0,3,7),true,(165871/1000000)⟩⟩, .regular ⟨.polynomial 37,[66, 18, 7, 44, 75, 93, 32],⟨areaIndex (0,8,9),true,(83223/500000)⟩⟩,
   .regular ⟨.polynomial 38,[17, 7, 90, 15, 4, 84, 38],⟨areaIndex (4,7,9),true,(18103/125000)⟩⟩, .regular ⟨.polynomial 39,[68, 89, 9, 85, 77, 84, 34],⟨areaIndex (1,7,9),true,(19801/200000)⟩⟩,
   .regular ⟨.polynomial 6,[100, 7, 68, 104, 94, 5, 55],⟨areaIndex (0,3,8),true,(20409/200000)⟩⟩, .regular ⟨.polynomial 7,[96, 11, 93, 78, 94, 26, 60],⟨areaIndex (5,7,9),true,(25191/250000)⟩⟩,
   .regular ⟨.polynomial 40,[73, 36, 10, 27, 71, 77, 39],⟨areaIndex (2,3,7),true,(46623/500000)⟩⟩, .regular ⟨.polynomial 41,[8, 1, 72, 78, 81, 17, 41],⟨areaIndex (3,5,7),true,(84051/500000)⟩⟩,
   .regular ⟨.polynomial 42,[73, 20, 14, 72, 82, 71, 39],⟨areaIndex (5,8,9),true,(16311/100000)⟩⟩, .regular ⟨.polynomial 43,[82, 97, 103, 39, 18, 6, 64],⟨areaIndex (5,7,9),true,(25561/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(25561/250000)⟩, ⟨areaIndex (5,8,9),true,(16311/100000)⟩, ⟨areaIndex (3,5,7),true,(84051/500000)⟩,
   ⟨areaIndex (2,3,7),true,(46623/500000)⟩, ⟨areaIndex (5,7,9),true,(25191/250000)⟩, ⟨areaIndex (0,3,8),true,(20409/200000)⟩,
   ⟨areaIndex (1,7,9),true,(19801/200000)⟩, ⟨areaIndex (4,7,9),true,(18103/125000)⟩, ⟨areaIndex (0,8,9),true,(83223/500000)⟩,
   ⟨areaIndex (0,3,7),true,(165871/1000000)⟩, ⟨areaIndex (0,3,9),true,(9777/50000)⟩, ⟨areaIndex (2,3,4),true,(18019/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 44,[11, 0, 77, 40, 83, 30, 42],⟨areaIndex (4,7,9),true,(4957/31250)⟩⟩, .regular ⟨.polynomial 45,[35, 10, 93],⟨areaIndex (0,1,3),true,(187931/500000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 104, 78],⟨areaIndex (0,3,4),true,(57609/200000)⟩⟩, .regular ⟨.polynomial 46,[105, 11, 74],⟨areaIndex (0,4,9),true,(176223/500000)⟩⟩,
   .regular ⟨.polynomial 47,[95, 10, 3],⟨areaIndex (1,4,9),true,(350629/1000000)⟩⟩, .regular ⟨.polynomial 12,[86, 45, 5],⟨areaIndex (2,5,9),true,(2499/8000)⟩⟩,
   .regular ⟨.polynomial 13,[3],⟨areaIndex (0,1,3),false,(142391/200000)⟩⟩, .regular ⟨.polynomial 14,[30],⟨areaIndex (0,1,4),false,(135727/200000)⟩⟩,
   .regular ⟨.polynomial 16,[2],⟨areaIndex (4,5,9),false,(5501/8000)⟩⟩, .regular ⟨.polynomial 48,[26],⟨areaIndex (1,2,5),true,(129421/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[21],⟨areaIndex (2,4,5),false,(106981/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[4, 103, 20, 45, 37, 106, 95],⟨areaIndex (2,7,9),true,(1882/15625)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(1882/15625)⟩, ⟨areaIndex (2,4,5),false,(106981/125000)⟩, ⟨areaIndex (1,2,5),true,(129421/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(5501/8000)⟩, ⟨areaIndex (0,1,4),false,(135727/200000)⟩, ⟨areaIndex (0,1,3),false,(142391/200000)⟩,
   ⟨areaIndex (2,5,9),true,(2499/8000)⟩, ⟨areaIndex (1,4,9),true,(350629/1000000)⟩, ⟨areaIndex (0,4,9),true,(176223/500000)⟩,
   ⟨areaIndex (0,3,4),true,(57609/200000)⟩, ⟨areaIndex (0,1,3),true,(187931/500000)⟩, ⟨areaIndex (4,7,9),true,(4957/31250)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[4, 102, 114, 45, 81, 75],⟨areaIndex (1,2,8),false,(81541/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[5, 103, 115, 46, 123, 37],⟨areaIndex (2,4,8),true,(137233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[6, 104, 116, 47, 33, 4, 3],⟨areaIndex (2,5,8),false,(589631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[7, 105, 117, 48, 25, 30, 90],⟨areaIndex (3,8,9),true,(56541/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[8, 106, 118, 49, 12, 11],⟨areaIndex (4,8,9),true,(96349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[84, 23, 115, 51, 14, 40, 92],⟨areaIndex (3,4,7),true,(71051/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[36, 21, 27, 126, 118, 40, 92],⟨areaIndex (5,7,8),true,(4123/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,0,5, true⟩,[6, 98, 108, 115, 131, 38, 119],⟨areaIndex (0,5,7),true,(94213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[62, 22, 101, 23, 135, 18, 132],⟨areaIndex (0,1,7),true,(25897/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[10, 94, 43, 7, 136, 49, 133],⟨areaIndex (0,1,8),true,(45901/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 3, 101, 103, 105, 8],⟨areaIndex (2,4,7),true,(65553/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 4, 102, 104, 107, 37, 7],⟨areaIndex (3,7,9),true,(28703/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(28703/250000)⟩, ⟨areaIndex (2,4,7),true,(65553/500000)⟩, ⟨areaIndex (0,1,8),true,(45901/250000)⟩,
   ⟨areaIndex (0,1,7),true,(25897/200000)⟩, ⟨areaIndex (0,5,7),true,(94213/1000000)⟩, ⟨areaIndex (5,7,8),true,(4123/31250)⟩,
   ⟨areaIndex (3,4,7),true,(71051/500000)⟩, ⟨areaIndex (4,8,9),true,(96349/1000000)⟩, ⟨areaIndex (3,8,9),true,(56541/500000)⟩,
   ⟨areaIndex (2,5,8),false,(589631/1000000)⟩, ⟨areaIndex (2,4,8),true,(137233/1000000)⟩, ⟨areaIndex (1,2,8),false,(81541/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[15, 25, 7, 97, 49, 4, 122],⟨areaIndex (0,7,8),true,(36079/250000)⟩⟩, .regular ⟨.polynomial 19,[3, 127, 115],⟨areaIndex (0,1,4),true,(92401/250000)⟩⟩,
   .regular ⟨.polynomial 20,[134, 1, 105],⟨areaIndex (0,2,8),true,(82579/250000)⟩⟩, .regular ⟨.polynomial 21,[135, 125, 15],⟨areaIndex (0,2,9),true,(19153/62500)⟩⟩,
   .regular ⟨.polynomial 22,[130, 3, 100],⟨areaIndex (0,4,7),true,(82579/250000)⟩⟩, .regular ⟨.polynomial 49,[131, 37, 12],⟨areaIndex (0,4,9),true,(71159/200000)⟩⟩,
   .regular ⟨.polynomial 23,[126, 121, 7],⟨areaIndex (1,2,4),true,(158553/500000)⟩⟩, .regular ⟨.polynomial 24,[123, 122, 13],⟨areaIndex (1,3,4),true,(164051/500000)⟩⟩,
   .regular ⟨.polynomial 25,[113, 111, 13],⟨areaIndex (2,5,8),true,(19871/62500)⟩⟩, .regular ⟨.polynomial 26,[114, 21, 33],⟨areaIndex (2,5,9),true,(78923/250000)⟩⟩,
   .regular ⟨.polynomial 27,[107, 106, 15],⟨areaIndex (4,5,7),true,(19871/62500)⟩⟩, .regular ⟨.polynomial 28,[150, 139, 147, 145, 27],⟨areaIndex (0,2,5),true,(2157/20000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(2157/20000)⟩, ⟨areaIndex (4,5,7),true,(19871/62500)⟩, ⟨areaIndex (2,5,9),true,(78923/250000)⟩,
   ⟨areaIndex (2,5,8),true,(19871/62500)⟩, ⟨areaIndex (1,3,4),true,(164051/500000)⟩, ⟨areaIndex (1,2,4),true,(158553/500000)⟩,
   ⟨areaIndex (0,4,9),true,(71159/200000)⟩, ⟨areaIndex (0,4,7),true,(82579/250000)⟩, ⟨areaIndex (0,2,9),true,(19153/62500)⟩,
   ⟨areaIndex (0,2,8),true,(82579/250000)⟩, ⟨areaIndex (0,1,4),true,(92401/250000)⟩, ⟨areaIndex (0,7,8),true,(36079/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 29,[101, 78, 0, 47, 119],⟨areaIndex (0,2,3),false,(893473/1000000)⟩⟩, .regular ⟨.polynomial 30,[6, 121, 132, 48, 81],⟨areaIndex (1,2,3),true,(70093/500000)⟩⟩,
   .regular ⟨.polynomial 31,[49, 4, 122, 121, 80],⟨areaIndex (2,4,9),true,(76317/500000)⟩⟩, .regular ⟨.polynomial 32,[1, 114, 7, 123, 80],⟨areaIndex (1,3,9),true,(71161/500000)⟩⟩,
   .regular ⟨.polynomial 5,[150, 130, 142, 9, 32],⟨areaIndex (2,4,8),true,(138561/1000000)⟩⟩, .regular ⟨.polynomial 50,[143, 36, 11, 131, 33],⟨areaIndex (4,8,9),true,(12101/125000)⟩⟩,
   .regular ⟨.polynomial 34,[125, 117, 3, 119, 33],⟨areaIndex (2,3,4),true,(9737/62500)⟩⟩, .regular ⟨.polynomial 35,[15, 118, 13, 127, 87],⟨areaIndex (0,3,9),true,(201269/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[1, 142, 119, 152, 128, 15, 88],⟨areaIndex (0,3,7),true,(176003/1000000)⟩⟩, .regular ⟨.polynomial 37,[120, 18, 6, 50, 129, 147, 86],⟨areaIndex (0,8,9),true,(35911/200000)⟩⟩,
   .regular ⟨.polynomial 39,[121, 142, 7, 138, 130, 137, 87],⟨areaIndex (1,7,9),true,(51459/500000)⟩⟩, .regular ⟨.polynomial 6,[153, 6, 121, 157, 147, 4, 36],⟨areaIndex (0,3,8),true,(53699/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(53699/500000)⟩, ⟨areaIndex (1,7,9),true,(51459/500000)⟩, ⟨areaIndex (0,8,9),true,(35911/200000)⟩,
   ⟨areaIndex (0,3,7),true,(176003/1000000)⟩, ⟨areaIndex (0,3,9),true,(201269/1000000)⟩, ⟨areaIndex (2,3,4),true,(9737/62500)⟩,
   ⟨areaIndex (4,8,9),true,(12101/125000)⟩, ⟨areaIndex (2,4,8),true,(138561/1000000)⟩, ⟨areaIndex (1,3,9),true,(71161/500000)⟩,
   ⟨areaIndex (2,4,9),true,(76317/500000)⟩, ⟨areaIndex (1,2,3),true,(70093/500000)⟩, ⟨areaIndex (0,2,3),false,(893473/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 7,[28, 9, 146, 131, 147, 25, 113],⟨areaIndex (5,7,9),true,(51677/500000)⟩⟩, .regular ⟨.polynomial 40,[126, 37, 63, 26, 124, 130, 40],⟨areaIndex (2,3,7),true,(2543/25000)⟩⟩,
   .regular ⟨.polynomial 41,[7, 1, 125, 131, 134, 15, 94],⟨areaIndex (3,5,7),true,(22189/125000)⟩⟩, .regular ⟨.polynomial 42,[126, 18, 12, 125, 135, 124, 92],⟨areaIndex (5,8,9),true,(171281/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[135, 150, 156, 40, 16, 51, 117],⟨areaIndex (5,7,9),true,(26331/250000)⟩⟩, .regular ⟨.polynomial 44,[10, 0, 130, 41, 136, 29, 95],⟨areaIndex (4,7,9),true,(179879/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[33, 9, 146],⟨areaIndex (0,1,3),true,(49811/125000)⟩⟩, .regular ⟨.polynomial 10,[7, 157, 131],⟨areaIndex (0,3,4),true,(146699/500000)⟩⟩,
   .regular ⟨.polynomial 46,[158, 10, 14],⟨areaIndex (0,4,9),true,(369363/1000000)⟩⟩, .regular ⟨.polynomial 47,[148, 10, 3],⟨areaIndex (1,4,9),true,(375797/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[139, 46, 5],⟨areaIndex (2,5,9),true,(79693/250000)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (0,1,3),false,(353301/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(353301/500000)⟩, ⟨areaIndex (2,5,9),true,(79693/250000)⟩, ⟨areaIndex (1,4,9),true,(375797/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(369363/1000000)⟩, ⟨areaIndex (0,3,4),true,(146699/500000)⟩, ⟨areaIndex (0,1,3),true,(49811/125000)⟩,
   ⟨areaIndex (4,7,9),true,(179879/1000000)⟩, ⟨areaIndex (5,7,9),true,(26331/250000)⟩, ⟨areaIndex (5,8,9),true,(171281/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(22189/125000)⟩, ⟨areaIndex (2,3,7),true,(2543/25000)⟩, ⟨areaIndex (5,7,9),true,(51677/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 14,[28],⟨areaIndex (0,1,4),false,(335949/500000)⟩⟩, .regular ⟨.polynomial 16,[2],⟨areaIndex (4,5,9),false,(170307/250000)⟩⟩,
   .regular ⟨.polynomial 48,[24],⟨areaIndex (1,2,5),true,(70093/500000)⟩⟩, .regular ⟨.polynomial 18,[20],⟨areaIndex (2,4,5),false,(52763/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[4, 156, 19, 43, 36, 159, 148],⟨areaIndex (2,7,9),true,(121093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[4, 155, 167, 43, 4],⟨areaIndex (0,1,8),false,(242949/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[5, 156, 168, 44, 135, 129],⟨areaIndex (1,2,8),false,(651089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[6, 157, 169, 45, 177, 36],⟨areaIndex (2,4,8),true,(139951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[7, 158, 170, 46, 32, 5, 4],⟨areaIndex (2,5,8),false,(576177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[8, 159, 171, 47, 25, 29, 144],⟨areaIndex (3,8,9),true,(28703/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[9, 160, 172, 48, 13, 12],⟨areaIndex (4,8,9),true,(5157/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[138, 24, 169, 50, 15, 39, 146],⟨areaIndex (3,4,7),true,(36113/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(36113/250000)⟩, ⟨areaIndex (4,8,9),true,(5157/50000)⟩, ⟨areaIndex (3,8,9),true,(28703/250000)⟩,
   ⟨areaIndex (2,5,8),false,(576177/1000000)⟩, ⟨areaIndex (2,4,8),true,(139951/1000000)⟩, ⟨areaIndex (1,2,8),false,(651089/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(242949/500000)⟩, ⟨areaIndex (2,7,9),true,(121093/1000000)⟩, ⟨areaIndex (2,4,5),false,(52763/62500)⟩,
   ⟨areaIndex (1,2,5),true,(70093/500000)⟩, ⟨areaIndex (4,5,9),false,(170307/250000)⟩, ⟨areaIndex (0,1,4),false,(335949/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[35, 22, 27, 180, 172, 39, 146],⟨areaIndex (5,7,8),true,(137309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,0,5, true⟩,[6, 152, 162, 169, 185, 37, 173],⟨areaIndex (0,5,7),true,(95121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[116, 23, 155, 24, 189, 19, 186],⟨areaIndex (0,1,7),true,(33101/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[11, 40, 156, 52, 185, 39],⟨areaIndex (0,2,7),true,(93201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[12, 149, 43, 8, 191, 50, 188],⟨areaIndex (0,1,8),true,(197171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 4, 156, 158, 160, 9],⟨areaIndex (2,4,7),true,(67303/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 5, 157, 159, 162, 92, 8],⟨areaIndex (3,7,9),true,(115601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[17, 27, 8, 152, 50, 5, 177],⟨areaIndex (0,7,8),true,(152989/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[5, 35, 172],⟨areaIndex (0,1,3),true,(401407/1000000)⟩⟩, .regular ⟨.polynomial 19,[4, 183, 171],⟨areaIndex (0,1,4),true,(383171/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 2, 161],⟨areaIndex (0,2,8),true,(33919/100000)⟩⟩, .regular ⟨.polynomial 21,[7, 181, 18],⟨areaIndex (0,2,9),true,(153647/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(153647/500000)⟩, ⟨areaIndex (0,2,8),true,(33919/100000)⟩, ⟨areaIndex (0,1,4),true,(383171/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(401407/1000000)⟩, ⟨areaIndex (0,7,8),true,(152989/1000000)⟩, ⟨areaIndex (3,7,9),true,(115601/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(67303/500000)⟩, ⟨areaIndex (0,1,8),true,(197171/1000000)⟩, ⟨areaIndex (0,2,7),true,(93201/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(33101/250000)⟩, ⟨areaIndex (0,5,7),true,(95121/1000000)⟩, ⟨areaIndex (5,7,8),true,(137309/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 22,[186, 4, 156],⟨areaIndex (0,4,7),true,(338989/1000000)⟩⟩, .regular ⟨.polynomial 49,[187, 39, 14],⟨areaIndex (0,4,9),true,(75139/200000)⟩⟩,
   .regular ⟨.polynomial 23,[182, 177, 8],⟨areaIndex (1,2,4),true,(160303/500000)⟩⟩, .regular ⟨.polynomial 24,[179, 178, 15],⟨areaIndex (1,3,4),true,(82613/250000)⟩⟩,
   .regular ⟨.polynomial 25,[169, 167, 15],⟨areaIndex (2,5,8),true,(323309/1000000)⟩⟩, .regular ⟨.polynomial 26,[170, 24, 36],⟨areaIndex (2,5,9),true,(319417/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[163, 162, 17],⟨areaIndex (4,5,7),true,(323309/1000000)⟩⟩, .regular ⟨.polynomial 28,[206, 195, 203, 201, 30],⟨areaIndex (0,2,5),true,(108931/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[11, 192, 204, 44, 26],⟨areaIndex (0,3,5),true,(12173/125000)⟩⟩, .regular ⟨.polynomial 29,[158, 135, 1, 50, 176],⟨areaIndex (0,2,3),false,(445711/500000)⟩⟩,
   .regular ⟨.polynomial 53,[204, 175, 2, 16, 30],⟨areaIndex (0,2,7),true,(93821/1000000)⟩⟩, .regular ⟨.polynomial 30,[8, 179, 190, 52, 139],⟨areaIndex (1,2,3),true,(144787/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(144787/1000000)⟩, ⟨areaIndex (0,2,7),true,(93821/1000000)⟩, ⟨areaIndex (0,2,3),false,(445711/500000)⟩,
   ⟨areaIndex (0,3,5),true,(12173/125000)⟩, ⟨areaIndex (0,2,5),true,(108931/1000000)⟩, ⟨areaIndex (4,5,7),true,(323309/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(319417/1000000)⟩, ⟨areaIndex (2,5,8),true,(323309/1000000)⟩, ⟨areaIndex (1,3,4),true,(82613/250000)⟩,
   ⟨areaIndex (1,2,4),true,(160303/500000)⟩, ⟨areaIndex (0,4,9),true,(75139/200000)⟩, ⟨areaIndex (0,4,7),true,(338989/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 31,[53, 6, 180, 179, 138],⟨areaIndex (2,4,9),true,(19817/125000)⟩⟩, .regular ⟨.polynomial 32,[1, 172, 9, 181, 138],⟨areaIndex (1,3,9),true,(28887/200000)⟩⟩,
   .regular ⟨.polynomial 5,[208, 188, 200, 11, 37],⟨areaIndex (2,4,8),true,(28087/200000)⟩⟩, .regular ⟨.polynomial 50,[201, 41, 13, 189, 38],⟨areaIndex (4,8,9),true,(6501/62500)⟩⟩,
   .regular ⟨.polynomial 34,[183, 175, 3, 177, 38],⟨areaIndex (2,3,4),true,(19959/125000)⟩⟩, .regular ⟨.polynomial 35,[17, 176, 15, 185, 145],⟨areaIndex (0,3,9),true,(8303/40000)⟩⟩,
   .regular ⟨.polynomial 36,[1, 200, 177, 7, 186, 17, 146],⟨areaIndex (0,3,7),true,(45017/250000)⟩⟩, .regular ⟨.polynomial 37,[178, 20, 6, 55, 187, 205, 144],⟨areaIndex (0,8,9),true,(186993/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[179, 200, 7, 196, 188, 195, 145],⟨areaIndex (1,7,9),true,(104711/1000000)⟩⟩, .regular ⟨.polynomial 6,[12, 6, 179, 215, 205, 4, 41],⟨areaIndex (0,3,8),true,(55121/500000)⟩⟩,
   .regular ⟨.polynomial 40,[183, 41, 120, 28, 181, 187, 44],⟨areaIndex (2,3,7),true,(13003/125000)⟩⟩, .regular ⟨.polynomial 41,[6, 54, 182, 188, 191, 16, 151],⟨areaIndex (3,5,7),true,(181483/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(181483/1000000)⟩, ⟨areaIndex (2,3,7),true,(13003/125000)⟩, ⟨areaIndex (0,3,8),true,(55121/500000)⟩,
   ⟨areaIndex (1,7,9),true,(104711/1000000)⟩, ⟨areaIndex (0,8,9),true,(186993/1000000)⟩, ⟨areaIndex (0,3,7),true,(45017/250000)⟩,
   ⟨areaIndex (0,3,9),true,(8303/40000)⟩, ⟨areaIndex (2,3,4),true,(19959/125000)⟩, ⟨areaIndex (4,8,9),true,(6501/62500)⟩,
   ⟨areaIndex (2,4,8),true,(28087/200000)⟩, ⟨areaIndex (1,3,9),true,(28887/200000)⟩, ⟨areaIndex (2,4,9),true,(19817/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 42,[183, 19, 11, 182, 192, 181, 149],⟨areaIndex (5,8,9),true,(174707/1000000)⟩⟩, .regular ⟨.polynomial 43,[192, 207, 213, 44, 17, 55, 174],⟨areaIndex (5,7,9),true,(27053/250000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 0, 187, 45, 193, 31, 152],⟨areaIndex (4,7,9),true,(91047/500000)⟩⟩, .regular ⟨.polynomial 45,[36, 8, 203],⟨areaIndex (0,1,3),true,(12671/31250)⟩⟩,
   .regular ⟨.polynomial 54,[17, 210, 47],⟨areaIndex (0,2,9),true,(153957/500000)⟩⟩, .regular ⟨.polynomial 10,[7, 215, 189],⟨areaIndex (0,3,4),true,(148121/500000)⟩⟩,
   .regular ⟨.polynomial 46,[216, 10, 14],⟨areaIndex (0,4,9),true,(384009/1000000)⟩⟩, .regular ⟨.polynomial 47,[206, 10, 4],⟨areaIndex (1,4,9),true,(75961/200000)⟩⟩,
   .regular ⟨.polynomial 12,[197, 51, 6],⟨areaIndex (2,5,9),true,(64461/200000)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (0,1,3),false,(351879/500000)⟩⟩,
   .regular ⟨.polynomial 14,[30],⟨areaIndex (0,1,4),false,(167387/250000)⟩⟩, .regular ⟨.polynomial 16,[2],⟨areaIndex (4,5,9),false,(135539/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(135539/200000)⟩, ⟨areaIndex (0,1,4),false,(167387/250000)⟩, ⟨areaIndex (0,1,3),false,(351879/500000)⟩,
   ⟨areaIndex (2,5,9),true,(64461/200000)⟩, ⟨areaIndex (1,4,9),true,(75961/200000)⟩, ⟨areaIndex (0,4,9),true,(384009/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(148121/500000)⟩, ⟨areaIndex (0,2,9),true,(153957/500000)⟩, ⟨areaIndex (0,1,3),true,(12671/31250)⟩,
   ⟨areaIndex (4,7,9),true,(91047/500000)⟩, ⟨areaIndex (5,7,9),true,(27053/250000)⟩, ⟨areaIndex (5,8,9),true,(174707/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 48,[24],⟨areaIndex (1,2,5),true,(144787/1000000)⟩⟩, .regular ⟨.polynomial 18,[20],⟨areaIndex (2,4,5),false,(105041/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[4, 214, 19, 47, 9, 217, 206],⟨areaIndex (2,7,9),true,(607/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[4, 213, 225, 46, 4],⟨areaIndex (0,1,8),false,(120887/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[5, 214, 226, 47, 193, 187],⟨areaIndex (1,2,8),false,(650651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[6, 215, 227, 48, 235, 38],⟨areaIndex (2,4,8),true,(2202/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[7, 216, 228, 49, 34, 5, 4],⟨areaIndex (2,5,8),false,(114329/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[8, 217, 229, 50, 25, 29, 202],⟨areaIndex (3,8,9),true,(58029/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[9, 218, 230, 51, 13, 12],⟨areaIndex (4,8,9),true,(106093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[196, 24, 227, 54, 15, 41, 204],⟨areaIndex (3,4,7),true,(18189/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[36, 23, 27, 35, 230, 41, 204],⟨areaIndex (5,7,8),true,(69761/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,0,5, true⟩,[6, 210, 220, 227, 243, 39, 231],⟨areaIndex (0,5,7),true,(95277/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(95277/1000000)⟩, ⟨areaIndex (5,7,8),true,(69761/500000)⟩, ⟨areaIndex (3,4,7),true,(18189/125000)⟩,
   ⟨areaIndex (4,8,9),true,(106093/1000000)⟩, ⟨areaIndex (3,8,9),true,(58029/500000)⟩, ⟨areaIndex (2,5,8),false,(114329/200000)⟩,
   ⟨areaIndex (2,4,8),true,(2202/15625)⟩, ⟨areaIndex (1,2,8),false,(650651/1000000)⟩, ⟨areaIndex (0,1,8),false,(120887/250000)⟩,
   ⟨areaIndex (2,7,9),true,(607/5000)⟩, ⟨areaIndex (2,4,5),false,(105041/125000)⟩, ⟨areaIndex (1,2,5),true,(144787/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[174, 24, 213, 25, 247, 20, 244],⟨areaIndex (0,1,7),true,(16663/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[11, 42, 214, 55, 243, 41],⟨areaIndex (0,2,7),true,(47127/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[12, 207, 45, 8, 249, 52, 246],⟨areaIndex (0,1,8),true,(1279/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 4, 214, 216, 218, 9],⟨areaIndex (2,4,7),true,(135833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 5, 215, 217, 220, 150, 8],⟨areaIndex (3,7,9),true,(115983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[17, 28, 8, 210, 52, 5, 235],⟨areaIndex (0,7,8),true,(156771/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[5, 35, 230],⟨areaIndex (0,1,3),true,(101593/250000)⟩⟩, .regular ⟨.polynomial 19,[4, 241, 229],⟨areaIndex (0,1,4),true,(4883/12500)⟩⟩,
   .regular ⟨.polynomial 20,[6, 2, 219],⟨areaIndex (0,2,8),true,(13761/40000)⟩⟩, .regular ⟨.polynomial 21,[7, 239, 18],⟨areaIndex (0,2,9),true,(154327/500000)⟩⟩,
   .regular ⟨.polynomial 22,[244, 4, 214],⟨areaIndex (0,4,7),true,(342771/1000000)⟩⟩, .regular ⟨.polynomial 49,[245, 39, 14],⟨areaIndex (0,4,9),true,(193043/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(193043/500000)⟩, ⟨areaIndex (0,4,7),true,(342771/1000000)⟩, ⟨areaIndex (0,2,9),true,(154327/500000)⟩,
   ⟨areaIndex (0,2,8),true,(13761/40000)⟩, ⟨areaIndex (0,1,4),true,(4883/12500)⟩, ⟨areaIndex (0,1,3),true,(101593/250000)⟩,
   ⟨areaIndex (0,7,8),true,(156771/1000000)⟩, ⟨areaIndex (3,7,9),true,(115983/1000000)⟩, ⟨areaIndex (2,4,7),true,(135833/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(1279/6250)⟩, ⟨areaIndex (0,2,7),true,(47127/500000)⟩, ⟨areaIndex (0,1,7),true,(16663/125000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 23,[240, 235, 8],⟨areaIndex (1,2,4),true,(321833/1000000)⟩⟩, .regular ⟨.polynomial 24,[237, 236, 15],⟨areaIndex (1,3,4),true,(41439/125000)⟩⟩,
   .regular ⟨.polynomial 25,[227, 225, 15],⟨areaIndex (2,5,8),true,(162761/500000)⟩⟩, .regular ⟨.polynomial 26,[228, 24, 37],⟨areaIndex (2,5,9),true,(80653/250000)⟩⟩,
   .regular ⟨.polynomial 27,[221, 220, 17],⟨areaIndex (4,5,7),true,(162761/500000)⟩⟩, .regular ⟨.polynomial 55,[222, 20, 40],⟨areaIndex (4,5,9),true,(1869/5000)⟩⟩,
   .regular ⟨.polynomial 28,[265, 254, 262, 260, 31],⟨areaIndex (0,2,5),true,(54657/500000)⟩⟩, .regular ⟨.polynomial 52,[12, 251, 263, 45, 27],⟨areaIndex (0,3,5),true,(99359/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[217, 194, 1, 51, 235],⟨areaIndex (0,2,3),false,(35629/40000)⟩⟩, .regular ⟨.polynomial 53,[263, 234, 2, 17, 31],⟨areaIndex (0,2,7),true,(3779/40000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 238, 249, 53, 198],⟨areaIndex (1,2,3),true,(146339/1000000)⟩⟩, .regular ⟨.polynomial 31,[54, 7, 239, 238, 197],⟨areaIndex (2,4,9),true,(80481/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(80481/500000)⟩, ⟨areaIndex (1,2,3),true,(146339/1000000)⟩, ⟨areaIndex (0,2,7),true,(3779/40000)⟩,
   ⟨areaIndex (0,2,3),false,(35629/40000)⟩, ⟨areaIndex (0,3,5),true,(99359/1000000)⟩, ⟨areaIndex (0,2,5),true,(54657/500000)⟩,
   ⟨areaIndex (4,5,9),true,(1869/5000)⟩, ⟨areaIndex (4,5,7),true,(162761/500000)⟩, ⟨areaIndex (2,5,9),true,(80653/250000)⟩,
   ⟨areaIndex (2,5,8),true,(162761/500000)⟩, ⟨areaIndex (1,3,4),true,(41439/125000)⟩, ⟨areaIndex (1,2,4),true,(321833/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 32,[1, 231, 10, 240, 197],⟨areaIndex (1,3,9),true,(145229/1000000)⟩⟩, .regular ⟨.polynomial 5,[267, 247, 259, 12, 38],⟨areaIndex (2,4,8),true,(70549/500000)⟩⟩,
   .regular ⟨.polynomial 50,[260, 42, 14, 248, 39],⟨areaIndex (4,8,9),true,(53191/500000)⟩⟩, .regular ⟨.polynomial 34,[242, 234, 3, 236, 39],⟨areaIndex (2,3,4),true,(161503/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[18, 235, 16, 244, 204],⟨areaIndex (0,3,9),true,(105573/500000)⟩⟩, .regular ⟨.polynomial 56,[245, 11, 13, 236, 205],⟨areaIndex (3,5,9),true,(105827/500000)⟩⟩,
   .regular ⟨.polynomial 36,[2, 260, 237, 8, 246, 19, 206],⟨areaIndex (0,3,7),true,(45493/250000)⟩⟩, .regular ⟨.polynomial 37,[238, 22, 7, 57, 247, 265, 204],⟨areaIndex (0,8,9),true,(19081/100000)⟩⟩,
   .regular ⟨.polynomial 39,[239, 260, 8, 256, 248, 255, 205],⟨areaIndex (1,7,9),true,(105449/1000000)⟩⟩, .regular ⟨.polynomial 6,[13, 7, 239, 275, 265, 5, 43],⟨areaIndex (0,3,8),true,(55681/500000)⟩⟩,
   .regular ⟨.polynomial 40,[243, 43, 4, 30, 241, 247, 46],⟨areaIndex (2,3,7),true,(26291/250000)⟩⟩, .regular ⟨.polynomial 41,[7, 57, 242, 248, 251, 18, 211],⟨areaIndex (3,5,7),true,(18431/100000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(18431/100000)⟩, ⟨areaIndex (2,3,7),true,(26291/250000)⟩, ⟨areaIndex (0,3,8),true,(55681/500000)⟩,
   ⟨areaIndex (1,7,9),true,(105449/1000000)⟩, ⟨areaIndex (0,8,9),true,(19081/100000)⟩, ⟨areaIndex (0,3,7),true,(45493/250000)⟩,
   ⟨areaIndex (3,5,9),true,(105827/500000)⟩, ⟨areaIndex (0,3,9),true,(105573/500000)⟩, ⟨areaIndex (2,3,4),true,(161503/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(53191/500000)⟩, ⟨areaIndex (2,4,8),true,(70549/500000)⟩, ⟨areaIndex (1,3,9),true,(145229/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 42,[243, 21, 12, 242, 252, 241, 209],⟨areaIndex (5,8,9),true,(176117/1000000)⟩⟩, .regular ⟨.polynomial 43,[252, 267, 273, 46, 18, 58, 234],⟨areaIndex (5,7,9),true,(54299/500000)⟩⟩,
   .regular ⟨.polynomial 44,[10, 0, 247, 47, 253, 33, 212],⟨areaIndex (4,7,9),true,(91471/500000)⟩⟩, .regular ⟨.polynomial 45,[38, 8, 263],⟨areaIndex (0,1,3),true,(102069/250000)⟩⟩,
   .regular ⟨.polynomial 54,[18, 270, 49],⟨areaIndex (0,2,9),true,(2471/8000)⟩⟩, .regular ⟨.polynomial 10,[7, 275, 249],⟨areaIndex (0,3,4),true,(148681/500000)⟩⟩,
   .regular ⟨.polynomial 46,[276, 10, 15],⟨areaIndex (0,4,9),true,(24387/62500)⟩⟩, .regular ⟨.polynomial 47,[266, 10, 4],⟨areaIndex (1,4,9),true,(381391/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[257, 53, 6],⟨areaIndex (2,5,9),true,(161499/500000)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (0,1,3),false,(351319/500000)⟩⟩,
   .regular ⟨.polynomial 14,[32],⟨areaIndex (0,1,4),false,(83561/125000)⟩⟩, .regular ⟨.polynomial 16,[2],⟨areaIndex (4,5,9),false,(338501/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(338501/500000)⟩, ⟨areaIndex (0,1,4),false,(83561/125000)⟩, ⟨areaIndex (0,1,3),false,(351319/500000)⟩,
   ⟨areaIndex (2,5,9),true,(161499/500000)⟩, ⟨areaIndex (1,4,9),true,(381391/1000000)⟩, ⟨areaIndex (0,4,9),true,(24387/62500)⟩,
   ⟨areaIndex (0,3,4),true,(148681/500000)⟩, ⟨areaIndex (0,2,9),true,(2471/8000)⟩, ⟨areaIndex (0,1,3),true,(102069/250000)⟩,
   ⟨areaIndex (4,7,9),true,(91471/500000)⟩, ⟨areaIndex (5,7,9),true,(54299/500000)⟩, ⟨areaIndex (5,8,9),true,(176117/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 48,[25],⟨areaIndex (1,2,5),true,(146339/1000000)⟩⟩, .regular ⟨.polynomial 18,[21],⟨areaIndex (2,4,5),false,(838497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[4, 274, 19, 49, 9, 277, 266],⟨areaIndex (2,7,9),true,(30393/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[4, 273, 285, 48, 4],⟨areaIndex (0,1,8),false,(60311/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[5, 274, 286, 49, 253, 247],⟨areaIndex (1,2,8),false,(162613/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[6, 275, 287, 50, 295, 40],⟨areaIndex (2,4,8),true,(70661/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[7, 276, 288, 51, 35, 5, 4],⟨areaIndex (2,5,8),false,(142407/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[8, 277, 289, 52, 26, 30, 262],⟨areaIndex (3,8,9),true,(58351/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[9, 278, 290, 53, 13, 12],⟨areaIndex (4,8,9),true,(53671/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[256, 24, 287, 56, 15, 43, 264],⟨areaIndex (3,4,7),true,(36489/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[37, 23, 27, 36, 290, 43, 264],⟨areaIndex (5,7,8),true,(140503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,0,5, true⟩,[6, 270, 280, 287, 303, 40, 291],⟨areaIndex (0,5,7),true,(23833/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(23833/250000)⟩, ⟨areaIndex (5,7,8),true,(140503/1000000)⟩, ⟨areaIndex (3,4,7),true,(36489/250000)⟩,
   ⟨areaIndex (4,8,9),true,(53671/500000)⟩, ⟨areaIndex (3,8,9),true,(58351/500000)⟩, ⟨areaIndex (2,5,8),false,(142407/250000)⟩,
   ⟨areaIndex (2,4,8),true,(70661/500000)⟩, ⟨areaIndex (1,2,8),false,(162613/250000)⟩, ⟨areaIndex (0,1,8),false,(60311/125000)⟩,
   ⟨areaIndex (2,7,9),true,(30393/250000)⟩, ⟨areaIndex (2,4,5),false,(838497/1000000)⟩, ⟨areaIndex (1,2,5),true,(146339/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[234, 24, 273, 25, 307, 20, 304],⟨areaIndex (0,1,7),true,(66833/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[11, 44, 274, 57, 303, 42],⟨areaIndex (0,2,7),true,(94681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[12, 267, 47, 8, 309, 54, 306],⟨areaIndex (0,1,8),true,(4171/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 4, 274, 276, 278, 9],⟨areaIndex (2,4,7),true,(68189/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 5, 275, 277, 280, 34, 8],⟨areaIndex (3,7,9),true,(116241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[17, 28, 8, 270, 54, 5, 295],⟨areaIndex (0,7,8),true,(31669/200000)⟩⟩,
   .regular ⟨.polynomial 51,[5, 35, 290],⟨areaIndex (0,1,3),true,(204319/500000)⟩⟩, .regular ⟨.polynomial 19,[4, 301, 289],⟨areaIndex (0,1,4),true,(7891/20000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 2, 279],⟨areaIndex (0,2,8),true,(173013/500000)⟩⟩, .regular ⟨.polynomial 21,[7, 299, 18],⟨areaIndex (0,2,9),true,(309253/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[304, 4, 274],⟨areaIndex (0,4,7),true,(68869/200000)⟩⟩, .regular ⟨.polynomial 49,[305, 39, 14],⟨areaIndex (0,4,9),true,(24447/62500)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(24447/62500)⟩, ⟨areaIndex (0,4,7),true,(68869/200000)⟩, ⟨areaIndex (0,2,9),true,(309253/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(173013/500000)⟩, ⟨areaIndex (0,1,4),true,(7891/20000)⟩, ⟨areaIndex (0,1,3),true,(204319/500000)⟩,
   ⟨areaIndex (0,7,8),true,(31669/200000)⟩, ⟨areaIndex (3,7,9),true,(116241/1000000)⟩, ⟨areaIndex (2,4,7),true,(68189/500000)⟩,
   ⟨areaIndex (0,1,8),true,(4171/20000)⟩, ⟨areaIndex (0,2,7),true,(94681/1000000)⟩, ⟨areaIndex (0,1,7),true,(66833/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 23,[300, 295, 8],⟨areaIndex (1,2,4),true,(161189/500000)⟩⟩, .regular ⟨.polynomial 24,[297, 296, 15],⟨areaIndex (1,3,4),true,(82989/250000)⟩⟩,
   .regular ⟨.polynomial 25,[287, 285, 15],⟨areaIndex (2,5,8),true,(326503/1000000)⟩⟩, .regular ⟨.polynomial 26,[288, 24, 37],⟨areaIndex (2,5,9),true,(32317/100000)⟩⟩,
   .regular ⟨.polynomial 27,[281, 280, 17],⟨areaIndex (4,5,7),true,(326503/1000000)⟩⟩, .regular ⟨.polynomial 55,[282, 20, 40],⟨areaIndex (4,5,9),true,(376459/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[325, 314, 322, 320, 31],⟨areaIndex (0,2,5),true,(109487/1000000)⟩⟩, .regular ⟨.polynomial 52,[12, 311, 323, 45, 27],⟨areaIndex (0,3,5),true,(10023/100000)⟩⟩,
   .regular ⟨.polynomial 53,[322, 293, 1, 16, 30],⟨areaIndex (0,2,7),true,(94781/1000000)⟩⟩, .regular ⟨.polynomial 30,[8, 297, 308, 53, 257],⟨areaIndex (1,2,3),true,(147061/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[54, 6, 298, 297, 256],⟨areaIndex (2,4,9),true,(80953/500000)⟩⟩, .regular ⟨.polynomial 32,[1, 290, 9, 299, 256],⟨areaIndex (1,3,9),true,(145583/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(145583/1000000)⟩, ⟨areaIndex (2,4,9),true,(80953/500000)⟩, ⟨areaIndex (1,2,3),true,(147061/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(94781/1000000)⟩, ⟨areaIndex (0,3,5),true,(10023/100000)⟩, ⟨areaIndex (0,2,5),true,(109487/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(376459/1000000)⟩, ⟨areaIndex (4,5,7),true,(326503/1000000)⟩, ⟨areaIndex (2,5,9),true,(32317/100000)⟩,
   ⟨areaIndex (2,5,8),true,(326503/1000000)⟩, ⟨areaIndex (1,3,4),true,(82989/250000)⟩, ⟨areaIndex (1,2,4),true,(161189/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 5,[326, 306, 318, 11, 37],⟨areaIndex (2,4,8),true,(70699/500000)⟩⟩, .regular ⟨.polynomial 50,[319, 41, 13, 307, 38],⟨areaIndex (4,8,9),true,(26869/250000)⟩⟩,
   .regular ⟨.polynomial 34,[301, 293, 3, 295, 38],⟨areaIndex (2,3,4),true,(81029/500000)⟩⟩, .regular ⟨.polynomial 35,[17, 294, 15, 303, 263],⟨areaIndex (0,3,9),true,(53217/250000)⟩⟩,
   .regular ⟨.polynomial 56,[304, 10, 12, 295, 264],⟨areaIndex (3,5,9),true,(26579/125000)⟩⟩, .regular ⟨.polynomial 36,[2, 319, 296, 8, 305, 18, 265],⟨areaIndex (0,3,7),true,(22839/125000)⟩⟩,
   .regular ⟨.polynomial 37,[297, 21, 7, 56, 306, 324, 263],⟨areaIndex (0,8,9),true,(192351/1000000)⟩⟩, .regular ⟨.polynomial 39,[298, 319, 8, 315, 307, 314, 264],⟨areaIndex (1,7,9),true,(13217/125000)⟩⟩,
   .regular ⟨.polynomial 6,[12, 7, 298, 334, 324, 5, 42],⟨areaIndex (0,3,8),true,(111849/1000000)⟩⟩, .regular ⟨.polynomial 40,[302, 42, 4, 29, 300, 306, 45],⟨areaIndex (2,3,7),true,(10571/100000)⟩⟩,
   .regular ⟨.polynomial 41,[7, 56, 301, 307, 310, 17, 270],⟨areaIndex (3,5,7),true,(185009/1000000)⟩⟩, .regular ⟨.polynomial 42,[302, 20, 12, 301, 311, 300, 268],⟨areaIndex (5,8,9),true,(88351/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(88351/500000)⟩, ⟨areaIndex (3,5,7),true,(185009/1000000)⟩, ⟨areaIndex (2,3,7),true,(10571/100000)⟩,
   ⟨areaIndex (0,3,8),true,(111849/1000000)⟩, ⟨areaIndex (1,7,9),true,(13217/125000)⟩, ⟨areaIndex (0,8,9),true,(192351/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(22839/125000)⟩, ⟨areaIndex (3,5,9),true,(26579/125000)⟩, ⟨areaIndex (0,3,9),true,(53217/250000)⟩,
   ⟨areaIndex (2,3,4),true,(81029/500000)⟩, ⟨areaIndex (4,8,9),true,(26869/250000)⟩, ⟨areaIndex (2,4,8),true,(70699/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 43,[311, 326, 332, 45, 17, 57, 293],⟨areaIndex (5,7,9),true,(108757/1000000)⟩⟩, .regular ⟨.polynomial 44,[10, 0, 306, 46, 312, 32, 271],⟨areaIndex (4,7,9),true,(11461/62500)⟩⟩,
   .regular ⟨.polynomial 45,[37, 8, 322],⟨areaIndex (0,1,3),true,(204689/500000)⟩⟩, .regular ⟨.polynomial 57,[296, 57, 272],⟨areaIndex (0,2,3),false,(178043/200000)⟩⟩,
   .regular ⟨.polynomial 54,[19, 330, 49],⟨areaIndex (0,2,9),true,(309353/1000000)⟩⟩, .regular ⟨.polynomial 10,[8, 335, 309],⟨areaIndex (0,3,4),true,(297849/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[336, 11, 16],⟨areaIndex (0,4,9),true,(392827/1000000)⟩⟩, .regular ⟨.polynomial 47,[326, 11, 5],⟨areaIndex (1,4,9),true,(11941/31250)⟩⟩,
   .regular ⟨.polynomial 12,[317, 53, 7],⟨areaIndex (2,5,9),true,(323329/1000000)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (0,1,3),false,(702151/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[7],⟨areaIndex (0,3,4),false,(295311/500000)⟩⟩, .regular ⟨.polynomial 14,[33],⟨areaIndex (0,1,4),false,(167011/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(167011/250000)⟩, ⟨areaIndex (0,3,4),false,(295311/500000)⟩, ⟨areaIndex (0,1,3),false,(702151/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(323329/1000000)⟩, ⟨areaIndex (1,4,9),true,(11941/31250)⟩, ⟨areaIndex (0,4,9),true,(392827/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(297849/1000000)⟩, ⟨areaIndex (0,2,9),true,(309353/1000000)⟩, ⟨areaIndex (0,2,3),false,(178043/200000)⟩,
   ⟨areaIndex (0,1,3),true,(204689/500000)⟩, ⟨areaIndex (4,7,9),true,(11461/62500)⟩, ⟨areaIndex (5,7,9),true,(108757/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 14,[40],⟨areaIndex (1,3,4),false,(12109/20000)⟩⟩, .regular ⟨.polynomial 16,[4],⟨areaIndex (4,5,9),false,(676671/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[28],⟨areaIndex (1,2,5),true,(147061/1000000)⟩⟩, .regular ⟨.polynomial 18,[24],⟨areaIndex (2,4,5),false,(418971/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[6, 336, 22, 51, 11, 339, 328],⟨areaIndex (2,7,9),true,(24331/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[5, 335, 347, 50, 5],⟨areaIndex (0,1,8),false,(120511/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[6, 336, 348, 51, 315, 309],⟨areaIndex (1,2,8),false,(650369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[7, 337, 349, 52, 357, 42],⟨areaIndex (2,4,8),true,(35373/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[8, 338, 350, 53, 37, 5, 4],⟨areaIndex (2,5,8),false,(142231/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[9, 339, 351, 54, 29, 33, 324],⟨areaIndex (3,8,9),true,(117007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[10, 340, 352, 55, 15, 14],⟨areaIndex (4,8,9),true,(107881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[318, 27, 349, 58, 17, 45, 326],⟨areaIndex (3,4,7),true,(7307/50000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(7307/50000)⟩, ⟨areaIndex (4,8,9),true,(107881/1000000)⟩, ⟨areaIndex (3,8,9),true,(117007/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(142231/250000)⟩, ⟨areaIndex (2,4,8),true,(35373/250000)⟩, ⟨areaIndex (1,2,8),false,(650369/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(120511/250000)⟩, ⟨areaIndex (2,7,9),true,(24331/200000)⟩, ⟨areaIndex (2,4,5),false,(418971/500000)⟩,
   ⟨areaIndex (1,2,5),true,(147061/1000000)⟩, ⟨areaIndex (4,5,9),false,(676671/1000000)⟩, ⟨areaIndex (1,3,4),false,(12109/20000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[20, 26, 30, 39, 352, 45, 326],⟨areaIndex (5,7,8),true,(5637/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,0,5, true⟩,[6, 332, 342, 349, 365, 42, 353],⟨areaIndex (0,5,7),true,(95357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[13, 2, 345, 346, 14, 15],⟨areaIndex (0,4,7),false,(553537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[297, 28, 336, 29, 370, 24, 367],⟨areaIndex (0,1,7),true,(8363/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[12, 47, 337, 60, 366, 45],⟨areaIndex (0,2,7),true,(94843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[13, 330, 50, 9, 372, 57, 369],⟨areaIndex (0,1,8),true,(105249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 5, 337, 339, 341, 10],⟨areaIndex (2,4,7),true,(68287/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[10, 6, 338, 340, 343, 38, 9],⟨areaIndex (3,7,9),true,(364/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[18, 32, 9, 333, 57, 6, 358],⟨areaIndex (0,7,8),true,(15901/100000)⟩⟩, .regular ⟨.polynomial 51,[5, 39, 353],⟨areaIndex (0,1,3),true,(5119/12500)⟩⟩,
   .regular ⟨.polynomial 19,[4, 364, 352],⟨areaIndex (0,1,4),true,(198249/500000)⟩⟩, .regular ⟨.polynomial 20,[6, 2, 342],⟨areaIndex (0,2,8),true,(346853/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(346853/1000000)⟩, ⟨areaIndex (0,1,4),true,(198249/500000)⟩, ⟨areaIndex (0,1,3),true,(5119/12500)⟩,
   ⟨areaIndex (0,7,8),true,(15901/100000)⟩, ⟨areaIndex (3,7,9),true,(364/3125)⟩, ⟨areaIndex (2,4,7),true,(68287/500000)⟩,
   ⟨areaIndex (0,1,8),true,(105249/500000)⟩, ⟨areaIndex (0,2,7),true,(94843/1000000)⟩, ⟨areaIndex (0,1,7),true,(8363/62500)⟩,
   ⟨areaIndex (0,4,7),false,(553537/1000000)⟩, ⟨areaIndex (0,5,7),true,(95357/1000000)⟩, ⟨areaIndex (5,7,8),true,(5637/40000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 21,[7, 362, 19],⟨areaIndex (0,2,9),true,(154749/500000)⟩⟩, .regular ⟨.polynomial 22,[367, 4, 337],⟨areaIndex (0,4,7),true,(34501/100000)⟩⟩,
   .regular ⟨.polynomial 49,[368, 43, 15],⟨areaIndex (0,4,9),true,(24577/62500)⟩⟩, .regular ⟨.polynomial 23,[363, 358, 8],⟨areaIndex (1,2,4),true,(161287/500000)⟩⟩,
   .regular ⟨.polynomial 24,[360, 359, 16],⟨areaIndex (1,3,4),true,(16607/50000)⟩⟩, .regular ⟨.polynomial 25,[350, 348, 16],⟨areaIndex (2,5,8),true,(13077/40000)⟩⟩,
   .regular ⟨.polynomial 26,[351, 25, 41],⟨areaIndex (2,5,9),true,(80853/250000)⟩⟩, .regular ⟨.polynomial 27,[344, 343, 18],⟨areaIndex (4,5,7),true,(13077/40000)⟩⟩,
   .regular ⟨.polynomial 55,[345, 21, 44],⟨areaIndex (4,5,9),true,(377583/1000000)⟩⟩, .regular ⟨.polynomial 28,[388, 377, 385, 383, 33],⟨areaIndex (0,2,5),true,(2739/25000)⟩⟩,
   .regular ⟨.polynomial 52,[12, 374, 386, 49, 28],⟨areaIndex (0,3,5),true,(50293/500000)⟩⟩, .regular ⟨.polynomial 53,[385, 356, 1, 16, 31],⟨areaIndex (0,2,7),true,(94881/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(94881/1000000)⟩, ⟨areaIndex (0,3,5),true,(50293/500000)⟩, ⟨areaIndex (0,2,5),true,(2739/25000)⟩,
   ⟨areaIndex (4,5,9),true,(377583/1000000)⟩, ⟨areaIndex (4,5,7),true,(13077/40000)⟩, ⟨areaIndex (2,5,9),true,(80853/250000)⟩,
   ⟨areaIndex (2,5,8),true,(13077/40000)⟩, ⟨areaIndex (1,3,4),true,(16607/50000)⟩, ⟨areaIndex (1,2,4),true,(161287/500000)⟩,
   ⟨areaIndex (0,4,9),true,(24577/62500)⟩, ⟨areaIndex (0,4,7),true,(34501/100000)⟩, ⟨areaIndex (0,2,9),true,(154749/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 30,[8, 360, 371, 57, 320],⟨areaIndex (1,2,3),true,(14729/100000)⟩⟩, .regular ⟨.polynomial 31,[58, 6, 361, 360, 319],⟨areaIndex (2,4,9),true,(16221/100000)⟩⟩,
   .regular ⟨.polynomial 5,[388, 368, 380, 10, 38],⟨areaIndex (2,4,8),true,(141519/1000000)⟩⟩, .regular ⟨.polynomial 50,[381, 43, 12, 369, 39],⟨areaIndex (4,8,9),true,(107937/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[363, 355, 2, 357, 38],⟨areaIndex (2,3,4),true,(81131/500000)⟩⟩, .regular ⟨.polynomial 35,[16, 356, 14, 365, 325],⟨areaIndex (0,3,9),true,(106787/500000)⟩⟩,
   .regular ⟨.polynomial 56,[366, 9, 11, 357, 326],⟨areaIndex (3,5,9),true,(213047/1000000)⟩⟩, .regular ⟨.polynomial 36,[2, 381, 358, 7, 367, 17, 327],⟨areaIndex (0,3,7),true,(183007/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[359, 20, 6, 59, 368, 386, 325],⟨areaIndex (0,8,9),true,(192971/1000000)⟩⟩, .regular ⟨.polynomial 39,[360, 381, 7, 377, 369, 376, 326],⟨areaIndex (1,7,9),true,(26457/250000)⟩⟩,
   .regular ⟨.polynomial 6,[11, 7, 360, 396, 386, 5, 42],⟨areaIndex (0,3,8),true,(112021/1000000)⟩⟩, .regular ⟨.polynomial 40,[364, 42, 4, 28, 362, 368, 45],⟨areaIndex (2,3,7),true,(105941/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(105941/1000000)⟩, ⟨areaIndex (0,3,8),true,(112021/1000000)⟩, ⟨areaIndex (1,7,9),true,(26457/250000)⟩,
   ⟨areaIndex (0,8,9),true,(192971/1000000)⟩, ⟨areaIndex (0,3,7),true,(183007/1000000)⟩, ⟨areaIndex (3,5,9),true,(213047/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(106787/500000)⟩, ⟨areaIndex (2,3,4),true,(81131/500000)⟩, ⟨areaIndex (4,8,9),true,(107937/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(141519/1000000)⟩, ⟨areaIndex (2,4,9),true,(16221/100000)⟩, ⟨areaIndex (1,2,3),true,(14729/100000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 41,[7, 59, 363, 369, 372, 16, 332],⟨areaIndex (3,5,7),true,(92647/500000)⟩⟩, .regular ⟨.polynomial 42,[364, 19, 11, 363, 373, 362, 330],⟨areaIndex (5,8,9),true,(176923/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[373, 388, 394, 45, 16, 60, 355],⟨areaIndex (5,7,9),true,(21767/200000)⟩⟩, .regular ⟨.polynomial 44,[10, 0, 368, 46, 374, 31, 333],⟨areaIndex (4,7,9),true,(183687/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[36, 8, 384],⟨areaIndex (0,1,3),true,(81963/200000)⟩⟩, .regular ⟨.polynomial 57,[358, 59, 334],⟨areaIndex (0,2,3),false,(13902/15625)⟩⟩,
   .regular ⟨.polynomial 54,[18, 392, 49],⟨areaIndex (0,2,9),true,(9673/31250)⟩⟩, .regular ⟨.polynomial 10,[8, 397, 371],⟨areaIndex (0,3,4),true,(298021/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[398, 11, 16],⟨areaIndex (0,4,9),true,(98477/250000)⟩⟩, .regular ⟨.polynomial 47,[388, 11, 5],⟨areaIndex (1,4,9),true,(76503/200000)⟩⟩,
   .regular ⟨.polynomial 12,[379, 53, 7],⟨areaIndex (2,5,9),true,(32349/100000)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (0,1,3),false,(701979/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(701979/1000000)⟩, ⟨areaIndex (2,5,9),true,(32349/100000)⟩, ⟨areaIndex (1,4,9),true,(76503/200000)⟩,
   ⟨areaIndex (0,4,9),true,(98477/250000)⟩, ⟨areaIndex (0,3,4),true,(298021/1000000)⟩, ⟨areaIndex (0,2,9),true,(9673/31250)⟩,
   ⟨areaIndex (0,2,3),false,(13902/15625)⟩, ⟨areaIndex (0,1,3),true,(81963/200000)⟩, ⟨areaIndex (4,7,9),true,(183687/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(21767/200000)⟩, ⟨areaIndex (5,8,9),true,(176923/1000000)⟩, ⟨areaIndex (3,5,7),true,(92647/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 13,[7],⟨areaIndex (0,3,4),false,(118037/200000)⟩⟩, .regular ⟨.polynomial 14,[32],⟨areaIndex (0,1,4),false,(33393/50000)⟩⟩,
   .regular ⟨.polynomial 14,[39],⟨areaIndex (1,3,4),false,(301751/500000)⟩⟩, .regular ⟨.polynomial 16,[4],⟨areaIndex (4,5,9),false,(67651/100000)⟩⟩,
   .regular ⟨.polynomial 48,[27],⟨areaIndex (1,2,5),true,(14729/100000)⟩⟩, .regular ⟨.polynomial 18,[24],⟨areaIndex (2,4,5),false,(418869/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[6, 398, 22, 50, 11, 401, 390],⟨areaIndex (2,7,9),true,(121687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[5, 397, 409, 49, 5],⟨areaIndex (0,1,8),false,(24093/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[6, 398, 410, 50, 377, 371],⟨areaIndex (1,2,8),false,(325167/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[7, 399, 411, 51, 419, 41],⟨areaIndex (2,4,8),true,(70779/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[8, 400, 412, 52, 36, 5, 4],⟨areaIndex (2,5,8),false,(568661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[9, 401, 413, 53, 14, 13],⟨areaIndex (4,8,9),true,(108117/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(108117/1000000)⟩, ⟨areaIndex (2,5,8),false,(568661/1000000)⟩, ⟨areaIndex (2,4,8),true,(70779/500000)⟩,
   ⟨areaIndex (1,2,8),false,(325167/500000)⟩, ⟨areaIndex (0,1,8),false,(24093/50000)⟩, ⟨areaIndex (2,7,9),true,(121687/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(418869/500000)⟩, ⟨areaIndex (1,2,5),true,(14729/100000)⟩, ⟨areaIndex (4,5,9),false,(67651/100000)⟩,
   ⟨areaIndex (1,3,4),false,(301751/500000)⟩, ⟨areaIndex (0,1,4),false,(33393/50000)⟩, ⟨areaIndex (0,3,4),false,(118037/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[379, 26, 410, 56, 16, 43, 387],⟨areaIndex (3,4,7),true,(29241/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[19, 25, 29, 37, 413, 43, 387],⟨areaIndex (5,7,8),true,(28223/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[59, 386, 53, 416, 32, 389, 54],⟨areaIndex (3,8,9),true,(58601/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,0,5, true⟩,[6, 394, 404, 411, 427, 41, 415],⟨areaIndex (0,5,7),true,(11921/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[13, 3, 407, 408, 14, 15],⟨areaIndex (0,4,7),false,(552973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[359, 28, 398, 29, 432, 24, 429],⟨areaIndex (0,1,7),true,(26773/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[12, 46, 399, 59, 428, 44],⟨areaIndex (0,2,7),true,(11863/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[13, 392, 49, 9, 434, 56, 431],⟨areaIndex (0,1,8),true,(211439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 6, 399, 401, 403, 10],⟨areaIndex (2,4,7),true,(17081/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[10, 7, 400, 402, 405, 38, 6],⟨areaIndex (3,7,9),true,(11659/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[18, 32, 10, 395, 56, 6, 420],⟨areaIndex (0,7,8),true,(39821/250000)⟩⟩, .regular ⟨.polynomial 51,[5, 39, 415],⟨areaIndex (0,1,3),true,(25617/62500)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(25617/62500)⟩, ⟨areaIndex (0,7,8),true,(39821/250000)⟩, ⟨areaIndex (3,7,9),true,(11659/100000)⟩,
   ⟨areaIndex (2,4,7),true,(17081/125000)⟩, ⟨areaIndex (0,1,8),true,(211439/1000000)⟩, ⟨areaIndex (0,2,7),true,(11863/125000)⟩,
   ⟨areaIndex (0,1,7),true,(26773/200000)⟩, ⟨areaIndex (0,4,7),false,(552973/1000000)⟩, ⟨areaIndex (0,5,7),true,(11921/125000)⟩,
   ⟨areaIndex (3,8,9),true,(58601/500000)⟩, ⟨areaIndex (5,7,8),true,(28223/200000)⟩, ⟨areaIndex (3,4,7),true,(29241/200000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 19,[4, 426, 414],⟨areaIndex (0,1,4),true,(397439/1000000)⟩⟩, .regular ⟨.polynomial 20,[6, 2, 404],⟨areaIndex (0,2,8),true,(86797/250000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 424, 19],⟨areaIndex (0,2,9),true,(309591/1000000)⟩⟩, .regular ⟨.polynomial 22,[429, 4, 399],⟨areaIndex (0,4,7),true,(86321/250000)⟩⟩,
   .regular ⟨.polynomial 49,[430, 43, 16],⟨areaIndex (0,4,9),true,(49261/125000)⟩⟩, .regular ⟨.polynomial 23,[425, 420, 8],⟨areaIndex (1,2,4),true,(40331/125000)⟩⟩,
   .regular ⟨.polynomial 24,[422, 421, 17],⟨areaIndex (1,3,4),true,(66441/200000)⟩⟩, .regular ⟨.polynomial 25,[412, 410, 17],⟨areaIndex (2,5,8),true,(65423/200000)⟩⟩,
   .regular ⟨.polynomial 26,[413, 25, 41],⟨areaIndex (2,5,9),true,(161761/500000)⟩⟩, .regular ⟨.polynomial 27,[406, 405, 19],⟨areaIndex (4,5,7),true,(65423/200000)⟩⟩,
   .regular ⟨.polynomial 55,[407, 22, 44],⟨areaIndex (4,5,9),true,(9451/25000)⟩⟩, .regular ⟨.polynomial 28,[450, 439, 447, 445, 33],⟨areaIndex (0,2,5),true,(10959/100000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(10959/100000)⟩, ⟨areaIndex (4,5,9),true,(9451/25000)⟩, ⟨areaIndex (4,5,7),true,(65423/200000)⟩,
   ⟨areaIndex (2,5,9),true,(161761/500000)⟩, ⟨areaIndex (2,5,8),true,(65423/200000)⟩, ⟨areaIndex (1,3,4),true,(66441/200000)⟩,
   ⟨areaIndex (1,2,4),true,(40331/125000)⟩, ⟨areaIndex (0,4,9),true,(49261/125000)⟩, ⟨areaIndex (0,4,7),true,(86321/250000)⟩,
   ⟨areaIndex (0,2,9),true,(309591/1000000)⟩, ⟨areaIndex (0,2,8),true,(86797/250000)⟩, ⟨areaIndex (0,1,4),true,(397439/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 52,[12, 436, 448, 49, 28],⟨areaIndex (0,3,5),true,(50363/500000)⟩⟩, .regular ⟨.polynomial 53,[447, 418, 1, 16, 31],⟨areaIndex (0,2,7),true,(94919/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 422, 433, 57, 382],⟨areaIndex (1,2,3),true,(73687/500000)⟩⟩, .regular ⟨.polynomial 31,[58, 6, 423, 422, 381],⟨areaIndex (2,4,9),true,(81163/500000)⟩⟩,
   .regular ⟨.polynomial 58,[59, 33, 424, 19, 384],⟨areaIndex (2,3,7),true,(13257/125000)⟩⟩, .regular ⟨.polynomial 5,[451, 431, 443, 11, 39],⟨areaIndex (2,4,8),true,(2212/15625)⟩⟩,
   .regular ⟨.polynomial 50,[444, 44, 13, 432, 40],⟨areaIndex (4,8,9),true,(54071/500000)⟩⟩, .regular ⟨.polynomial 34,[426, 418, 3, 420, 39],⟨areaIndex (2,3,4),true,(162349/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[17, 419, 15, 428, 388],⟨areaIndex (0,3,9),true,(213863/1000000)⟩⟩, .regular ⟨.polynomial 56,[429, 10, 12, 420, 389],⟨areaIndex (3,5,9),true,(213219/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[2, 444, 421, 8, 430, 18, 390],⟨areaIndex (0,3,7),true,(22891/125000)⟩⟩, .regular ⟨.polynomial 37,[422, 21, 7, 60, 431, 449, 388],⟨areaIndex (0,8,9),true,(193207/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(193207/1000000)⟩, ⟨areaIndex (0,3,7),true,(22891/125000)⟩, ⟨areaIndex (3,5,9),true,(213219/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(213863/1000000)⟩, ⟨areaIndex (2,3,4),true,(162349/1000000)⟩, ⟨areaIndex (4,8,9),true,(54071/500000)⟩,
   ⟨areaIndex (2,4,8),true,(2212/15625)⟩, ⟨areaIndex (2,3,7),true,(13257/125000)⟩, ⟨areaIndex (2,4,9),true,(81163/500000)⟩,
   ⟨areaIndex (1,2,3),true,(73687/500000)⟩, ⟨areaIndex (0,2,7),true,(94919/1000000)⟩, ⟨areaIndex (0,3,5),true,(50363/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 39,[423, 444, 8, 440, 432, 439, 389],⟨areaIndex (1,7,9),true,(105863/1000000)⟩⟩, .regular ⟨.polynomial 6,[12, 7, 423, 459, 449, 5, 43],⟨areaIndex (0,3,8),true,(112087/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 59, 425, 431, 434, 16, 394],⟨areaIndex (3,5,7),true,(11589/62500)⟩⟩, .regular ⟨.polynomial 42,[426, 19, 11, 425, 435, 424, 392],⟨areaIndex (5,8,9),true,(22127/125000)⟩⟩,
   .regular ⟨.polynomial 43,[435, 450, 456, 45, 16, 60, 417],⟨areaIndex (5,7,9),true,(108883/1000000)⟩⟩, .regular ⟨.polynomial 44,[9, 0, 430, 46, 436, 31, 395],⟨areaIndex (4,7,9),true,(183829/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[36, 7, 446],⟨areaIndex (0,1,3),true,(409993/1000000)⟩⟩, .regular ⟨.polynomial 57,[420, 59, 396],⟨areaIndex (0,2,3),false,(222389/250000)⟩⟩,
   .regular ⟨.polynomial 54,[18, 454, 49],⟨areaIndex (0,2,9),true,(154803/500000)⟩⟩, .regular ⟨.polynomial 10,[7, 459, 433],⟨areaIndex (0,3,4),true,(298087/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[460, 10, 15],⟨areaIndex (0,4,9),true,(394349/1000000)⟩⟩, .regular ⟨.polynomial 47,[450, 10, 5],⟨areaIndex (1,4,9),true,(95673/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(95673/250000)⟩, ⟨areaIndex (0,4,9),true,(394349/1000000)⟩, ⟨areaIndex (0,3,4),true,(298087/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(154803/500000)⟩, ⟨areaIndex (0,2,3),false,(222389/250000)⟩, ⟨areaIndex (0,1,3),true,(409993/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(183829/1000000)⟩, ⟨areaIndex (5,7,9),true,(108883/1000000)⟩, ⟨areaIndex (5,8,9),true,(22127/125000)⟩,
   ⟨areaIndex (3,5,7),true,(11589/62500)⟩, ⟨areaIndex (0,3,8),true,(112087/1000000)⟩, ⟨areaIndex (1,7,9),true,(105863/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 12,[441, 53, 7],⟨areaIndex (2,5,9),true,(32357/100000)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (0,1,3),false,(701913/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[31],⟨areaIndex (0,1,4),false,(133559/200000)⟩⟩, .regular ⟨.polynomial 16,[2],⟨areaIndex (4,5,9),false,(67643/100000)⟩⟩,
   .regular ⟨.polynomial 48,[25],⟨areaIndex (1,2,5),true,(73687/500000)⟩⟩, .regular ⟨.polynomial 18,[21],⟨areaIndex (2,4,5),false,(837651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[4, 458, 19, 48, 9, 461, 450],⟨areaIndex (2,7,9),true,(121699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[4, 457, 469, 47, 4],⟨areaIndex (0,1,8),false,(96359/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[5, 458, 470, 48, 437, 431],⟨areaIndex (1,2,8),false,(325161/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[6, 459, 471, 49, 479, 39],⟨areaIndex (2,4,8),true,(70791/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[7, 460, 472, 50, 34, 5, 4],⟨areaIndex (2,5,8),false,(142139/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[8, 461, 473, 51, 12, 11],⟨areaIndex (4,8,9),true,(54107/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(54107/500000)⟩, ⟨areaIndex (2,5,8),false,(142139/250000)⟩, ⟨areaIndex (2,4,8),true,(70791/500000)⟩,
   ⟨areaIndex (1,2,8),false,(325161/500000)⟩, ⟨areaIndex (0,1,8),false,(96359/200000)⟩, ⟨areaIndex (2,7,9),true,(121699/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(837651/1000000)⟩, ⟨areaIndex (1,2,5),true,(73687/500000)⟩, ⟨areaIndex (4,5,9),false,(67643/100000)⟩,
   ⟨areaIndex (0,1,4),false,(133559/200000)⟩, ⟨areaIndex (0,1,3),false,(701913/1000000)⟩, ⟨areaIndex (2,5,9),true,(32357/100000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[439, 23, 470, 54, 14, 41, 447],⟨areaIndex (3,4,7),true,(14623/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[17, 32, 26, 35, 473, 41, 447],⟨areaIndex (5,7,8),true,(28239/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[57, 446, 51, 476, 29, 449, 52],⟨areaIndex (3,8,9),true,(58647/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,0,5, true⟩,[6, 454, 464, 471, 487, 39, 475],⟨areaIndex (0,5,7),true,(23843/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[418, 25, 457, 35, 491, 21, 488],⟨areaIndex (0,1,7),true,(2092/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[11, 43, 458, 56, 487, 41],⟨areaIndex (0,2,7),true,(5933/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[12, 451, 46, 8, 493, 53, 490],⟨areaIndex (0,1,8),true,(211887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 5, 458, 460, 462, 9],⟨areaIndex (2,4,7),true,(68339/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 6, 459, 461, 464, 34, 5],⟨areaIndex (3,7,9),true,(58319/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[17, 29, 9, 454, 53, 5, 479],⟨areaIndex (0,7,8),true,(797/5000)⟩⟩,
   .regular ⟨.polynomial 51,[5, 35, 474],⟨areaIndex (0,1,3),true,(12813/31250)⟩⟩, .regular ⟨.polynomial 19,[4, 485, 473],⟨areaIndex (0,1,4),true,(397887/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(397887/1000000)⟩, ⟨areaIndex (0,1,3),true,(12813/31250)⟩, ⟨areaIndex (0,7,8),true,(797/5000)⟩,
   ⟨areaIndex (3,7,9),true,(58319/500000)⟩, ⟨areaIndex (2,4,7),true,(68339/500000)⟩, ⟨areaIndex (0,1,8),true,(211887/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(5933/62500)⟩, ⟨areaIndex (0,1,7),true,(2092/15625)⟩, ⟨areaIndex (0,5,7),true,(23843/250000)⟩,
   ⟨areaIndex (3,8,9),true,(58647/500000)⟩, ⟨areaIndex (5,7,8),true,(28239/200000)⟩, ⟨areaIndex (3,4,7),true,(14623/100000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 20,[6, 2, 463],⟨areaIndex (0,2,8),true,(5427/15625)⟩⟩, .regular ⟨.polynomial 22,[487, 3, 457],⟨areaIndex (0,4,7),true,(1727/5000)⟩⟩,
   .regular ⟨.polynomial 49,[488, 38, 14],⟨areaIndex (0,4,9),true,(394421/1000000)⟩⟩, .regular ⟨.polynomial 23,[483, 478, 7],⟨areaIndex (1,2,4),true,(161339/500000)⟩⟩,
   .regular ⟨.polynomial 24,[480, 479, 15],⟨areaIndex (1,3,4),true,(33223/100000)⟩⟩, .regular ⟨.polynomial 25,[470, 468, 15],⟨areaIndex (2,5,8),true,(65439/200000)⟩⟩,
   .regular ⟨.polynomial 26,[471, 23, 37],⟨areaIndex (2,5,9),true,(161791/500000)⟩⟩, .regular ⟨.polynomial 27,[464, 463, 17],⟨areaIndex (4,5,7),true,(65439/200000)⟩⟩,
   .regular ⟨.polynomial 28,[507, 496, 504, 502, 29],⟨areaIndex (0,2,5),true,(109601/1000000)⟩⟩, .regular ⟨.polynomial 52,[10, 493, 505, 43, 25],⟨areaIndex (0,3,5),true,(5039/50000)⟩⟩,
   .regular ⟨.polynomial 53,[504, 475, 1, 14, 28],⟨areaIndex (0,2,7),true,(47467/500000)⟩⟩, .regular ⟨.polynomial 30,[7, 479, 490, 51, 439],⟨areaIndex (1,2,3),true,(14741/100000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(14741/100000)⟩, ⟨areaIndex (0,2,7),true,(47467/500000)⟩, ⟨areaIndex (0,3,5),true,(5039/50000)⟩,
   ⟨areaIndex (0,2,5),true,(109601/1000000)⟩, ⟨areaIndex (4,5,7),true,(65439/200000)⟩, ⟨areaIndex (2,5,9),true,(161791/500000)⟩,
   ⟨areaIndex (2,5,8),true,(65439/200000)⟩, ⟨areaIndex (1,3,4),true,(33223/100000)⟩, ⟨areaIndex (1,2,4),true,(161339/500000)⟩,
   ⟨areaIndex (0,4,9),true,(394421/1000000)⟩, ⟨areaIndex (0,4,7),true,(1727/5000)⟩, ⟨areaIndex (0,2,8),true,(5427/15625)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 31,[52, 5, 480, 479, 438],⟨areaIndex (2,4,9),true,(81189/500000)⟩⟩, .regular ⟨.polynomial 58,[53, 30, 481, 17, 441],⟨areaIndex (2,3,7),true,(106107/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[508, 488, 500, 10, 35],⟨areaIndex (2,4,8),true,(70793/500000)⟩⟩, .regular ⟨.polynomial 50,[501, 39, 12, 489, 36],⟨areaIndex (4,8,9),true,(1691/15625)⟩⟩,
   .regular ⟨.polynomial 34,[483, 475, 3, 477, 36],⟨areaIndex (2,3,4),true,(162389/1000000)⟩⟩, .regular ⟨.polynomial 36,[0, 499, 476, 6, 485, 15, 445],⟨areaIndex (0,3,7),true,(9159/50000)⟩⟩,
   .regular ⟨.polynomial 37,[477, 17, 5, 52, 486, 504, 443],⟨areaIndex (0,8,9),true,(193303/1000000)⟩⟩, .regular ⟨.polynomial 39,[478, 499, 6, 495, 487, 494, 444],⟨areaIndex (1,7,9),true,(105879/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[10, 5, 478, 514, 504, 3, 38],⟨areaIndex (0,3,8),true,(56057/500000)⟩⟩, .regular ⟨.polynomial 42,[480, 15, 8, 479, 489, 478, 446],⟨areaIndex (5,8,9),true,(5533/31250)⟩⟩,
   .regular ⟨.polynomial 43,[489, 504, 510, 39, 13, 52, 471],⟨areaIndex (5,7,9),true,(13613/125000)⟩⟩, .regular ⟨.polynomial 44,[6, 0, 484, 40, 490, 26, 449],⟨areaIndex (4,7,9),true,(183891/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(183891/1000000)⟩, ⟨areaIndex (5,7,9),true,(13613/125000)⟩, ⟨areaIndex (5,8,9),true,(5533/31250)⟩,
   ⟨areaIndex (0,3,8),true,(56057/500000)⟩, ⟨areaIndex (1,7,9),true,(105879/1000000)⟩, ⟨areaIndex (0,8,9),true,(193303/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(9159/50000)⟩, ⟨areaIndex (2,3,4),true,(162389/1000000)⟩, ⟨areaIndex (4,8,9),true,(1691/15625)⟩,
   ⟨areaIndex (2,4,8),true,(70793/500000)⟩, ⟨areaIndex (2,3,7),true,(106107/1000000)⟩, ⟨areaIndex (2,4,9),true,(81189/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 57,[473, 50, 449],⟨areaIndex (0,2,3),false,(88949/100000)⟩⟩, .regular ⟨.polynomial 54,[14, 507, 42],⟨areaIndex (0,2,9),true,(309633/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 512, 486],⟨areaIndex (0,3,4),true,(149057/500000)⟩⟩, .regular ⟨.polynomial 46,[513, 8, 11],⟨areaIndex (0,4,9),true,(394527/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[503, 8, 4],⟨areaIndex (1,4,9),true,(38277/100000)⟩⟩, .regular ⟨.polynomial 12,[494, 46, 6],⟨areaIndex (2,5,9),true,(323603/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[3],⟨areaIndex (0,1,3),false,(350943/500000)⟩⟩, .regular ⟨.polynomial 14,[26],⟨areaIndex (0,1,4),false,(66777/100000)⟩⟩,
   .regular ⟨.polynomial 16,[2],⟨areaIndex (4,5,9),false,(676397/1000000)⟩⟩, .regular ⟨.polynomial 48,[21],⟨areaIndex (1,2,5),true,(14741/100000)⟩⟩,
   .regular ⟨.polynomial 18,[17],⟨areaIndex (2,4,5),false,(837611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[4, 511, 17, 42, 9, 514, 503],⟨areaIndex (2,7,9),true,(121703/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(121703/1000000)⟩, ⟨areaIndex (2,4,5),false,(837611/1000000)⟩, ⟨areaIndex (1,2,5),true,(14741/100000)⟩,
   ⟨areaIndex (4,5,9),false,(676397/1000000)⟩, ⟨areaIndex (0,1,4),false,(66777/100000)⟩, ⟨areaIndex (0,1,3),false,(350943/500000)⟩,
   ⟨areaIndex (2,5,9),true,(323603/1000000)⟩, ⟨areaIndex (1,4,9),true,(38277/100000)⟩, ⟨areaIndex (0,4,9),true,(394527/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(149057/500000)⟩, ⟨areaIndex (0,2,9),true,(309633/1000000)⟩, ⟨areaIndex (0,2,3),false,(88949/100000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[4, 510, 522, 41, 489, 483],⟨areaIndex (1,2,8),false,(650317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[5, 511, 523, 42, 531, 33],⟨areaIndex (2,4,8),true,(17699/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[6, 512, 524, 43, 29, 4, 3],⟨areaIndex (2,5,8),false,(56851/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[7, 513, 525, 44, 11, 10],⟨areaIndex (4,8,9),true,(108253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[491, 20, 522, 47, 13, 35, 499],⟨areaIndex (3,4,7),true,(457/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[16, 27, 23, 30, 525, 35, 499],⟨areaIndex (5,7,8),true,(141229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,0,5, true⟩,[5, 505, 515, 522, 538, 33, 526],⟨areaIndex (0,5,7),true,(47687/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[8, 35, 508, 47, 537, 34],⟨areaIndex (0,2,7),true,(94939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[9, 501, 38, 6, 543, 44, 540],⟨areaIndex (0,1,8),true,(212097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 3, 508, 510, 512, 7],⟨areaIndex (2,4,7),true,(13669/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[13, 24, 6, 503, 44, 3, 528],⟨areaIndex (0,7,8),true,(159449/1000000)⟩⟩, .regular ⟨.polynomial 21,[3, 529, 11],⟨areaIndex (0,2,9),true,(154821/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(154821/500000)⟩, ⟨areaIndex (0,7,8),true,(159449/1000000)⟩, ⟨areaIndex (2,4,7),true,(13669/100000)⟩,
   ⟨areaIndex (0,1,8),true,(212097/1000000)⟩, ⟨areaIndex (0,2,7),true,(94939/1000000)⟩, ⟨areaIndex (0,5,7),true,(47687/500000)⟩,
   ⟨areaIndex (5,7,8),true,(141229/1000000)⟩, ⟨areaIndex (3,4,7),true,(457/3125)⟩, ⟨areaIndex (4,8,9),true,(108253/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(56851/100000)⟩, ⟨areaIndex (2,4,8),true,(17699/125000)⟩, ⟨areaIndex (1,2,8),false,(650317/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 22,[534, 1, 504],⟨areaIndex (0,4,7),true,(345449/1000000)⟩⟩, .regular ⟨.polynomial 49,[535, 30, 9],⟨areaIndex (0,4,9),true,(98639/250000)⟩⟩,
   .regular ⟨.polynomial 23,[530, 525, 4],⟨areaIndex (1,2,4),true,(32269/100000)⟩⟩, .regular ⟨.polynomial 24,[527, 526, 10],⟨areaIndex (1,3,4),true,(4153/12500)⟩⟩,
   .regular ⟨.polynomial 25,[517, 515, 10],⟨areaIndex (2,5,8),true,(327229/1000000)⟩⟩, .regular ⟨.polynomial 26,[518, 17, 30],⟨areaIndex (2,5,9),true,(323607/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[511, 510, 12],⟨areaIndex (4,5,7),true,(327229/1000000)⟩⟩, .regular ⟨.polynomial 28,[554, 543, 551, 549, 23],⟨areaIndex (0,2,5),true,(21921/200000)⟩⟩,
   .regular ⟨.polynomial 53,[550, 521, 0, 10, 21],⟨areaIndex (0,2,7),true,(94941/1000000)⟩⟩, .regular ⟨.polynomial 30,[6, 525, 536, 40, 485],⟨areaIndex (1,2,3),true,(5897/40000)⟩⟩,
   .regular ⟨.polynomial 31,[41, 4, 526, 525, 484],⟨areaIndex (2,4,9),true,(81201/500000)⟩⟩, .regular ⟨.polynomial 58,[42, 23, 527, 13, 487],⟨areaIndex (2,3,7),true,(6633/62500)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(6633/62500)⟩, ⟨areaIndex (2,4,9),true,(81201/500000)⟩, ⟨areaIndex (1,2,3),true,(5897/40000)⟩,
   ⟨areaIndex (0,2,7),true,(94941/1000000)⟩, ⟨areaIndex (0,2,5),true,(21921/200000)⟩, ⟨areaIndex (4,5,7),true,(327229/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(323607/1000000)⟩, ⟨areaIndex (2,5,8),true,(327229/1000000)⟩, ⟨areaIndex (1,3,4),true,(4153/12500)⟩,
   ⟨areaIndex (1,2,4),true,(32269/100000)⟩, ⟨areaIndex (0,4,9),true,(98639/250000)⟩, ⟨areaIndex (0,4,7),true,(345449/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 34,[527, 519, 1, 521, 27],⟨areaIndex (2,3,4),true,(162407/1000000)⟩⟩, .regular ⟨.polynomial 35,[13, 520, 11, 529, 489],⟨areaIndex (0,3,9),true,(10701/50000)⟩⟩,
   .regular ⟨.polynomial 36,[1, 544, 521, 5, 530, 13, 490],⟨areaIndex (0,3,7),true,(183203/1000000)⟩⟩, .regular ⟨.polynomial 57,[512, 36, 488],⟨areaIndex (0,2,3),false,(889463/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[12],⟨areaIndex (0,1,4),false,(8347/12500)⟩⟩, .regular ⟨.polynomial 48,[7],⟨areaIndex (1,2,5),true,(5897/40000)⟩⟩,
   .regular ⟨.polynomial 18,[5],⟨areaIndex (2,4,5),false,(837593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[2, 541, 553, 22, 561, 16],⟨areaIndex (2,4,8),true,(35399/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[3, 542, 554, 23, 12, 2, 1],⟨areaIndex (2,5,8),false,(568491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[5, 9, 6, 12, 553, 16, 527],⟨areaIndex (5,7,8),true,(35311/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 0, 533, 535, 537, 2],⟨areaIndex (2,4,7),true,(27339/200000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(27339/200000)⟩, ⟨areaIndex (5,7,8),true,(35311/250000)⟩, ⟨areaIndex (2,5,8),false,(568491/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(35399/250000)⟩, ⟨areaIndex (2,4,5),false,(837593/1000000)⟩, ⟨areaIndex (1,2,5),true,(5897/40000)⟩,
   ⟨areaIndex (0,1,4),false,(8347/12500)⟩, ⟨areaIndex (0,2,3),false,(889463/1000000)⟩, ⟨areaIndex (0,3,7),true,(183203/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(10701/50000)⟩, ⟨areaIndex (2,3,4),true,(162407/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(10701/50000)⟩, ⟨areaIndex (1,2,4),true,(32269/100000)⟩,
   ⟨areaIndex (2,4,7),true,(27339/200000)⟩, ⟨areaIndex (2,4,8),true,(35399/250000)⟩, ⟨areaIndex (4,5,7),true,(327229/1000000)⟩]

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
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hsub : exported.all (state42.contains) = true := by decide +kernel
  intro e he
  exact hb43 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpmpmpStage0
