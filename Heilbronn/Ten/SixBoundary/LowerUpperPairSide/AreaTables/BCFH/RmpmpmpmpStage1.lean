module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpmpmpmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpmpmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(416799/500000)), ((21139/200000),(558887/1000000)), ((53829/125000),(881577/1000000)), ((83193/200000),(907/1000)), ((53829/125000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((118821/500000),(372441/500000)), ((119863/1000000),(333157/500000)), ((21133/200000),(739981/1000000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(34649/50000))]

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
   ⟨areaIndex (0,2,3),false,(449153757477/500000000000)⟩, ⟨areaIndex (0,1,9),false,(81873538049/100000000000)⟩, ⟨areaIndex (0,1,4),false,(41394036931/50000000000)⟩,
   ⟨areaIndex (0,1,2),false,(161693420859/250000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (449153757477/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (81873538049/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (41394036931/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (161693420859/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation29 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 0 7 2 3 4 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 0 8 2 3 4 9

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 1 3 0 4 7 9

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 1 7 2 3 4 9

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 2 7 3 4 5 9

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 5 7 2 3 4 9

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 5 8 2 3 4 9

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 7 9 0 2 4 5

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 7 9 2 3 4 5

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (0,1,3,7)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (0,4,8,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (1,4,7,9)

def clause46 : Clause := [(relation46.index facts true).getD []]

def terms47 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation48 : Relation := .fan (0,4,9) 8

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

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
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   clause47_holds S hs,
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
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
   .regular ⟨.polynomial 2,[52, 26, 49, 29, 8],⟨areaIndex (2,4,9),true,(27157/250000)⟩⟩, .regular ⟨.polynomial 3,[53, 22, 51, 25, 2],⟨areaIndex (2,4,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[30, 19, 28, 21, 6],⟨areaIndex (3,5,9),true,(56757/500000)⟩⟩, .regular ⟨.polynomial 5,[55, 35, 47, 42, 13],⟨areaIndex (2,4,8),true,(109301/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[52, 0, 20, 56, 46, 33, 7],⟨areaIndex (0,3,8),true,(19447/200000)⟩⟩, .regular ⟨.polynomial 7,[48, 4, 45, 30, 46, 3, 12],⟨areaIndex (5,7,9),true,(95771/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[61, 22, 38, 54, 50, 41, 8],⟨areaIndex (0,1,8),true,(125473/1000000)⟩⟩, .regular ⟨.polynomial 9,[0, 51, 39],⟨areaIndex (0,1,4),true,(311473/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 52, 26],⟨areaIndex (0,3,4),true,(56647/200000)⟩⟩, .regular ⟨.polynomial 11,[47, 42, 7],⟨areaIndex (1,2,4),true,(291223/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(291223/1000000)⟩, ⟨areaIndex (0,3,4),true,(56647/200000)⟩, ⟨areaIndex (0,1,4),true,(311473/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(125473/1000000)⟩, ⟨areaIndex (5,7,9),true,(95771/1000000)⟩, ⟨areaIndex (0,3,8),true,(19447/200000)⟩,
   ⟨areaIndex (2,4,8),true,(109301/1000000)⟩, ⟨areaIndex (3,5,9),true,(56757/500000)⟩, ⟨areaIndex (2,4,7),true,(105223/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(27157/250000)⟩, ⟨areaIndex (1,2,5),true,(25661/250000)⟩, ⟨areaIndex (0,2,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[33, 30, 4],⟨areaIndex (2,5,9),true,(281771/1000000)⟩⟩, .regular ⟨.polynomial 13,[2],⟨areaIndex (0,1,3),false,(143353/200000)⟩⟩,
   .regular ⟨.polynomial 14,[48],⟨areaIndex (0,1,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 15,[38],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 16,[3],⟨areaIndex (4,5,9),false,(718229/1000000)⟩⟩, .regular ⟨.polynomial 17,[34],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 18,[41],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[5, 51, 64, 70, 66, 54, 43],⟨areaIndex (2,7,9),true,(117133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[5, 50, 62, 11, 70, 8],⟨areaIndex (2,4,8),true,(127081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[6, 51, 63, 12, 70, 19, 22],⟨areaIndex (2,5,8),false,(628917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[29, 50, 60, 73, 11, 56, 37],⟨areaIndex (3,4,7),true,(16967/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[27, 3, 61, 71, 69, 49, 18],⟨areaIndex (3,5,7),true,(34757/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(34757/250000)⟩, ⟨areaIndex (3,4,7),true,(16967/125000)⟩, ⟨areaIndex (2,5,8),false,(628917/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(127081/1000000)⟩, ⟨areaIndex (2,7,9),true,(117133/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (4,5,9),false,(718229/1000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩,
   ⟨areaIndex (0,1,4),false,(721/1000)⟩, ⟨areaIndex (0,1,3),false,(143353/200000)⟩, ⟨areaIndex (2,5,9),true,(281771/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[28, 4, 62, 72, 64, 44, 34],⟨areaIndex (5,7,8),true,(4717/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[7, 1, 46, 50, 80, 79, 77],⟨areaIndex (0,1,7),true,(116991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[27, 39, 46, 5, 81, 16, 78],⟨areaIndex (0,1,8),true,(162141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[28, 40, 47, 6, 51, 42, 22],⟨areaIndex (3,8,9),true,(95957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 3, 47, 49, 51, 7],⟨areaIndex (2,4,7),true,(24283/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[7, 4, 48, 50, 53, 24, 1],⟨areaIndex (3,7,9),true,(9647/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[30, 43, 44, 46, 75, 73, 71],⟨areaIndex (0,7,8),true,(61309/500000)⟩⟩, .regular ⟨.polynomial 19,[4, 73, 61],⟨areaIndex (0,1,4),true,(348141/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[80, 1, 51],⟨areaIndex (0,2,8),true,(154309/500000)⟩⟩, .regular ⟨.polynomial 21,[81, 71, 13],⟨areaIndex (0,2,9),true,(303133/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[76, 3, 46],⟨areaIndex (0,4,7),true,(154309/500000)⟩⟩, .regular ⟨.polynomial 23,[71, 66, 6],⟨areaIndex (1,2,4),true,(61483/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(61483/200000)⟩, ⟨areaIndex (0,4,7),true,(154309/500000)⟩, ⟨areaIndex (0,2,9),true,(303133/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(154309/500000)⟩, ⟨areaIndex (0,1,4),true,(348141/1000000)⟩, ⟨areaIndex (0,7,8),true,(61309/500000)⟩,
   ⟨areaIndex (3,7,9),true,(9647/100000)⟩, ⟨areaIndex (2,4,7),true,(24283/200000)⟩, ⟨areaIndex (3,8,9),true,(95957/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(162141/1000000)⟩, ⟨areaIndex (0,1,7),true,(116991/1000000)⟩, ⟨areaIndex (5,7,8),true,(4717/40000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 24,[68, 67, 13],⟨areaIndex (1,3,4),true,(40217/125000)⟩⟩, .regular ⟨.polynomial 25,[58, 56, 12],⟨areaIndex (2,5,8),true,(12157/40000)⟩⟩,
   .regular ⟨.polynomial 26,[59, 18, 30],⟨areaIndex (2,5,9),true,(19119/62500)⟩⟩, .regular ⟨.polynomial 27,[52, 51, 14],⟨areaIndex (4,5,7),true,(12157/40000)⟩⟩,
   .regular ⟨.polynomial 28,[95, 84, 92, 90, 25],⟨areaIndex (0,2,5),true,(101513/1000000)⟩⟩, .regular ⟨.polynomial 29,[5, 65, 76, 68, 25],⟨areaIndex (1,2,3),true,(129421/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[69, 3, 66, 65, 24],⟨areaIndex (2,4,9),true,(139761/1000000)⟩⟩, .regular ⟨.polynomial 31,[1, 58, 6, 67, 24],⟨areaIndex (1,3,9),true,(34279/250000)⟩⟩,
   .regular ⟨.polynomial 4,[70, 59, 68, 61, 25],⟨areaIndex (3,5,9),true,(105607/500000)⟩⟩, .regular ⟨.polynomial 5,[95, 75, 87, 9, 30],⟨areaIndex (2,4,8),true,(12917/100000)⟩⟩,
   .regular ⟨.polynomial 32,[96, 61, 35, 3, 27],⟨areaIndex (0,4,9),true,(85071/250000)⟩⟩, .regular ⟨.polynomial 33,[70, 62, 4, 64, 30],⟨areaIndex (2,3,4),true,(144153/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(144153/1000000)⟩, ⟨areaIndex (0,4,9),true,(85071/250000)⟩, ⟨areaIndex (2,4,8),true,(12917/100000)⟩,
   ⟨areaIndex (3,5,9),true,(105607/500000)⟩, ⟨areaIndex (1,3,9),true,(34279/250000)⟩, ⟨areaIndex (2,4,9),true,(139761/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(129421/1000000)⟩, ⟨areaIndex (0,2,5),true,(101513/1000000)⟩, ⟨areaIndex (4,5,7),true,(12157/40000)⟩,
   ⟨areaIndex (2,5,9),true,(19119/62500)⟩, ⟨areaIndex (2,5,8),true,(12157/40000)⟩, ⟨areaIndex (1,3,4),true,(40217/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 34,[14, 63, 1, 72, 32],⟨areaIndex (0,3,9),true,(48887/250000)⟩⟩, .regular ⟨.polynomial 35,[1, 87, 64, 97, 73, 14, 33],⟨areaIndex (0,3,7),true,(165871/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[65, 17, 7, 43, 74, 92, 31],⟨areaIndex (0,8,9),true,(166471/1000000)⟩⟩, .regular ⟨.polynomial 37,[16, 7, 89, 14, 4, 83, 37],⟨areaIndex (4,7,9),true,(72467/500000)⟩⟩,
   .regular ⟨.polynomial 38,[67, 88, 9, 84, 76, 83, 33],⟨areaIndex (1,7,9),true,(19801/200000)⟩⟩, .regular ⟨.polynomial 6,[99, 7, 67, 103, 93, 5, 54],⟨areaIndex (0,3,8),true,(20409/200000)⟩⟩,
   .regular ⟨.polynomial 7,[95, 11, 92, 77, 93, 25, 59],⟨areaIndex (5,7,9),true,(25191/250000)⟩⟩, .regular ⟨.polynomial 39,[72, 35, 10, 26, 70, 76, 38],⟨areaIndex (2,3,7),true,(1457/15625)⟩⟩,
   .regular ⟨.polynomial 40,[8, 1, 71, 77, 80, 16, 40],⟨areaIndex (3,5,7),true,(84051/500000)⟩⟩, .regular ⟨.polynomial 41,[72, 19, 14, 71, 81, 70, 38],⟨areaIndex (5,8,9),true,(16311/100000)⟩⟩,
   .regular ⟨.polynomial 42,[81, 96, 102, 38, 17, 6, 63],⟨areaIndex (5,7,9),true,(102257/1000000)⟩⟩, .regular ⟨.polynomial 43,[11, 0, 76, 39, 82, 29, 41],⟨areaIndex (4,7,9),true,(39657/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(39657/250000)⟩, ⟨areaIndex (5,7,9),true,(102257/1000000)⟩, ⟨areaIndex (5,8,9),true,(16311/100000)⟩,
   ⟨areaIndex (3,5,7),true,(84051/500000)⟩, ⟨areaIndex (2,3,7),true,(1457/15625)⟩, ⟨areaIndex (5,7,9),true,(25191/250000)⟩,
   ⟨areaIndex (0,3,8),true,(20409/200000)⟩, ⟨areaIndex (1,7,9),true,(19801/200000)⟩, ⟨areaIndex (4,7,9),true,(72467/500000)⟩,
   ⟨areaIndex (0,8,9),true,(166471/1000000)⟩, ⟨areaIndex (0,3,7),true,(165871/1000000)⟩, ⟨areaIndex (0,3,9),true,(48887/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 44,[34, 10, 92],⟨areaIndex (0,1,3),true,(187931/500000)⟩⟩, .regular ⟨.polynomial 10,[7, 103, 77],⟨areaIndex (0,3,4),true,(57609/200000)⟩⟩,
   .regular ⟨.polynomial 45,[104, 11, 73],⟨areaIndex (0,4,9),true,(352471/1000000)⟩⟩, .regular ⟨.polynomial 46,[94, 10, 3],⟨areaIndex (1,4,9),true,(350633/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[85, 44, 5],⟨areaIndex (2,5,9),true,(31239/100000)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (0,1,3),false,(142391/200000)⟩⟩,
   .regular ⟨.polynomial 14,[29],⟨areaIndex (0,1,4),false,(84783/125000)⟩⟩, .regular ⟨.polynomial 16,[2],⟨areaIndex (4,5,9),false,(68761/100000)⟩⟩,
   .regular ⟨.polynomial 47,[26],⟨areaIndex (1,2,5),true,(129421/1000000)⟩⟩, .regular ⟨.polynomial 18,[21],⟨areaIndex (2,4,5),false,(855847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[4, 102, 20, 44, 36, 105, 94],⟨areaIndex (2,7,9),true,(1882/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[4, 101, 113, 44, 80, 74],⟨areaIndex (1,2,8),false,(130359/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(130359/200000)⟩, ⟨areaIndex (2,7,9),true,(1882/15625)⟩, ⟨areaIndex (2,4,5),false,(855847/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(129421/1000000)⟩, ⟨areaIndex (4,5,9),false,(68761/100000)⟩, ⟨areaIndex (0,1,4),false,(84783/125000)⟩,
   ⟨areaIndex (0,1,3),false,(142391/200000)⟩, ⟨areaIndex (2,5,9),true,(31239/100000)⟩, ⟨areaIndex (1,4,9),true,(350633/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(352471/1000000)⟩, ⟨areaIndex (0,3,4),true,(57609/200000)⟩, ⟨areaIndex (0,1,3),true,(187931/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[5, 102, 114, 45, 122, 36],⟨areaIndex (2,4,8),true,(34327/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[6, 103, 115, 46, 32, 4, 3],⟨areaIndex (2,5,8),false,(117897/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[7, 104, 116, 47, 25, 30, 89],⟨areaIndex (3,8,9),true,(113109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[8, 105, 117, 48, 12, 11],⟨areaIndex (4,8,9),true,(19281/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[83, 23, 114, 50, 14, 39, 91],⟨areaIndex (3,4,7),true,(142567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[83, 21, 27, 125, 117, 39, 91],⟨areaIndex (5,7,8),true,(65973/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,0,5, true⟩,[6, 97, 107, 114, 130, 37, 118],⟨areaIndex (0,5,7),true,(47107/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[61, 22, 100, 23, 134, 18, 131],⟨areaIndex (0,1,7),true,(25897/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[10, 93, 42, 7, 135, 48, 132],⟨areaIndex (0,1,8),true,(45901/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 3, 100, 102, 104, 8],⟨areaIndex (2,4,7),true,(131151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 4, 101, 103, 106, 37, 7],⟨areaIndex (3,7,9),true,(57411/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[15, 25, 7, 96, 48, 4, 121],⟨areaIndex (0,7,8),true,(144317/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(144317/1000000)⟩, ⟨areaIndex (3,7,9),true,(57411/500000)⟩, ⟨areaIndex (2,4,7),true,(131151/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(45901/250000)⟩, ⟨areaIndex (0,1,7),true,(25897/200000)⟩, ⟨areaIndex (0,5,7),true,(47107/500000)⟩,
   ⟨areaIndex (5,7,8),true,(65973/500000)⟩, ⟨areaIndex (3,4,7),true,(142567/1000000)⟩, ⟨areaIndex (4,8,9),true,(19281/200000)⟩,
   ⟨areaIndex (3,8,9),true,(113109/1000000)⟩, ⟨areaIndex (2,5,8),false,(117897/200000)⟩, ⟨areaIndex (2,4,8),true,(34327/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 19,[3, 126, 114],⟨areaIndex (0,1,4),true,(92401/250000)⟩⟩, .regular ⟨.polynomial 20,[133, 1, 104],⟨areaIndex (0,2,8),true,(330317/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[134, 124, 15],⟨areaIndex (0,2,9),true,(19153/62500)⟩⟩, .regular ⟨.polynomial 22,[129, 3, 99],⟨areaIndex (0,4,7),true,(330317/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[130, 37, 12],⟨areaIndex (0,4,9),true,(88969/250000)⟩⟩, .regular ⟨.polynomial 23,[125, 120, 7],⟨areaIndex (1,2,4),true,(317151/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[122, 121, 13],⟨areaIndex (1,3,4),true,(328567/1000000)⟩⟩, .regular ⟨.polynomial 25,[112, 110, 13],⟨areaIndex (2,5,8),true,(158973/500000)⟩⟩,
   .regular ⟨.polynomial 26,[113, 21, 33],⟨areaIndex (2,5,9),true,(63141/200000)⟩⟩, .regular ⟨.polynomial 27,[106, 105, 15],⟨areaIndex (4,5,7),true,(158973/500000)⟩⟩,
   .regular ⟨.polynomial 28,[149, 138, 146, 144, 27],⟨areaIndex (0,2,5),true,(107909/1000000)⟩⟩, .regular ⟨.polynomial 49,[100, 77, 0, 47, 118],⟨areaIndex (0,2,3),false,(893461/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(893461/1000000)⟩, ⟨areaIndex (0,2,5),true,(107909/1000000)⟩, ⟨areaIndex (4,5,7),true,(158973/500000)⟩,
   ⟨areaIndex (2,5,9),true,(63141/200000)⟩, ⟨areaIndex (2,5,8),true,(158973/500000)⟩, ⟨areaIndex (1,3,4),true,(328567/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(317151/1000000)⟩, ⟨areaIndex (0,4,9),true,(88969/250000)⟩, ⟨areaIndex (0,4,7),true,(330317/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(19153/62500)⟩, ⟨areaIndex (0,2,8),true,(330317/1000000)⟩, ⟨areaIndex (0,1,4),true,(92401/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 29,[6, 120, 131, 48, 80],⟨areaIndex (1,2,3),true,(701/5000)⟩⟩, .regular ⟨.polynomial 30,[49, 4, 121, 120, 79],⟨areaIndex (2,4,9),true,(152637/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[1, 113, 7, 122, 79],⟨areaIndex (1,3,9),true,(35617/250000)⟩⟩, .regular ⟨.polynomial 5,[149, 129, 141, 9, 32],⟨areaIndex (2,4,8),true,(138643/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[142, 36, 11, 130, 33],⟨areaIndex (4,8,9),true,(12109/125000)⟩⟩, .regular ⟨.polynomial 33,[124, 116, 3, 118, 33],⟨areaIndex (2,3,4),true,(155797/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[15, 117, 13, 126, 86],⟨areaIndex (0,3,9),true,(100647/500000)⟩⟩, .regular ⟨.polynomial 35,[1, 141, 118, 151, 127, 15, 87],⟨areaIndex (0,3,7),true,(35201/200000)⟩⟩,
   .regular ⟨.polynomial 36,[119, 18, 6, 50, 128, 146, 85],⟨areaIndex (0,8,9),true,(44889/250000)⟩⟩, .regular ⟨.polynomial 38,[120, 141, 7, 137, 129, 136, 86],⟨areaIndex (1,7,9),true,(102919/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[152, 6, 120, 156, 146, 4, 36],⟨areaIndex (0,3,8),true,(6713/62500)⟩⟩, .regular ⟨.polynomial 7,[28, 9, 145, 130, 146, 25, 112],⟨areaIndex (5,7,9),true,(103359/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(103359/1000000)⟩, ⟨areaIndex (0,3,8),true,(6713/62500)⟩, ⟨areaIndex (1,7,9),true,(102919/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(44889/250000)⟩, ⟨areaIndex (0,3,7),true,(35201/200000)⟩, ⟨areaIndex (0,3,9),true,(100647/500000)⟩,
   ⟨areaIndex (2,3,4),true,(155797/1000000)⟩, ⟨areaIndex (4,8,9),true,(12109/125000)⟩, ⟨areaIndex (2,4,8),true,(138643/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(35617/250000)⟩, ⟨areaIndex (2,4,9),true,(152637/1000000)⟩, ⟨areaIndex (1,2,3),true,(701/5000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 39,[125, 37, 63, 26, 123, 129, 40],⟨areaIndex (2,3,7),true,(12717/125000)⟩⟩, .regular ⟨.polynomial 40,[7, 1, 124, 130, 133, 15, 93],⟨areaIndex (3,5,7),true,(177519/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[125, 18, 12, 124, 134, 123, 91],⟨areaIndex (5,8,9),true,(34257/200000)⟩⟩, .regular ⟨.polynomial 42,[134, 149, 155, 40, 16, 51, 116],⟨areaIndex (5,7,9),true,(21067/200000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 0, 129, 41, 135, 29, 94],⟨areaIndex (4,7,9),true,(44973/250000)⟩⟩, .regular ⟨.polynomial 44,[33, 9, 145],⟨areaIndex (0,1,3),true,(39849/100000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 156, 130],⟨areaIndex (0,3,4),true,(9169/31250)⟩⟩, .regular ⟨.polynomial 45,[157, 10, 14],⟨areaIndex (0,4,9),true,(92357/250000)⟩⟩,
   .regular ⟨.polynomial 46,[147, 10, 3],⟨areaIndex (1,4,9),true,(375811/1000000)⟩⟩, .regular ⟨.polynomial 12,[138, 46, 5],⟨areaIndex (2,5,9),true,(318783/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[3],⟨areaIndex (0,1,3),false,(22081/31250)⟩⟩, .regular ⟨.polynomial 14,[28],⟨areaIndex (0,1,4),false,(671433/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(671433/1000000)⟩, ⟨areaIndex (0,1,3),false,(22081/31250)⟩, ⟨areaIndex (2,5,9),true,(318783/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(375811/1000000)⟩, ⟨areaIndex (0,4,9),true,(92357/250000)⟩, ⟨areaIndex (0,3,4),true,(9169/31250)⟩,
   ⟨areaIndex (0,1,3),true,(39849/100000)⟩, ⟨areaIndex (4,7,9),true,(44973/250000)⟩, ⟨areaIndex (5,7,9),true,(21067/200000)⟩,
   ⟨areaIndex (5,8,9),true,(34257/200000)⟩, ⟨areaIndex (3,5,7),true,(177519/1000000)⟩, ⟨areaIndex (2,3,7),true,(12717/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 16,[2],⟨areaIndex (4,5,9),false,(681217/1000000)⟩⟩, .regular ⟨.polynomial 47,[24],⟨areaIndex (1,2,5),true,(701/5000)⟩⟩,
   .regular ⟨.polynomial 18,[20],⟨areaIndex (2,4,5),false,(844203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[4, 155, 19, 43, 36, 158, 147],⟨areaIndex (2,7,9),true,(121093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[4, 154, 166, 43, 4],⟨areaIndex (0,1,8),false,(485433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[5, 155, 167, 44, 134, 128],⟨areaIndex (1,2,8),false,(650533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[6, 156, 168, 45, 176, 36],⟨areaIndex (2,4,8),true,(70027/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[7, 157, 169, 46, 32, 5, 4],⟨areaIndex (2,5,8),false,(575977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[8, 158, 170, 47, 25, 29, 143],⟨areaIndex (3,8,9),true,(114851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[9, 159, 171, 48, 13, 12],⟨areaIndex (4,8,9),true,(51611/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[137, 24, 168, 50, 15, 39, 145],⟨areaIndex (3,4,7),true,(2899/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[35, 22, 27, 179, 171, 39, 145],⟨areaIndex (5,7,8),true,(4291/31250)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(4291/31250)⟩, ⟨areaIndex (3,4,7),true,(2899/20000)⟩, ⟨areaIndex (4,8,9),true,(51611/500000)⟩,
   ⟨areaIndex (3,8,9),true,(114851/1000000)⟩, ⟨areaIndex (2,5,8),false,(575977/1000000)⟩, ⟨areaIndex (2,4,8),true,(70027/500000)⟩,
   ⟨areaIndex (1,2,8),false,(650533/1000000)⟩, ⟨areaIndex (0,1,8),false,(485433/1000000)⟩, ⟨areaIndex (2,7,9),true,(121093/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(844203/1000000)⟩, ⟨areaIndex (1,2,5),true,(701/5000)⟩, ⟨areaIndex (4,5,9),false,(681217/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,0,5, true⟩,[6, 151, 161, 168, 184, 37, 172],⟨areaIndex (0,5,7),true,(95131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[115, 23, 154, 24, 188, 19, 185],⟨areaIndex (0,1,7),true,(33101/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[11, 40, 155, 52, 184, 39],⟨areaIndex (0,2,7),true,(93217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[12, 148, 43, 8, 190, 50, 187],⟨areaIndex (0,1,8),true,(7887/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 4, 155, 157, 159, 9],⟨areaIndex (2,4,7),true,(13467/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 5, 156, 158, 161, 92, 8],⟨areaIndex (3,7,9),true,(23123/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[17, 27, 8, 151, 50, 5, 176],⟨areaIndex (0,7,8),true,(152993/1000000)⟩⟩, .regular ⟨.polynomial 51,[5, 35, 171],⟨areaIndex (0,1,3),true,(401409/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 182, 170],⟨areaIndex (0,1,4),true,(15327/40000)⟩⟩, .regular ⟨.polynomial 20,[6, 2, 160],⟨areaIndex (0,2,8),true,(33921/100000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 180, 18],⟨areaIndex (0,2,9),true,(30731/100000)⟩⟩, .regular ⟨.polynomial 22,[185, 4, 155],⟨areaIndex (0,4,7),true,(338993/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(338993/1000000)⟩, ⟨areaIndex (0,2,9),true,(30731/100000)⟩, ⟨areaIndex (0,2,8),true,(33921/100000)⟩,
   ⟨areaIndex (0,1,4),true,(15327/40000)⟩, ⟨areaIndex (0,1,3),true,(401409/1000000)⟩, ⟨areaIndex (0,7,8),true,(152993/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(23123/200000)⟩, ⟨areaIndex (2,4,7),true,(13467/100000)⟩, ⟨areaIndex (0,1,8),true,(7887/40000)⟩,
   ⟨areaIndex (0,2,7),true,(93217/1000000)⟩, ⟨areaIndex (0,1,7),true,(33101/250000)⟩, ⟨areaIndex (0,5,7),true,(95131/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 48,[186, 39, 14],⟨areaIndex (0,4,9),true,(187889/500000)⟩⟩, .regular ⟨.polynomial 23,[181, 176, 8],⟨areaIndex (1,2,4),true,(32067/100000)⟩⟩,
   .regular ⟨.polynomial 24,[178, 177, 15],⟨areaIndex (1,3,4),true,(6619/20000)⟩⟩, .regular ⟨.polynomial 25,[168, 166, 15],⟨areaIndex (2,5,8),true,(20207/62500)⟩⟩,
   .regular ⟨.polynomial 26,[169, 24, 36],⟨areaIndex (2,5,9),true,(79857/250000)⟩⟩, .regular ⟨.polynomial 27,[162, 161, 17],⟨areaIndex (4,5,7),true,(20207/62500)⟩⟩,
   .regular ⟨.polynomial 28,[205, 194, 202, 200, 30],⟨areaIndex (0,2,5),true,(109007/1000000)⟩⟩, .regular ⟨.polynomial 52,[11, 191, 203, 44, 26],⟨areaIndex (0,3,5),true,(97479/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[157, 134, 1, 50, 175],⟨areaIndex (0,2,3),false,(222851/250000)⟩⟩, .regular ⟨.polynomial 53,[203, 174, 2, 16, 30],⟨areaIndex (0,2,7),true,(46921/500000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 178, 189, 52, 138],⟨areaIndex (1,2,3),true,(18101/125000)⟩⟩, .regular ⟨.polynomial 30,[53, 6, 179, 178, 137],⟨areaIndex (2,4,9),true,(7927/50000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(7927/50000)⟩, ⟨areaIndex (1,2,3),true,(18101/125000)⟩, ⟨areaIndex (0,2,7),true,(46921/500000)⟩,
   ⟨areaIndex (0,2,3),false,(222851/250000)⟩, ⟨areaIndex (0,3,5),true,(97479/1000000)⟩, ⟨areaIndex (0,2,5),true,(109007/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(20207/62500)⟩, ⟨areaIndex (2,5,9),true,(79857/250000)⟩, ⟨areaIndex (2,5,8),true,(20207/62500)⟩,
   ⟨areaIndex (1,3,4),true,(6619/20000)⟩, ⟨areaIndex (1,2,4),true,(32067/100000)⟩, ⟨areaIndex (0,4,9),true,(187889/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 31,[1, 171, 9, 180, 137],⟨areaIndex (1,3,9),true,(144593/1000000)⟩⟩, .regular ⟨.polynomial 5,[207, 187, 199, 11, 37],⟨areaIndex (2,4,8),true,(140541/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[200, 41, 13, 188, 38],⟨areaIndex (4,8,9),true,(52051/500000)⟩⟩, .regular ⟨.polynomial 33,[182, 174, 3, 176, 38],⟨areaIndex (2,3,4),true,(39919/250000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 175, 15, 184, 144],⟨areaIndex (0,3,9),true,(41521/200000)⟩⟩, .regular ⟨.polynomial 35,[1, 199, 176, 7, 185, 17, 145],⟨areaIndex (0,3,7),true,(45019/250000)⟩⟩,
   .regular ⟨.polynomial 36,[177, 20, 6, 55, 186, 204, 143],⟨areaIndex (0,8,9),true,(93503/500000)⟩⟩, .regular ⟨.polynomial 38,[178, 199, 7, 195, 187, 194, 144],⟨areaIndex (1,7,9),true,(104713/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[12, 6, 178, 214, 204, 4, 41],⟨areaIndex (0,3,8),true,(110271/1000000)⟩⟩, .regular ⟨.polynomial 39,[182, 41, 120, 28, 180, 186, 44],⟨areaIndex (2,3,7),true,(52023/500000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 54, 181, 187, 190, 16, 150],⟨areaIndex (3,5,7),true,(181491/1000000)⟩⟩, .regular ⟨.polynomial 41,[182, 19, 11, 181, 191, 180, 148],⟨areaIndex (5,8,9),true,(174709/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(174709/1000000)⟩, ⟨areaIndex (3,5,7),true,(181491/1000000)⟩, ⟨areaIndex (2,3,7),true,(52023/500000)⟩,
   ⟨areaIndex (0,3,8),true,(110271/1000000)⟩, ⟨areaIndex (1,7,9),true,(104713/1000000)⟩, ⟨areaIndex (0,8,9),true,(93503/500000)⟩,
   ⟨areaIndex (0,3,7),true,(45019/250000)⟩, ⟨areaIndex (0,3,9),true,(41521/200000)⟩, ⟨areaIndex (2,3,4),true,(39919/250000)⟩,
   ⟨areaIndex (4,8,9),true,(52051/500000)⟩, ⟨areaIndex (2,4,8),true,(140541/1000000)⟩, ⟨areaIndex (1,3,9),true,(144593/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 42,[191, 206, 212, 44, 17, 55, 173],⟨areaIndex (5,7,9),true,(10823/100000)⟩⟩, .regular ⟨.polynomial 43,[9, 0, 186, 45, 192, 31, 151],⟨areaIndex (4,7,9),true,(182113/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[36, 8, 202],⟨areaIndex (0,1,3),true,(10137/25000)⟩⟩, .regular ⟨.polynomial 54,[17, 209, 47],⟨areaIndex (0,2,9),true,(61587/200000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 214, 188],⟨areaIndex (0,3,4),true,(296271/1000000)⟩⟩, .regular ⟨.polynomial 45,[215, 10, 14],⟨areaIndex (0,4,9),true,(96027/250000)⟩⟩,
   .regular ⟨.polynomial 46,[205, 10, 4],⟨areaIndex (1,4,9),true,(189913/500000)⟩⟩, .regular ⟨.polynomial 12,[196, 51, 6],⟨areaIndex (2,5,9),true,(322323/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[3],⟨areaIndex (0,1,3),false,(703729/1000000)⟩⟩, .regular ⟨.polynomial 14,[30],⟨areaIndex (0,1,4),false,(13381/20000)⟩⟩,
   .regular ⟨.polynomial 16,[2],⟨areaIndex (4,5,9),false,(677677/1000000)⟩⟩, .regular ⟨.polynomial 47,[24],⟨areaIndex (1,2,5),true,(18101/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(18101/125000)⟩, ⟨areaIndex (4,5,9),false,(677677/1000000)⟩, ⟨areaIndex (0,1,4),false,(13381/20000)⟩,
   ⟨areaIndex (0,1,3),false,(703729/1000000)⟩, ⟨areaIndex (2,5,9),true,(322323/1000000)⟩, ⟨areaIndex (1,4,9),true,(189913/500000)⟩,
   ⟨areaIndex (0,4,9),true,(96027/250000)⟩, ⟨areaIndex (0,3,4),true,(296271/1000000)⟩, ⟨areaIndex (0,2,9),true,(61587/200000)⟩,
   ⟨areaIndex (0,1,3),true,(10137/25000)⟩, ⟨areaIndex (4,7,9),true,(182113/1000000)⟩, ⟨areaIndex (5,7,9),true,(10823/100000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 18,[20],⟨areaIndex (2,4,5),false,(210081/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[4, 213, 19, 47, 9, 216, 205],⟨areaIndex (2,7,9),true,(30351/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[4, 212, 224, 46, 4],⟨areaIndex (0,1,8),false,(9661/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[5, 213, 225, 47, 192, 186],⟨areaIndex (1,2,8),false,(325043/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[6, 214, 226, 48, 234, 38],⟨areaIndex (2,4,8),true,(70521/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[7, 215, 227, 49, 34, 5, 4],⟨areaIndex (2,5,8),false,(142857/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[8, 216, 228, 50, 25, 29, 201],⟨areaIndex (3,8,9),true,(58051/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[9, 217, 229, 51, 13, 12],⟨areaIndex (4,8,9),true,(106189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[195, 24, 226, 54, 15, 41, 203],⟨areaIndex (3,4,7),true,(73013/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[36, 23, 27, 35, 229, 41, 203],⟨areaIndex (5,7,8),true,(69763/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,0,5, true⟩,[6, 209, 219, 226, 242, 39, 230],⟨areaIndex (0,5,7),true,(95289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[173, 24, 212, 25, 246, 20, 243],⟨areaIndex (0,1,7),true,(66653/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(66653/500000)⟩, ⟨areaIndex (0,5,7),true,(95289/1000000)⟩, ⟨areaIndex (5,7,8),true,(69763/500000)⟩,
   ⟨areaIndex (3,4,7),true,(73013/500000)⟩, ⟨areaIndex (4,8,9),true,(106189/1000000)⟩, ⟨areaIndex (3,8,9),true,(58051/500000)⟩,
   ⟨areaIndex (2,5,8),false,(142857/250000)⟩, ⟨areaIndex (2,4,8),true,(70521/500000)⟩, ⟨areaIndex (1,2,8),false,(325043/500000)⟩,
   ⟨areaIndex (0,1,8),false,(9661/20000)⟩, ⟨areaIndex (2,7,9),true,(30351/250000)⟩, ⟨areaIndex (2,4,5),false,(210081/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[11, 42, 213, 55, 242, 41],⟨areaIndex (0,2,7),true,(3771/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[12, 206, 45, 8, 248, 52, 245],⟨areaIndex (0,1,8),true,(204643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 4, 213, 215, 217, 9],⟨areaIndex (2,4,7),true,(135903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 5, 214, 216, 219, 150, 8],⟨areaIndex (3,7,9),true,(115999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[17, 28, 8, 209, 52, 5, 234],⟨areaIndex (0,7,8),true,(156777/1000000)⟩⟩, .regular ⟨.polynomial 51,[5, 35, 229],⟨areaIndex (0,1,3),true,(203191/500000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 240, 228],⟨areaIndex (0,1,4),true,(390643/1000000)⟩⟩, .regular ⟨.polynomial 20,[6, 2, 218],⟨areaIndex (0,2,8),true,(86013/250000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 238, 18],⟨areaIndex (0,2,9),true,(308679/1000000)⟩⟩, .regular ⟨.polynomial 22,[243, 4, 213],⟨areaIndex (0,4,7),true,(342777/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[244, 39, 14],⟨areaIndex (0,4,9),true,(77239/200000)⟩⟩, .regular ⟨.polynomial 23,[239, 234, 8],⟨areaIndex (1,2,4),true,(321903/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(321903/1000000)⟩, ⟨areaIndex (0,4,9),true,(77239/200000)⟩, ⟨areaIndex (0,4,7),true,(342777/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(308679/1000000)⟩, ⟨areaIndex (0,2,8),true,(86013/250000)⟩, ⟨areaIndex (0,1,4),true,(390643/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(203191/500000)⟩, ⟨areaIndex (0,7,8),true,(156777/1000000)⟩, ⟨areaIndex (3,7,9),true,(115999/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(135903/1000000)⟩, ⟨areaIndex (0,1,8),true,(204643/1000000)⟩, ⟨areaIndex (0,2,7),true,(3771/40000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 24,[236, 235, 15],⟨areaIndex (1,3,4),true,(166013/500000)⟩⟩, .regular ⟨.polynomial 25,[226, 224, 15],⟨areaIndex (2,5,8),true,(162763/500000)⟩⟩,
   .regular ⟨.polynomial 26,[227, 24, 37],⟨areaIndex (2,5,9),true,(161317/500000)⟩⟩, .regular ⟨.polynomial 27,[220, 219, 17],⟨areaIndex (4,5,7),true,(162763/500000)⟩⟩,
   .regular ⟨.polynomial 55,[221, 20, 40],⟨areaIndex (4,5,9),true,(186949/500000)⟩⟩, .regular ⟨.polynomial 28,[264, 253, 261, 259, 31],⟨areaIndex (0,2,5),true,(21879/200000)⟩⟩,
   .regular ⟨.polynomial 52,[12, 250, 262, 45, 27],⟨areaIndex (0,3,5),true,(99469/1000000)⟩⟩, .regular ⟨.polynomial 49,[216, 193, 1, 51, 234],⟨areaIndex (0,2,3),false,(178141/200000)⟩⟩,
   .regular ⟨.polynomial 53,[262, 233, 2, 17, 31],⟨areaIndex (0,2,7),true,(47249/500000)⟩⟩, .regular ⟨.polynomial 29,[9, 237, 248, 53, 197],⟨areaIndex (1,2,3),true,(73181/500000)⟩⟩,
   .regular ⟨.polynomial 30,[54, 7, 238, 237, 196],⟨areaIndex (2,4,9),true,(160969/1000000)⟩⟩, .regular ⟨.polynomial 31,[1, 230, 10, 239, 196],⟨areaIndex (1,3,9),true,(9087/62500)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(9087/62500)⟩, ⟨areaIndex (2,4,9),true,(160969/1000000)⟩, ⟨areaIndex (1,2,3),true,(73181/500000)⟩,
   ⟨areaIndex (0,2,7),true,(47249/500000)⟩, ⟨areaIndex (0,2,3),false,(178141/200000)⟩, ⟨areaIndex (0,3,5),true,(99469/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(21879/200000)⟩, ⟨areaIndex (4,5,9),true,(186949/500000)⟩, ⟨areaIndex (4,5,7),true,(162763/500000)⟩,
   ⟨areaIndex (2,5,9),true,(161317/500000)⟩, ⟨areaIndex (2,5,8),true,(162763/500000)⟩, ⟨areaIndex (1,3,4),true,(166013/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 5,[266, 246, 258, 12, 38],⟨areaIndex (2,4,8),true,(141213/1000000)⟩⟩, .regular ⟨.polynomial 50,[259, 42, 14, 247, 39],⟨areaIndex (4,8,9),true,(106479/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[241, 233, 3, 235, 39],⟨areaIndex (2,3,4),true,(161511/1000000)⟩⟩, .regular ⟨.polynomial 34,[18, 234, 16, 243, 203],⟨areaIndex (0,3,9),true,(211187/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[244, 11, 13, 235, 204],⟨areaIndex (3,5,9),true,(211691/1000000)⟩⟩, .regular ⟨.polynomial 35,[2, 259, 236, 8, 245, 19, 205],⟨areaIndex (0,3,7),true,(181983/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[237, 22, 7, 57, 246, 264, 203],⟨areaIndex (0,8,9),true,(47709/250000)⟩⟩, .regular ⟨.polynomial 38,[238, 259, 8, 255, 247, 254, 204],⟨areaIndex (1,7,9),true,(105451/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[13, 7, 238, 274, 264, 5, 43],⟨areaIndex (0,3,8),true,(27849/250000)⟩⟩, .regular ⟨.polynomial 39,[242, 43, 4, 30, 240, 246, 46],⟨areaIndex (2,3,7),true,(105197/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 57, 241, 247, 250, 18, 210],⟨areaIndex (3,5,7),true,(46081/250000)⟩⟩, .regular ⟨.polynomial 41,[242, 21, 12, 241, 251, 240, 208],⟨areaIndex (5,8,9),true,(176121/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(176121/1000000)⟩, ⟨areaIndex (3,5,7),true,(46081/250000)⟩, ⟨areaIndex (2,3,7),true,(105197/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(27849/250000)⟩, ⟨areaIndex (1,7,9),true,(105451/1000000)⟩, ⟨areaIndex (0,8,9),true,(47709/250000)⟩,
   ⟨areaIndex (0,3,7),true,(181983/1000000)⟩, ⟨areaIndex (3,5,9),true,(211691/1000000)⟩, ⟨areaIndex (0,3,9),true,(211187/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(161511/1000000)⟩, ⟨areaIndex (4,8,9),true,(106479/1000000)⟩, ⟨areaIndex (2,4,8),true,(141213/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 42,[251, 266, 272, 46, 18, 58, 233],⟨areaIndex (5,7,9),true,(108617/1000000)⟩⟩, .regular ⟨.polynomial 43,[10, 0, 246, 47, 252, 33, 211],⟨areaIndex (4,7,9),true,(36593/200000)⟩⟩,
   .regular ⟨.polynomial 44,[38, 8, 262],⟨areaIndex (0,1,3),true,(408289/1000000)⟩⟩, .regular ⟨.polynomial 54,[18, 269, 49],⟨areaIndex (0,2,9),true,(154451/500000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 274, 248],⟨areaIndex (0,3,4),true,(74349/250000)⟩⟩, .regular ⟨.polynomial 45,[275, 10, 15],⟨areaIndex (0,4,9),true,(78063/200000)⟩⟩,
   .regular ⟨.polynomial 46,[265, 10, 4],⟨areaIndex (1,4,9),true,(47677/125000)⟩⟩, .regular ⟨.polynomial 12,[256, 53, 6],⟨areaIndex (2,5,9),true,(323021/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[3],⟨areaIndex (0,1,3),false,(175651/250000)⟩⟩, .regular ⟨.polynomial 14,[32],⟨areaIndex (0,1,4),false,(333987/500000)⟩⟩,
   .regular ⟨.polynomial 16,[2],⟨areaIndex (4,5,9),false,(676979/1000000)⟩⟩, .regular ⟨.polynomial 47,[25],⟨areaIndex (1,2,5),true,(73181/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(73181/500000)⟩, ⟨areaIndex (4,5,9),false,(676979/1000000)⟩, ⟨areaIndex (0,1,4),false,(333987/500000)⟩,
   ⟨areaIndex (0,1,3),false,(175651/250000)⟩, ⟨areaIndex (2,5,9),true,(323021/1000000)⟩, ⟨areaIndex (1,4,9),true,(47677/125000)⟩,
   ⟨areaIndex (0,4,9),true,(78063/200000)⟩, ⟨areaIndex (0,3,4),true,(74349/250000)⟩, ⟨areaIndex (0,2,9),true,(154451/500000)⟩,
   ⟨areaIndex (0,1,3),true,(408289/1000000)⟩, ⟨areaIndex (4,7,9),true,(36593/200000)⟩, ⟨areaIndex (5,7,9),true,(108617/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 18,[21],⟨areaIndex (2,4,5),false,(838489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[4, 273, 19, 49, 9, 276, 265],⟨areaIndex (2,7,9),true,(121577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[4, 272, 284, 48, 4],⟨areaIndex (0,1,8),false,(240987/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[5, 273, 285, 49, 252, 246],⟨areaIndex (1,2,8),false,(649883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[6, 274, 286, 50, 294, 40],⟨areaIndex (2,4,8),true,(141441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[7, 275, 287, 51, 35, 5, 4],⟨areaIndex (2,5,8),false,(569401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[8, 276, 288, 52, 26, 30, 261],⟨areaIndex (3,8,9),true,(116749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[9, 277, 289, 53, 13, 12],⟨areaIndex (4,8,9),true,(21489/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[255, 24, 286, 56, 15, 43, 263],⟨areaIndex (3,4,7),true,(36619/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[37, 23, 27, 36, 289, 43, 263],⟨areaIndex (5,7,8),true,(35127/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,0,5, true⟩,[6, 269, 279, 286, 302, 40, 290],⟨areaIndex (0,5,7),true,(47673/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[233, 24, 272, 25, 306, 20, 303],⟨areaIndex (0,1,7),true,(33417/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(33417/250000)⟩, ⟨areaIndex (0,5,7),true,(47673/500000)⟩, ⟨areaIndex (5,7,8),true,(35127/250000)⟩,
   ⟨areaIndex (3,4,7),true,(36619/250000)⟩, ⟨areaIndex (4,8,9),true,(21489/200000)⟩, ⟨areaIndex (3,8,9),true,(116749/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(569401/1000000)⟩, ⟨areaIndex (2,4,8),true,(141441/1000000)⟩, ⟨areaIndex (1,2,8),false,(649883/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(240987/500000)⟩, ⟨areaIndex (2,7,9),true,(121577/1000000)⟩, ⟨areaIndex (2,4,5),false,(838489/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[11, 44, 273, 57, 302, 42],⟨areaIndex (0,2,7),true,(18941/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[12, 266, 47, 8, 308, 54, 305],⟨areaIndex (0,1,8),true,(208553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 4, 273, 275, 277, 9],⟨areaIndex (2,4,7),true,(34113/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 5, 274, 276, 279, 34, 8],⟨areaIndex (3,7,9),true,(14533/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[17, 28, 8, 269, 54, 5, 294],⟨areaIndex (0,7,8),true,(158353/1000000)⟩⟩, .regular ⟨.polynomial 51,[5, 35, 289],⟨areaIndex (0,1,3),true,(408651/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 300, 288],⟨areaIndex (0,1,4),true,(394553/1000000)⟩⟩, .regular ⟨.polynomial 20,[6, 2, 278],⟨areaIndex (0,2,8),true,(173029/500000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 298, 18],⟨areaIndex (0,2,9),true,(154641/500000)⟩⟩, .regular ⟨.polynomial 22,[303, 4, 273],⟨areaIndex (0,4,7),true,(344353/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[304, 39, 14],⟨areaIndex (0,4,9),true,(391281/1000000)⟩⟩, .regular ⟨.polynomial 23,[299, 294, 8],⟨areaIndex (1,2,4),true,(80613/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(80613/250000)⟩, ⟨areaIndex (0,4,9),true,(391281/1000000)⟩, ⟨areaIndex (0,4,7),true,(344353/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(154641/500000)⟩, ⟨areaIndex (0,2,8),true,(173029/500000)⟩, ⟨areaIndex (0,1,4),true,(394553/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(408651/1000000)⟩, ⟨areaIndex (0,7,8),true,(158353/1000000)⟩, ⟨areaIndex (3,7,9),true,(14533/125000)⟩,
   ⟨areaIndex (2,4,7),true,(34113/250000)⟩, ⟨areaIndex (0,1,8),true,(208553/1000000)⟩, ⟨areaIndex (0,2,7),true,(18941/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 24,[296, 295, 15],⟨areaIndex (1,3,4),true,(83119/250000)⟩⟩, .regular ⟨.polynomial 25,[286, 284, 15],⟨areaIndex (2,5,8),true,(81627/250000)⟩⟩,
   .regular ⟨.polynomial 26,[287, 24, 37],⟨areaIndex (2,5,9),true,(161597/500000)⟩⟩, .regular ⟨.polynomial 27,[280, 279, 17],⟨areaIndex (4,5,7),true,(81627/250000)⟩⟩,
   .regular ⟨.polynomial 55,[281, 20, 40],⟨areaIndex (4,5,9),true,(188283/500000)⟩⟩, .regular ⟨.polynomial 28,[324, 313, 321, 319, 31],⟨areaIndex (0,2,5),true,(109571/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[12, 310, 322, 45, 27],⟨areaIndex (0,3,5),true,(50173/500000)⟩⟩, .regular ⟨.polynomial 53,[321, 292, 1, 16, 30],⟨areaIndex (0,2,7),true,(18961/200000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 296, 307, 53, 256],⟨areaIndex (1,2,3),true,(73543/500000)⟩⟩, .regular ⟨.polynomial 30,[54, 6, 297, 296, 255],⟨areaIndex (2,4,9),true,(32383/200000)⟩⟩,
   .regular ⟨.polynomial 31,[1, 289, 9, 298, 255],⟨areaIndex (1,3,9),true,(145749/1000000)⟩⟩, .regular ⟨.polynomial 5,[325, 305, 317, 11, 37],⟨areaIndex (2,4,8),true,(141517/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(141517/1000000)⟩, ⟨areaIndex (1,3,9),true,(145749/1000000)⟩, ⟨areaIndex (2,4,9),true,(32383/200000)⟩,
   ⟨areaIndex (1,2,3),true,(73543/500000)⟩, ⟨areaIndex (0,2,7),true,(18961/200000)⟩, ⟨areaIndex (0,3,5),true,(50173/500000)⟩,
   ⟨areaIndex (0,2,5),true,(109571/1000000)⟩, ⟨areaIndex (4,5,9),true,(188283/500000)⟩, ⟨areaIndex (4,5,7),true,(81627/250000)⟩,
   ⟨areaIndex (2,5,9),true,(161597/500000)⟩, ⟨areaIndex (2,5,8),true,(81627/250000)⟩, ⟨areaIndex (1,3,4),true,(83119/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 50,[318, 41, 13, 306, 38],⟨areaIndex (4,8,9),true,(5379/50000)⟩⟩, .regular ⟨.polynomial 33,[300, 292, 3, 294, 38],⟨areaIndex (2,3,4),true,(162067/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 293, 15, 302, 262],⟨areaIndex (0,3,9),true,(53229/250000)⟩⟩, .regular ⟨.polynomial 56,[303, 10, 12, 294, 263],⟨areaIndex (3,5,9),true,(3323/15625)⟩⟩,
   .regular ⟨.polynomial 35,[2, 318, 295, 8, 304, 18, 264],⟨areaIndex (0,3,7),true,(7309/40000)⟩⟩, .regular ⟨.polynomial 36,[296, 21, 7, 56, 305, 323, 262],⟨areaIndex (0,8,9),true,(96191/500000)⟩⟩,
   .regular ⟨.polynomial 38,[297, 318, 8, 314, 306, 313, 263],⟨areaIndex (1,7,9),true,(52869/500000)⟩⟩, .regular ⟨.polynomial 6,[12, 7, 297, 333, 323, 5, 42],⟨areaIndex (0,3,8),true,(22377/200000)⟩⟩,
   .regular ⟨.polynomial 39,[301, 42, 4, 29, 299, 305, 45],⟨areaIndex (2,3,7),true,(105747/1000000)⟩⟩, .regular ⟨.polynomial 40,[7, 56, 300, 306, 309, 17, 269],⟨areaIndex (3,5,7),true,(2891/15625)⟩⟩,
   .regular ⟨.polynomial 41,[301, 20, 12, 300, 310, 299, 267],⟨areaIndex (5,8,9),true,(88353/500000)⟩⟩, .regular ⟨.polynomial 42,[310, 325, 331, 45, 17, 57, 292],⟨areaIndex (5,7,9),true,(54389/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(54389/500000)⟩, ⟨areaIndex (5,8,9),true,(88353/500000)⟩, ⟨areaIndex (3,5,7),true,(2891/15625)⟩,
   ⟨areaIndex (2,3,7),true,(105747/1000000)⟩, ⟨areaIndex (0,3,8),true,(22377/200000)⟩, ⟨areaIndex (1,7,9),true,(52869/500000)⟩,
   ⟨areaIndex (0,8,9),true,(96191/500000)⟩, ⟨areaIndex (0,3,7),true,(7309/40000)⟩, ⟨areaIndex (3,5,9),true,(3323/15625)⟩,
   ⟨areaIndex (0,3,9),true,(53229/250000)⟩, ⟨areaIndex (2,3,4),true,(162067/1000000)⟩, ⟨areaIndex (4,8,9),true,(5379/50000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 43,[10, 0, 305, 46, 311, 32, 270],⟨areaIndex (4,7,9),true,(183407/1000000)⟩⟩, .regular ⟨.polynomial 44,[37, 8, 321],⟨areaIndex (0,1,3),true,(409393/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[295, 57, 271],⟨areaIndex (0,2,3),false,(890181/1000000)⟩⟩, .regular ⟨.polynomial 54,[19, 329, 49],⟨areaIndex (0,2,9),true,(154691/500000)⟩⟩,
   .regular ⟨.polynomial 10,[8, 334, 308],⟨areaIndex (0,3,4),true,(59577/200000)⟩⟩, .regular ⟨.polynomial 45,[335, 11, 16],⟨areaIndex (0,4,9),true,(196481/500000)⟩⟩,
   .regular ⟨.polynomial 46,[325, 11, 5],⟨areaIndex (1,4,9),true,(76429/200000)⟩⟩, .regular ⟨.polynomial 12,[316, 53, 7],⟨areaIndex (2,5,9),true,(64671/200000)⟩⟩,
   .regular ⟨.polynomial 13,[3],⟨areaIndex (0,1,3),false,(140423/200000)⟩⟩, .regular ⟨.polynomial 13,[7],⟨areaIndex (0,3,4),false,(590607/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[33],⟨areaIndex (0,1,4),false,(166881/250000)⟩⟩, .regular ⟨.polynomial 14,[40],⟨areaIndex (1,3,4),false,(605447/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(605447/1000000)⟩, ⟨areaIndex (0,1,4),false,(166881/250000)⟩, ⟨areaIndex (0,3,4),false,(590607/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(140423/200000)⟩, ⟨areaIndex (2,5,9),true,(64671/200000)⟩, ⟨areaIndex (1,4,9),true,(76429/200000)⟩,
   ⟨areaIndex (0,4,9),true,(196481/500000)⟩, ⟨areaIndex (0,3,4),true,(59577/200000)⟩, ⟨areaIndex (0,2,9),true,(154691/500000)⟩,
   ⟨areaIndex (0,2,3),false,(890181/1000000)⟩, ⟨areaIndex (0,1,3),true,(409393/1000000)⟩, ⟨areaIndex (4,7,9),true,(183407/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 16,[4],⟨areaIndex (4,5,9),false,(135329/200000)⟩⟩, .regular ⟨.polynomial 47,[28],⟨areaIndex (1,2,5),true,(73543/500000)⟩⟩,
   .regular ⟨.polynomial 18,[24],⟨areaIndex (2,4,5),false,(837933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[6, 335, 22, 51, 11, 338, 327],⟨areaIndex (2,7,9),true,(121661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[5, 334, 346, 50, 5],⟨areaIndex (0,1,8),false,(120381/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[6, 335, 347, 51, 314, 308],⟨areaIndex (1,2,8),false,(324899/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[7, 336, 348, 52, 356, 42],⟨areaIndex (2,4,8),true,(35403/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[8, 337, 349, 53, 37, 5, 4],⟨areaIndex (2,5,8),false,(568693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[9, 338, 350, 54, 29, 33, 323],⟨areaIndex (3,8,9),true,(23411/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[10, 339, 351, 55, 15, 14],⟨areaIndex (4,8,9),true,(26997/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[317, 27, 348, 58, 17, 45, 325],⟨areaIndex (3,4,7),true,(73331/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[20, 26, 30, 39, 351, 45, 325],⟨areaIndex (5,7,8),true,(140931/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(140931/1000000)⟩, ⟨areaIndex (3,4,7),true,(73331/500000)⟩, ⟨areaIndex (4,8,9),true,(26997/250000)⟩,
   ⟨areaIndex (3,8,9),true,(23411/200000)⟩, ⟨areaIndex (2,5,8),false,(568693/1000000)⟩, ⟨areaIndex (2,4,8),true,(35403/250000)⟩,
   ⟨areaIndex (1,2,8),false,(324899/500000)⟩, ⟨areaIndex (0,1,8),false,(120381/250000)⟩, ⟨areaIndex (2,7,9),true,(121661/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(837933/1000000)⟩, ⟨areaIndex (1,2,5),true,(73543/500000)⟩, ⟨areaIndex (4,5,9),false,(135329/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,0,5, true⟩,[6, 331, 341, 348, 364, 42, 352],⟨areaIndex (0,5,7),true,(95371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[13, 2, 344, 345, 14, 15],⟨areaIndex (0,4,7),false,(276587/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[296, 28, 335, 29, 369, 24, 366],⟨areaIndex (0,1,7),true,(13381/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[12, 47, 336, 60, 365, 45],⟨areaIndex (0,2,7),true,(23717/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[13, 329, 50, 9, 371, 57, 368],⟨areaIndex (0,1,8),true,(105251/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 5, 336, 338, 340, 10],⟨areaIndex (2,4,7),true,(2733/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[10, 6, 337, 339, 342, 38, 9],⟨areaIndex (3,7,9),true,(14563/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[18, 32, 9, 332, 57, 6, 357],⟨areaIndex (0,7,8),true,(159019/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[5, 39, 352],⟨areaIndex (0,1,3),true,(81907/200000)⟩⟩, .regular ⟨.polynomial 19,[4, 363, 351],⟨areaIndex (0,1,4),true,(198251/500000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 2, 341],⟨areaIndex (0,2,8),true,(346887/1000000)⟩⟩, .regular ⟨.polynomial 21,[7, 361, 19],⟨areaIndex (0,2,9),true,(309529/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(309529/1000000)⟩, ⟨areaIndex (0,2,8),true,(346887/1000000)⟩, ⟨areaIndex (0,1,4),true,(198251/500000)⟩,
   ⟨areaIndex (0,1,3),true,(81907/200000)⟩, ⟨areaIndex (0,7,8),true,(159019/1000000)⟩, ⟨areaIndex (3,7,9),true,(14563/125000)⟩,
   ⟨areaIndex (2,4,7),true,(2733/20000)⟩, ⟨areaIndex (0,1,8),true,(105251/500000)⟩, ⟨areaIndex (0,2,7),true,(23717/250000)⟩,
   ⟨areaIndex (0,1,7),true,(13381/100000)⟩, ⟨areaIndex (0,4,7),false,(276587/500000)⟩, ⟨areaIndex (0,5,7),true,(95371/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 22,[366, 4, 336],⟨areaIndex (0,4,7),true,(345019/1000000)⟩⟩, .regular ⟨.polynomial 48,[367, 43, 15],⟨areaIndex (0,4,9),true,(39337/100000)⟩⟩,
   .regular ⟨.polynomial 23,[362, 357, 8],⟨areaIndex (1,2,4),true,(6453/20000)⟩⟩, .regular ⟨.polynomial 24,[359, 358, 16],⟨areaIndex (1,3,4),true,(166331/500000)⟩⟩,
   .regular ⟨.polynomial 25,[349, 347, 16],⟨areaIndex (2,5,8),true,(326931/1000000)⟩⟩, .regular ⟨.polynomial 26,[350, 25, 41],⟨areaIndex (2,5,9),true,(323439/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[343, 342, 18],⟨areaIndex (4,5,7),true,(326931/1000000)⟩⟩, .regular ⟨.polynomial 55,[344, 21, 44],⟨areaIndex (4,5,9),true,(188847/500000)⟩⟩,
   .regular ⟨.polynomial 28,[387, 376, 384, 382, 33],⟨areaIndex (0,2,5),true,(21929/200000)⟩⟩, .regular ⟨.polynomial 52,[12, 373, 385, 49, 28],⟨areaIndex (0,3,5),true,(20141/200000)⟩⟩,
   .regular ⟨.polynomial 53,[384, 355, 1, 16, 31],⟨areaIndex (0,2,7),true,(47453/500000)⟩⟩, .regular ⟨.polynomial 29,[8, 359, 370, 57, 319],⟨areaIndex (1,2,3),true,(29463/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(29463/200000)⟩, ⟨areaIndex (0,2,7),true,(47453/500000)⟩, ⟨areaIndex (0,3,5),true,(20141/200000)⟩,
   ⟨areaIndex (0,2,5),true,(21929/200000)⟩, ⟨areaIndex (4,5,9),true,(188847/500000)⟩, ⟨areaIndex (4,5,7),true,(326931/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(323439/1000000)⟩, ⟨areaIndex (2,5,8),true,(326931/1000000)⟩, ⟨areaIndex (1,3,4),true,(166331/500000)⟩,
   ⟨areaIndex (1,2,4),true,(6453/20000)⟩, ⟨areaIndex (0,4,9),true,(39337/100000)⟩, ⟨areaIndex (0,4,7),true,(345019/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 30,[58, 6, 360, 359, 318],⟨areaIndex (2,4,9),true,(8111/50000)⟩⟩, .regular ⟨.polynomial 5,[387, 367, 379, 10, 38],⟨areaIndex (2,4,8),true,(3541/25000)⟩⟩,
   .regular ⟨.polynomial 50,[380, 43, 12, 368, 39],⟨areaIndex (4,8,9),true,(21609/200000)⟩⟩, .regular ⟨.polynomial 33,[362, 354, 2, 356, 38],⟨areaIndex (2,3,4),true,(162273/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[16, 355, 14, 364, 324],⟨areaIndex (0,3,9),true,(106813/500000)⟩⟩, .regular ⟨.polynomial 56,[365, 9, 11, 356, 325],⟨areaIndex (3,5,9),true,(213089/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[2, 380, 357, 7, 366, 17, 326],⟨areaIndex (0,3,7),true,(9151/50000)⟩⟩, .regular ⟨.polynomial 36,[358, 20, 6, 59, 367, 385, 324],⟨areaIndex (0,8,9),true,(48251/250000)⟩⟩,
   .regular ⟨.polynomial 38,[359, 380, 7, 376, 368, 375, 325],⟨areaIndex (1,7,9),true,(105831/1000000)⟩⟩, .regular ⟨.polynomial 6,[11, 7, 359, 395, 385, 5, 42],⟨areaIndex (0,3,8),true,(56029/500000)⟩⟩,
   .regular ⟨.polynomial 39,[363, 42, 4, 28, 361, 367, 45],⟨areaIndex (2,3,7),true,(5299/50000)⟩⟩, .regular ⟨.polynomial 40,[7, 59, 362, 368, 371, 16, 331],⟨areaIndex (3,5,7),true,(185311/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(185311/1000000)⟩, ⟨areaIndex (2,3,7),true,(5299/50000)⟩, ⟨areaIndex (0,3,8),true,(56029/500000)⟩,
   ⟨areaIndex (1,7,9),true,(105831/1000000)⟩, ⟨areaIndex (0,8,9),true,(48251/250000)⟩, ⟨areaIndex (0,3,7),true,(9151/50000)⟩,
   ⟨areaIndex (3,5,9),true,(213089/1000000)⟩, ⟨areaIndex (0,3,9),true,(106813/500000)⟩, ⟨areaIndex (2,3,4),true,(162273/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(21609/200000)⟩, ⟨areaIndex (2,4,8),true,(3541/25000)⟩, ⟨areaIndex (2,4,9),true,(8111/50000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 41,[363, 19, 11, 362, 372, 361, 329],⟨areaIndex (5,8,9),true,(5529/31250)⟩⟩, .regular ⟨.polynomial 42,[372, 387, 393, 45, 16, 60, 354],⟨areaIndex (5,7,9),true,(108857/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 0, 367, 46, 373, 31, 332],⟨areaIndex (4,7,9),true,(183719/1000000)⟩⟩, .regular ⟨.polynomial 44,[36, 8, 383],⟨areaIndex (0,1,3),true,(40983/100000)⟩⟩,
   .regular ⟨.polynomial 57,[357, 59, 333],⟨areaIndex (0,2,3),false,(222423/250000)⟩⟩, .regular ⟨.polynomial 54,[18, 391, 49],⟨areaIndex (0,2,9),true,(309567/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[8, 396, 370],⟨areaIndex (0,3,4),true,(149029/500000)⟩⟩, .regular ⟨.polynomial 45,[397, 11, 16],⟨areaIndex (0,4,9),true,(394049/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[387, 11, 5],⟨areaIndex (1,4,9),true,(7651/20000)⟩⟩, .regular ⟨.polynomial 12,[378, 53, 7],⟨areaIndex (2,5,9),true,(161759/500000)⟩⟩,
   .regular ⟨.polynomial 13,[3],⟨areaIndex (0,1,3),false,(350971/500000)⟩⟩, .regular ⟨.polynomial 13,[7],⟨areaIndex (0,3,4),false,(59017/100000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(59017/100000)⟩, ⟨areaIndex (0,1,3),false,(350971/500000)⟩, ⟨areaIndex (2,5,9),true,(161759/500000)⟩,
   ⟨areaIndex (1,4,9),true,(7651/20000)⟩, ⟨areaIndex (0,4,9),true,(394049/1000000)⟩, ⟨areaIndex (0,3,4),true,(149029/500000)⟩,
   ⟨areaIndex (0,2,9),true,(309567/1000000)⟩, ⟨areaIndex (0,2,3),false,(222423/250000)⟩, ⟨areaIndex (0,1,3),true,(40983/100000)⟩,
   ⟨areaIndex (4,7,9),true,(183719/1000000)⟩, ⟨areaIndex (5,7,9),true,(108857/1000000)⟩, ⟨areaIndex (5,8,9),true,(5529/31250)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 14,[32],⟨areaIndex (0,1,4),false,(333669/500000)⟩⟩, .regular ⟨.polynomial 14,[39],⟨areaIndex (1,3,4),false,(301749/500000)⟩⟩,
   .regular ⟨.polynomial 16,[4],⟨areaIndex (4,5,9),false,(338241/500000)⟩⟩, .regular ⟨.polynomial 47,[27],⟨areaIndex (1,2,5),true,(29463/200000)⟩⟩,
   .regular ⟨.polynomial 18,[24],⟨areaIndex (2,4,5),false,(837727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[6, 397, 22, 50, 11, 400, 389],⟨areaIndex (2,7,9),true,(30423/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[5, 396, 408, 49, 5],⟨areaIndex (0,1,8),false,(240669/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[6, 397, 409, 50, 376, 370],⟨areaIndex (1,2,8),false,(649763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[7, 398, 410, 51, 418, 41],⟨areaIndex (2,4,8),true,(1771/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[8, 399, 411, 52, 36, 5, 4],⟨areaIndex (2,5,8),false,(568427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[9, 400, 412, 53, 14, 13],⟨areaIndex (4,8,9),true,(54113/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[378, 26, 409, 56, 16, 43, 386],⟨areaIndex (3,4,7),true,(146729/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(146729/1000000)⟩, ⟨areaIndex (4,8,9),true,(54113/500000)⟩, ⟨areaIndex (2,5,8),false,(568427/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(1771/12500)⟩, ⟨areaIndex (1,2,8),false,(649763/1000000)⟩, ⟨areaIndex (0,1,8),false,(240669/500000)⟩,
   ⟨areaIndex (2,7,9),true,(30423/250000)⟩, ⟨areaIndex (2,4,5),false,(837727/1000000)⟩, ⟨areaIndex (1,2,5),true,(29463/200000)⟩,
   ⟨areaIndex (4,5,9),false,(338241/500000)⟩, ⟨areaIndex (1,3,4),false,(301749/500000)⟩, ⟨areaIndex (0,1,4),false,(333669/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[19, 25, 29, 37, 412, 43, 386],⟨areaIndex (5,7,8),true,(70561/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[59, 385, 53, 415, 32, 388, 54],⟨areaIndex (3,8,9),true,(117231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,0,5, true⟩,[6, 393, 403, 410, 426, 41, 414],⟨areaIndex (0,5,7),true,(47691/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[13, 3, 406, 407, 14, 15],⟨areaIndex (0,4,7),false,(552609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[358, 28, 397, 29, 431, 24, 428],⟨areaIndex (0,1,7),true,(133867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[12, 46, 398, 59, 427, 44],⟨areaIndex (0,2,7),true,(94929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[13, 391, 49, 9, 433, 56, 430],⟨areaIndex (0,1,8),true,(52861/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 6, 398, 400, 402, 10],⟨areaIndex (2,4,7),true,(5469/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[10, 7, 399, 401, 404, 38, 6],⟨areaIndex (3,7,9),true,(29153/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[18, 32, 10, 394, 56, 6, 419],⟨areaIndex (0,7,8),true,(79647/500000)⟩⟩,
   .regular ⟨.polynomial 51,[5, 39, 414],⟨areaIndex (0,1,3),true,(409887/1000000)⟩⟩, .regular ⟨.polynomial 19,[4, 425, 413],⟨areaIndex (0,1,4),true,(99361/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(99361/250000)⟩, ⟨areaIndex (0,1,3),true,(409887/1000000)⟩, ⟨areaIndex (0,7,8),true,(79647/500000)⟩,
   ⟨areaIndex (3,7,9),true,(29153/250000)⟩, ⟨areaIndex (2,4,7),true,(5469/40000)⟩, ⟨areaIndex (0,1,8),true,(52861/250000)⟩,
   ⟨areaIndex (0,2,7),true,(94929/1000000)⟩, ⟨areaIndex (0,1,7),true,(133867/1000000)⟩, ⟨areaIndex (0,4,7),false,(552609/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(47691/500000)⟩, ⟨areaIndex (3,8,9),true,(117231/1000000)⟩, ⟨areaIndex (5,7,8),true,(70561/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 20,[6, 2, 403],⟨areaIndex (0,2,8),true,(347223/1000000)⟩⟩, .regular ⟨.polynomial 21,[7, 423, 19],⟨areaIndex (0,2,9),true,(309621/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[428, 4, 398],⟨areaIndex (0,4,7),true,(172647/500000)⟩⟩, .regular ⟨.polynomial 48,[429, 43, 16],⟨areaIndex (0,4,9),true,(39423/100000)⟩⟩,
   .regular ⟨.polynomial 23,[424, 419, 8],⟨areaIndex (1,2,4),true,(12909/40000)⟩⟩, .regular ⟨.polynomial 24,[421, 420, 17],⟨areaIndex (1,3,4),true,(332729/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[411, 409, 17],⟨areaIndex (2,5,8),true,(163561/500000)⟩⟩, .regular ⟨.polynomial 26,[412, 25, 41],⟨areaIndex (2,5,9),true,(323549/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[405, 404, 19],⟨areaIndex (4,5,7),true,(163561/500000)⟩⟩, .regular ⟨.polynomial 55,[406, 22, 44],⟨areaIndex (4,5,9),true,(189077/500000)⟩⟩,
   .regular ⟨.polynomial 28,[449, 438, 446, 444, 33],⟨areaIndex (0,2,5),true,(27419/250000)⟩⟩, .regular ⟨.polynomial 52,[12, 435, 447, 49, 28],⟨areaIndex (0,3,5),true,(20169/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(20169/200000)⟩, ⟨areaIndex (0,2,5),true,(27419/250000)⟩, ⟨areaIndex (4,5,9),true,(189077/500000)⟩,
   ⟨areaIndex (4,5,7),true,(163561/500000)⟩, ⟨areaIndex (2,5,9),true,(323549/1000000)⟩, ⟨areaIndex (2,5,8),true,(163561/500000)⟩,
   ⟨areaIndex (1,3,4),true,(332729/1000000)⟩, ⟨areaIndex (1,2,4),true,(12909/40000)⟩, ⟨areaIndex (0,4,9),true,(39423/100000)⟩,
   ⟨areaIndex (0,4,7),true,(172647/500000)⟩, ⟨areaIndex (0,2,9),true,(309621/1000000)⟩, ⟨areaIndex (0,2,8),true,(347223/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 53,[446, 417, 1, 16, 31],⟨areaIndex (0,2,7),true,(2967/31250)⟩⟩, .regular ⟨.polynomial 29,[8, 421, 432, 57, 381],⟨areaIndex (1,2,3),true,(147401/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[58, 6, 422, 421, 380],⟨areaIndex (2,4,9),true,(162337/1000000)⟩⟩, .regular ⟨.polynomial 58,[59, 33, 423, 19, 383],⟨areaIndex (2,3,7),true,(106087/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[450, 430, 442, 11, 39],⟨areaIndex (2,4,8),true,(14169/100000)⟩⟩, .regular ⟨.polynomial 50,[443, 44, 13, 431, 40],⟨areaIndex (4,8,9),true,(108251/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[425, 417, 3, 419, 39],⟨areaIndex (2,3,4),true,(4059/25000)⟩⟩, .regular ⟨.polynomial 34,[17, 418, 15, 427, 387],⟨areaIndex (0,3,9),true,(42783/200000)⟩⟩,
   .regular ⟨.polynomial 56,[428, 10, 12, 419, 388],⟨areaIndex (3,5,9),true,(106631/500000)⟩⟩, .regular ⟨.polynomial 35,[2, 443, 420, 8, 429, 18, 389],⟨areaIndex (0,3,7),true,(91571/500000)⟩⟩,
   .regular ⟨.polynomial 36,[421, 21, 7, 60, 430, 448, 387],⟨areaIndex (0,8,9),true,(193241/1000000)⟩⟩, .regular ⟨.polynomial 38,[422, 443, 8, 439, 431, 438, 388],⟨areaIndex (1,7,9),true,(105867/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(105867/1000000)⟩, ⟨areaIndex (0,8,9),true,(193241/1000000)⟩, ⟨areaIndex (0,3,7),true,(91571/500000)⟩,
   ⟨areaIndex (3,5,9),true,(106631/500000)⟩, ⟨areaIndex (0,3,9),true,(42783/200000)⟩, ⟨areaIndex (2,3,4),true,(4059/25000)⟩,
   ⟨areaIndex (4,8,9),true,(108251/1000000)⟩, ⟨areaIndex (2,4,8),true,(14169/100000)⟩, ⟨areaIndex (2,3,7),true,(106087/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(162337/1000000)⟩, ⟨areaIndex (1,2,3),true,(147401/1000000)⟩, ⟨areaIndex (0,2,7),true,(2967/31250)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 6,[12, 7, 422, 458, 448, 5, 43],⟨areaIndex (0,3,8),true,(897/8000)⟩⟩, .regular ⟨.polynomial 40,[6, 59, 424, 430, 433, 16, 393],⟨areaIndex (3,5,7),true,(92721/500000)⟩⟩,
   .regular ⟨.polynomial 41,[425, 19, 11, 424, 434, 423, 391],⟨areaIndex (5,8,9),true,(177021/1000000)⟩⟩, .regular ⟨.polynomial 42,[434, 449, 455, 45, 16, 60, 416],⟨areaIndex (5,7,9),true,(21781/200000)⟩⟩,
   .regular ⟨.polynomial 43,[9, 0, 429, 46, 435, 31, 394],⟨areaIndex (4,7,9),true,(183859/1000000)⟩⟩, .regular ⟨.polynomial 44,[36, 7, 445],⟨areaIndex (0,1,3),true,(410009/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[419, 59, 395],⟨areaIndex (0,2,3),false,(889519/1000000)⟩⟩, .regular ⟨.polynomial 54,[18, 453, 49],⟨areaIndex (0,2,9),true,(77409/250000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 458, 432],⟨areaIndex (0,3,4),true,(477/1600)⟩⟩, .regular ⟨.polynomial 45,[459, 10, 15],⟨areaIndex (0,4,9),true,(98623/250000)⟩⟩,
   .regular ⟨.polynomial 46,[449, 10, 5],⟨areaIndex (1,4,9),true,(191363/500000)⟩⟩, .regular ⟨.polynomial 12,[440, 53, 7],⟨areaIndex (2,5,9),true,(323597/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(323597/1000000)⟩, ⟨areaIndex (1,4,9),true,(191363/500000)⟩, ⟨areaIndex (0,4,9),true,(98623/250000)⟩,
   ⟨areaIndex (0,3,4),true,(477/1600)⟩, ⟨areaIndex (0,2,9),true,(77409/250000)⟩, ⟨areaIndex (0,2,3),false,(889519/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(410009/1000000)⟩, ⟨areaIndex (4,7,9),true,(183859/1000000)⟩, ⟨areaIndex (5,7,9),true,(21781/200000)⟩,
   ⟨areaIndex (5,8,9),true,(177021/1000000)⟩, ⟨areaIndex (3,5,7),true,(92721/500000)⟩, ⟨areaIndex (0,3,8),true,(897/8000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 13,[3],⟨areaIndex (0,1,3),false,(1123/1600)⟩⟩, .regular ⟨.polynomial 14,[31],⟨areaIndex (0,1,4),false,(667271/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[2],⟨areaIndex (4,5,9),false,(676403/1000000)⟩⟩, .regular ⟨.polynomial 47,[25],⟨areaIndex (1,2,5),true,(147401/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[21],⟨areaIndex (2,4,5),false,(20941/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[4, 457, 19, 48, 9, 460, 449],⟨areaIndex (2,7,9),true,(15213/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[4, 456, 468, 47, 4],⟨areaIndex (0,1,8),false,(481271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[5, 457, 469, 48, 436, 430],⟨areaIndex (1,2,8),false,(649751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[6, 458, 470, 49, 478, 39],⟨areaIndex (2,4,8),true,(17713/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[7, 459, 471, 50, 34, 5, 4],⟨areaIndex (2,5,8),false,(568321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[8, 460, 472, 51, 12, 11],⟨areaIndex (4,8,9),true,(108323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[438, 23, 469, 54, 14, 41, 446],⟨areaIndex (3,4,7),true,(73377/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(73377/500000)⟩, ⟨areaIndex (4,8,9),true,(108323/1000000)⟩, ⟨areaIndex (2,5,8),false,(568321/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(17713/125000)⟩, ⟨areaIndex (1,2,8),false,(649751/1000000)⟩, ⟨areaIndex (0,1,8),false,(481271/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(15213/125000)⟩, ⟨areaIndex (2,4,5),false,(20941/25000)⟩, ⟨areaIndex (1,2,5),true,(147401/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(676403/1000000)⟩, ⟨areaIndex (0,1,4),false,(667271/1000000)⟩, ⟨areaIndex (0,1,3),false,(1123/1600)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[17, 32, 26, 35, 472, 41, 446],⟨areaIndex (5,7,8),true,(141203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[57, 445, 51, 475, 29, 448, 52],⟨areaIndex (3,8,9),true,(58661/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,0,5, true⟩,[6, 453, 463, 470, 486, 39, 474],⟨areaIndex (0,5,7),true,(47693/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[417, 25, 456, 35, 490, 21, 487],⟨areaIndex (0,1,7),true,(13389/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[11, 43, 457, 56, 486, 41],⟨areaIndex (0,2,7),true,(47477/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[12, 450, 46, 8, 492, 53, 489],⟨areaIndex (0,1,8),true,(211893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 5, 457, 459, 461, 9],⟨areaIndex (2,4,7),true,(68377/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 6, 458, 460, 463, 34, 5],⟨areaIndex (3,7,9),true,(116659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[17, 29, 9, 453, 53, 5, 478],⟨areaIndex (0,7,8),true,(159409/1000000)⟩⟩, .regular ⟨.polynomial 51,[5, 35, 473],⟨areaIndex (0,1,3),true,(25627/62500)⟩⟩,
   .regular ⟨.polynomial 19,[4, 484, 472],⟨areaIndex (0,1,4),true,(397893/1000000)⟩⟩, .regular ⟨.polynomial 20,[6, 2, 462],⟨areaIndex (0,2,8),true,(347363/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(347363/1000000)⟩, ⟨areaIndex (0,1,4),true,(397893/1000000)⟩, ⟨areaIndex (0,1,3),true,(25627/62500)⟩,
   ⟨areaIndex (0,7,8),true,(159409/1000000)⟩, ⟨areaIndex (3,7,9),true,(116659/1000000)⟩, ⟨areaIndex (2,4,7),true,(68377/500000)⟩,
   ⟨areaIndex (0,1,8),true,(211893/1000000)⟩, ⟨areaIndex (0,2,7),true,(47477/500000)⟩, ⟨areaIndex (0,1,7),true,(13389/100000)⟩,
   ⟨areaIndex (0,5,7),true,(47693/500000)⟩, ⟨areaIndex (3,8,9),true,(58661/500000)⟩, ⟨areaIndex (5,7,8),true,(141203/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 22,[486, 3, 456],⟨areaIndex (0,4,7),true,(345409/1000000)⟩⟩, .regular ⟨.polynomial 48,[487, 38, 14],⟨areaIndex (0,4,9),true,(98641/250000)⟩⟩,
   .regular ⟨.polynomial 23,[482, 477, 7],⟨areaIndex (1,2,4),true,(161377/500000)⟩⟩, .regular ⟨.polynomial 24,[479, 478, 15],⟨areaIndex (1,3,4),true,(166377/500000)⟩⟩,
   .regular ⟨.polynomial 25,[469, 467, 15],⟨areaIndex (2,5,8),true,(327203/1000000)⟩⟩, .regular ⟨.polynomial 26,[470, 23, 37],⟨areaIndex (2,5,9),true,(323609/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[463, 462, 17],⟨areaIndex (4,5,7),true,(327203/1000000)⟩⟩, .regular ⟨.polynomial 28,[506, 495, 503, 501, 29],⟨areaIndex (0,2,5),true,(109687/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[10, 492, 504, 43, 25],⟨areaIndex (0,3,5),true,(1009/10000)⟩⟩, .regular ⟨.polynomial 53,[503, 474, 1, 14, 28],⟨areaIndex (0,2,7),true,(94959/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 478, 489, 51, 438],⟨areaIndex (1,2,3),true,(36859/250000)⟩⟩, .regular ⟨.polynomial 30,[52, 5, 479, 478, 437],⟨areaIndex (2,4,9),true,(162389/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(162389/1000000)⟩, ⟨areaIndex (1,2,3),true,(36859/250000)⟩, ⟨areaIndex (0,2,7),true,(94959/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(1009/10000)⟩, ⟨areaIndex (0,2,5),true,(109687/1000000)⟩, ⟨areaIndex (4,5,7),true,(327203/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(323609/1000000)⟩, ⟨areaIndex (2,5,8),true,(327203/1000000)⟩, ⟨areaIndex (1,3,4),true,(166377/500000)⟩,
   ⟨areaIndex (1,2,4),true,(161377/500000)⟩, ⟨areaIndex (0,4,9),true,(98641/250000)⟩, ⟨areaIndex (0,4,7),true,(345409/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 58,[53, 30, 480, 17, 440],⟨areaIndex (2,3,7),true,(106137/1000000)⟩⟩, .regular ⟨.polynomial 5,[507, 487, 499, 10, 35],⟨areaIndex (2,4,8),true,(35427/250000)⟩⟩,
   .regular ⟨.polynomial 50,[500, 39, 12, 488, 36],⟨areaIndex (4,8,9),true,(108333/1000000)⟩⟩, .regular ⟨.polynomial 33,[482, 474, 3, 476, 36],⟨areaIndex (2,3,4),true,(162401/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[0, 498, 475, 6, 484, 15, 444],⟨areaIndex (0,3,7),true,(91597/500000)⟩⟩, .regular ⟨.polynomial 36,[476, 17, 5, 52, 485, 503, 442],⟨areaIndex (0,8,9),true,(96669/500000)⟩⟩,
   .regular ⟨.polynomial 38,[477, 498, 6, 494, 486, 493, 443],⟨areaIndex (1,7,9),true,(52941/500000)⟩⟩, .regular ⟨.polynomial 6,[10, 5, 477, 513, 503, 3, 38],⟨areaIndex (0,3,8),true,(14019/125000)⟩⟩,
   .regular ⟨.polynomial 41,[479, 15, 8, 478, 488, 477, 445],⟨areaIndex (5,8,9),true,(88531/500000)⟩⟩, .regular ⟨.polynomial 42,[488, 503, 509, 39, 13, 52, 470],⟨areaIndex (5,7,9),true,(54463/500000)⟩⟩,
   .regular ⟨.polynomial 43,[6, 0, 483, 40, 489, 26, 448],⟨areaIndex (4,7,9),true,(2299/12500)⟩⟩, .regular ⟨.polynomial 57,[472, 50, 448],⟨areaIndex (0,2,3),false,(222363/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(222363/250000)⟩, ⟨areaIndex (4,7,9),true,(2299/12500)⟩, ⟨areaIndex (5,7,9),true,(54463/500000)⟩,
   ⟨areaIndex (5,8,9),true,(88531/500000)⟩, ⟨areaIndex (0,3,8),true,(14019/125000)⟩, ⟨areaIndex (1,7,9),true,(52941/500000)⟩,
   ⟨areaIndex (0,8,9),true,(96669/500000)⟩, ⟨areaIndex (0,3,7),true,(91597/500000)⟩, ⟨areaIndex (2,3,4),true,(162401/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(108333/1000000)⟩, ⟨areaIndex (2,4,8),true,(35427/250000)⟩, ⟨areaIndex (2,3,7),true,(106137/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 54,[14, 506, 42],⟨areaIndex (0,2,9),true,(309663/1000000)⟩⟩, .regular ⟨.polynomial 10,[5, 511, 485],⟨areaIndex (0,3,4),true,(37269/125000)⟩⟩,
   .regular ⟨.polynomial 45,[512, 8, 11],⟨areaIndex (0,4,9),true,(394671/1000000)⟩⟩, .regular ⟨.polynomial 46,[502, 8, 4],⟨areaIndex (1,4,9),true,(191401/500000)⟩⟩,
   .regular ⟨.polynomial 12,[493, 46, 6],⟨areaIndex (2,5,9),true,(32363/100000)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (0,1,3),false,(87731/125000)⟩⟩,
   .regular ⟨.polynomial 14,[26],⟨areaIndex (0,1,4),false,(333623/500000)⟩⟩, .regular ⟨.polynomial 16,[2],⟨areaIndex (4,5,9),false,(67637/100000)⟩⟩,
   .regular ⟨.polynomial 47,[21],⟨areaIndex (1,2,5),true,(36859/250000)⟩⟩, .regular ⟨.polynomial 18,[17],⟨areaIndex (2,4,5),false,(837599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[4, 510, 17, 42, 9, 513, 502],⟨areaIndex (2,7,9),true,(121709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[4, 509, 521, 41, 488, 482],⟨areaIndex (1,2,8),false,(324873/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(324873/500000)⟩, ⟨areaIndex (2,7,9),true,(121709/1000000)⟩, ⟨areaIndex (2,4,5),false,(837599/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(36859/250000)⟩, ⟨areaIndex (4,5,9),false,(67637/100000)⟩, ⟨areaIndex (0,1,4),false,(333623/500000)⟩,
   ⟨areaIndex (0,1,3),false,(87731/125000)⟩, ⟨areaIndex (2,5,9),true,(32363/100000)⟩, ⟨areaIndex (1,4,9),true,(191401/500000)⟩,
   ⟨areaIndex (0,4,9),true,(394671/1000000)⟩, ⟨areaIndex (0,3,4),true,(37269/125000)⟩, ⟨areaIndex (0,2,9),true,(309663/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[5, 510, 522, 42, 530, 33],⟨areaIndex (2,4,8),true,(70857/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[6, 511, 523, 43, 29, 4, 3],⟨areaIndex (2,5,8),false,(22731/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[7, 512, 524, 44, 11, 10],⟨areaIndex (4,8,9),true,(108363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[490, 20, 521, 47, 13, 35, 498],⟨areaIndex (3,4,7),true,(36691/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[16, 27, 23, 30, 524, 35, 498],⟨areaIndex (5,7,8),true,(141237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,0,5, true⟩,[5, 504, 514, 521, 537, 33, 525],⟨areaIndex (0,5,7),true,(23847/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[8, 35, 507, 47, 536, 34],⟨areaIndex (0,2,7),true,(23741/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[9, 500, 38, 6, 542, 44, 539],⟨areaIndex (0,1,8),true,(26513/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 3, 507, 509, 511, 7],⟨areaIndex (2,4,7),true,(136767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[13, 24, 6, 502, 44, 3, 527],⟨areaIndex (0,7,8),true,(79729/500000)⟩⟩,
   .regular ⟨.polynomial 21,[3, 528, 11],⟨areaIndex (0,2,9),true,(309673/1000000)⟩⟩, .regular ⟨.polynomial 22,[533, 1, 503],⟨areaIndex (0,4,7),true,(172729/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(172729/500000)⟩, ⟨areaIndex (0,2,9),true,(309673/1000000)⟩, ⟨areaIndex (0,7,8),true,(79729/500000)⟩,
   ⟨areaIndex (2,4,7),true,(136767/1000000)⟩, ⟨areaIndex (0,1,8),true,(26513/125000)⟩, ⟨areaIndex (0,2,7),true,(23741/250000)⟩,
   ⟨areaIndex (0,5,7),true,(23847/250000)⟩, ⟨areaIndex (5,7,8),true,(141237/1000000)⟩, ⟨areaIndex (3,4,7),true,(36691/250000)⟩,
   ⟨areaIndex (4,8,9),true,(108363/1000000)⟩, ⟨areaIndex (2,5,8),false,(22731/40000)⟩, ⟨areaIndex (2,4,8),true,(70857/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 48,[534, 30, 9],⟨areaIndex (0,4,9),true,(394701/1000000)⟩⟩, .regular ⟨.polynomial 23,[529, 524, 4],⟨areaIndex (1,2,4),true,(322767/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[526, 525, 10],⟨areaIndex (1,3,4),true,(83191/250000)⟩⟩, .regular ⟨.polynomial 25,[516, 514, 10],⟨areaIndex (2,5,8),true,(327237/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[517, 17, 30],⟨areaIndex (2,5,9),true,(64727/200000)⟩⟩, .regular ⟨.polynomial 27,[510, 509, 12],⟨areaIndex (4,5,7),true,(327237/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[553, 542, 550, 548, 23],⟨areaIndex (0,2,5),true,(109691/1000000)⟩⟩, .regular ⟨.polynomial 53,[549, 520, 0, 10, 21],⟨areaIndex (0,2,7),true,(47483/500000)⟩⟩,
   .regular ⟨.polynomial 29,[6, 524, 535, 40, 484],⟨areaIndex (1,2,3),true,(147453/1000000)⟩⟩, .regular ⟨.polynomial 30,[41, 4, 525, 524, 483],⟨areaIndex (2,4,9),true,(81207/500000)⟩⟩,
   .regular ⟨.polynomial 58,[42, 23, 526, 13, 486],⟨areaIndex (2,3,7),true,(1327/12500)⟩⟩, .regular ⟨.polynomial 33,[526, 518, 1, 520, 27],⟨areaIndex (2,3,4),true,(162419/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(162419/1000000)⟩, ⟨areaIndex (2,3,7),true,(1327/12500)⟩, ⟨areaIndex (2,4,9),true,(81207/500000)⟩,
   ⟨areaIndex (1,2,3),true,(147453/1000000)⟩, ⟨areaIndex (0,2,7),true,(47483/500000)⟩, ⟨areaIndex (0,2,5),true,(109691/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(327237/1000000)⟩, ⟨areaIndex (2,5,9),true,(64727/200000)⟩, ⟨areaIndex (2,5,8),true,(327237/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(83191/250000)⟩, ⟨areaIndex (1,2,4),true,(322767/1000000)⟩, ⟨areaIndex (0,4,9),true,(394701/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 34,[13, 519, 11, 528, 488],⟨areaIndex (0,3,9),true,(107037/500000)⟩⟩, .regular ⟨.polynomial 35,[1, 543, 520, 5, 529, 13, 489],⟨areaIndex (0,3,7),true,(11451/62500)⟩⟩,
   .regular ⟨.polynomial 57,[511, 36, 487],⟨areaIndex (0,2,3),false,(35577/40000)⟩⟩, .regular ⟨.polynomial 14,[12],⟨areaIndex (0,1,4),false,(166809/250000)⟩⟩,
   .regular ⟨.polynomial 47,[7],⟨areaIndex (1,2,5),true,(147453/1000000)⟩⟩, .regular ⟨.polynomial 18,[5],⟨areaIndex (2,4,5),false,(837581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[2, 540, 552, 22, 560, 16],⟨areaIndex (2,4,8),true,(141717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[3, 541, 553, 23, 12, 2, 1],⟨areaIndex (2,5,8),false,(113651/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[5, 9, 6, 12, 552, 16, 526],⟨areaIndex (5,7,8),true,(141251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 0, 532, 534, 536, 2],⟨areaIndex (2,4,7),true,(34193/250000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(34193/250000)⟩, ⟨areaIndex (5,7,8),true,(141251/1000000)⟩, ⟨areaIndex (2,5,8),false,(113651/200000)⟩,
   ⟨areaIndex (2,4,8),true,(141717/1000000)⟩, ⟨areaIndex (2,4,5),false,(837581/1000000)⟩, ⟨areaIndex (1,2,5),true,(147453/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(166809/250000)⟩, ⟨areaIndex (0,2,3),false,(35577/40000)⟩, ⟨areaIndex (0,3,7),true,(11451/62500)⟩,
   ⟨areaIndex (0,3,9),true,(107037/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(107037/500000)⟩, ⟨areaIndex (1,2,4),true,(322767/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(34193/250000)⟩, ⟨areaIndex (2,4,8),true,(141717/1000000)⟩, ⟨areaIndex (4,5,7),true,(327237/1000000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpmpmpStage1
