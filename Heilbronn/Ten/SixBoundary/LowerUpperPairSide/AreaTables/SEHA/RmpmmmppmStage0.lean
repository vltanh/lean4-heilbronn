module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmmmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(671087/1000000)), ((21139/200000),(201211/500000)), ((472767/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((244223/1000000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((409629/1000000),(881851/1000000)), ((9469/50000),(683183/1000000)), ((21133/200000),(634533/1000000)), ((264237/1000000),(856579/1000000)), ((71/100),(1)), ((119863/1000000),(585339/1000000))]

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
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) true, Bracket.fact (4,7,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(621870040449/1000000000000)⟩, ⟨areaIndex (2,5,7),false,(732070377361/1000000000000)⟩,
   ⟨areaIndex (2,3,5),false,(956032669/1000000000)⟩, ⟨areaIndex (2,3,4),false,(91815301/125000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(144795338297/200000000000)⟩, ⟨areaIndex (0,1,3),false,(383011790643/500000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(2495266349/7812500000)⟩, ⟨areaIndex (0,2,3),true,(174860684933/500000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (621870040449/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (732070377361/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (956032669/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (91815301/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (144795338297/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (383011790643/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (2495266349/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (174860684933/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 2 3 4 5 7 9

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 3 5 2 4 7 9

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 4 8 1 2 3 5

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 7 9 0 2 3 4

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 7 9 1 2 3 5

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 7 9 2 3 4 5

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .affine (1,3,7,9)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (2,3,4,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,4,5,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def terms14 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation19 : Relation := .fan (0,1,4) 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (0,2,3) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (1,2,3) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (2,5,7) 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 0 8 1 2 3 5

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 2 5 1 3 4 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 4 7 2 3 5 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,2,4,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,4,5,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 3 7 0 1 2 4

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,2,3,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,3,4) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,5,7) 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (3,8,9) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,3,7,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (3,5,7,9)

def clause36 : Clause := [(relation36.index facts false).getD []]

def terms37 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   clause14_holds S hbox hs,
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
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
   clause37_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[50, 36, 48, 38, 13],⟨areaIndex (1,2,5),true,(107451/1000000)⟩⟩, .regular ⟨.polynomial 1,[0, 29, 38, 31, 10],⟨areaIndex (2,5,9),true,(107399/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[38, 31, 37, 32, 11],⟨areaIndex (3,5,7),true,(34843/200000)⟩⟩, .regular ⟨.polynomial 3,[30, 22, 29, 25, 7],⟨areaIndex (4,5,9),true,(117749/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[34, 18, 28, 1, 6],⟨areaIndex (3,5,8),true,(22059/200000)⟩⟩, .regular ⟨.polynomial 5,[22, 33, 20, 35, 1, 34, 9],⟨areaIndex (5,7,9),true,(14319/125000)⟩⟩,
   .regular ⟨.polynomial 6,[21, 36, 29, 28, 32, 3, 6],⟨areaIndex (2,4,7),true,(27451/250000)⟩⟩, .regular ⟨.polynomial 7,[45, 23, 37, 40, 6, 27, 13],⟨areaIndex (2,4,8),true,(101479/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[54, 23, 51, 31, 53, 26, 12],⟨areaIndex (0,7,9),true,(120043/1000000)⟩⟩, .regular ⟨.polynomial 9,[47, 3, 45, 32, 8, 27, 12],⟨areaIndex (1,7,9),true,(51419/500000)⟩⟩,
   .regular ⟨.polynomial 10,[32, 33, 37, 28, 40, 25, 14],⟨areaIndex (5,7,9),true,(134969/1000000)⟩⟩, .regular ⟨.polynomial 11,[46, 1, 29],⟨areaIndex (1,3,9),true,(144419/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(144419/500000)⟩, ⟨areaIndex (5,7,9),true,(134969/1000000)⟩, ⟨areaIndex (1,7,9),true,(51419/500000)⟩,
   ⟨areaIndex (0,7,9),true,(120043/1000000)⟩, ⟨areaIndex (2,4,8),true,(101479/1000000)⟩, ⟨areaIndex (2,4,7),true,(27451/250000)⟩,
   ⟨areaIndex (5,7,9),true,(14319/125000)⟩, ⟨areaIndex (3,5,8),true,(22059/200000)⟩, ⟨areaIndex (4,5,9),true,(117749/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(34843/200000)⟩, ⟨areaIndex (2,5,9),true,(107399/1000000)⟩, ⟨areaIndex (1,2,5),true,(107451/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[41, 5, 33],⟨areaIndex (2,3,4),true,(73951/250000)⟩⟩, .regular ⟨.polynomial 13,[5, 37, 29],⟨areaIndex (2,4,5),true,(287479/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[36],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 15,[53],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 16,[38],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 17,[4],⟨areaIndex (2,4,5),false,(176049/250000)⟩⟩,
   .regular ⟨.polynomial 17,[4],⟨areaIndex (2,3,4),false,(712521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[30, 14, 58, 60, 66, 54, 51],⟨areaIndex (1,7,8),true,(112653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[30, 38, 11, 62, 70, 58, 57],⟨areaIndex (1,2,7),true,(60683/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[30, 50, 56, 0, 28, 27],⟨areaIndex (1,5,7),false,(414383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[31, 51, 57, 1, 6, 5],⟨areaIndex (2,5,7),false,(313263/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[32, 52, 58, 2, 57, 9, 45],⟨areaIndex (4,5,7),true,(71993/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(71993/500000)⟩, ⟨areaIndex (2,5,7),false,(313263/500000)⟩, ⟨areaIndex (1,5,7),false,(414383/500000)⟩,
   ⟨areaIndex (1,2,7),true,(60683/500000)⟩, ⟨areaIndex (1,7,8),true,(112653/1000000)⟩, ⟨areaIndex (2,3,4),false,(712521/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(176049/250000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (2,4,5),true,(287479/1000000)⟩, ⟨areaIndex (2,3,4),true,(73951/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[29, 40, 55, 57, 62, 11, 54],⟨areaIndex (2,3,8),true,(40569/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[30, 41, 56, 58, 4, 18, 50],⟨areaIndex (2,7,8),true,(16109/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[31, 42, 57, 59, 61, 47, 23],⟨areaIndex (3,7,8),true,(101567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[5, 41, 7, 58, 64, 25, 50],⟨areaIndex (2,8,9),true,(94957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[10, 44, 52, 20, 78, 77, 76],⟨areaIndex (0,1,8),true,(29391/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[6, 43, 3, 53, 16, 51, 50],⟨areaIndex (3,4,8),true,(123103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[7, 44, 4, 54, 60, 27],⟨areaIndex (3,5,8),true,(1031/8000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[32, 46, 49, 52, 77, 76, 75],⟨areaIndex (0,2,7),true,(165249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[33, 47, 50, 53, 7, 24, 4],⟨areaIndex (2,7,8),true,(32567/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[18, 22, 51, 30, 71, 17, 70],⟨areaIndex (1,2,7),true,(36717/250000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 48],⟨areaIndex (2,3,5),true,(701417/1000000)⟩⟩, .regular ⟨.polynomial 19,[6, 75, 68],⟨areaIndex (0,1,4),true,(75891/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(75891/250000)⟩, ⟨areaIndex (2,3,5),true,(701417/1000000)⟩, ⟨areaIndex (1,2,7),true,(36717/250000)⟩,
   ⟨areaIndex (2,7,8),true,(32567/250000)⟩, ⟨areaIndex (0,2,7),true,(165249/1000000)⟩, ⟨areaIndex (3,5,8),true,(1031/8000)⟩,
   ⟨areaIndex (3,4,8),true,(123103/1000000)⟩, ⟨areaIndex (0,1,8),true,(29391/250000)⟩, ⟨areaIndex (2,8,9),true,(94957/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(101567/1000000)⟩, ⟨areaIndex (2,7,8),true,(16109/125000)⟩, ⟨areaIndex (2,3,8),true,(40569/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 20,[4, 78, 65],⟨areaIndex (0,2,3),true,(351249/1000000)⟩⟩, .regular ⟨.polynomial 21,[3, 72, 66],⟨areaIndex (1,2,3),true,(83217/250000)⟩⟩,
   .regular ⟨.polynomial 22,[62, 5, 52],⟨areaIndex (2,5,7),true,(79067/250000)⟩⟩, .regular ⟨.polynomial 1,[23, 67, 76, 4, 48],⟨areaIndex (2,5,9),true,(131381/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[76, 69, 75, 5, 49],⟨areaIndex (3,5,7),true,(175209/1000000)⟩⟩, .regular ⟨.polynomial 23,[77, 60, 29, 63, 26],⟨areaIndex (1,3,4),true,(248943/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[26, 11, 78, 66, 25],⟨areaIndex (1,5,8),true,(20357/200000)⟩⟩, .regular ⟨.polynomial 4,[8, 57, 67, 2, 20],⟨areaIndex (3,5,8),true,(32531/250000)⟩⟩,
   .regular ⟨.polynomial 25,[6, 83, 9, 15, 28, 85, 50],⟨areaIndex (0,2,8),true,(35187/250000)⟩⟩, .regular ⟨.polynomial 26,[3, 69, 15, 29, 78, 10, 27],⟨areaIndex (1,3,8),true,(87141/500000)⟩⟩,
   .regular ⟨.polynomial 27,[11, 61, 6, 67, 74, 22, 31],⟨areaIndex (2,4,7),true,(57703/500000)⟩⟩, .regular ⟨.polynomial 7,[9, 63, 12, 80, 31, 17, 53],⟨areaIndex (2,4,8),true,(13183/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(13183/100000)⟩, ⟨areaIndex (2,4,7),true,(57703/500000)⟩, ⟨areaIndex (1,3,8),true,(87141/500000)⟩,
   ⟨areaIndex (0,2,8),true,(35187/250000)⟩, ⟨areaIndex (3,5,8),true,(32531/250000)⟩, ⟨areaIndex (1,5,8),true,(20357/200000)⟩,
   ⟨areaIndex (1,3,4),true,(248943/1000000)⟩, ⟨areaIndex (3,5,7),true,(175209/1000000)⟩, ⟨areaIndex (2,5,9),true,(131381/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(79067/250000)⟩, ⟨areaIndex (1,2,3),true,(83217/250000)⟩, ⟨areaIndex (0,2,3),true,(351249/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 9,[10, 37, 84, 71, 32, 66, 31],⟨areaIndex (1,7,9),true,(140283/1000000)⟩⟩, .regular ⟨.polynomial 10,[71, 72, 35, 67, 14, 64, 30],⟨areaIndex (5,7,9),true,(141211/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 90, 2],⟨areaIndex (0,2,4),true,(182789/500000)⟩⟩, .regular ⟨.polynomial 11,[86, 2, 69],⟨areaIndex (1,3,9),true,(326283/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[85, 9, 68],⟨areaIndex (1,4,5),true,(57557/200000)⟩⟩, .regular ⟨.polynomial 12,[82, 6, 74],⟨areaIndex (2,3,4),true,(150703/500000)⟩⟩,
   .regular ⟨.polynomial 13,[6, 78, 70],⟨areaIndex (2,4,5),true,(31783/100000)⟩⟩, .regular ⟨.polynomial 15,[17],⟨areaIndex (1,2,5),true,(83217/250000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (2,4,5),false,(349297/500000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (2,3,4),false,(68217/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[67, 87, 93, 24, 2, 41],⟨areaIndex (2,5,7),false,(154827/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[68, 88, 94, 25, 6, 4, 81],⟨areaIndex (4,5,7),true,(14923/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(14923/100000)⟩, ⟨areaIndex (2,5,7),false,(154827/250000)⟩, ⟨areaIndex (2,3,4),false,(68217/100000)⟩,
   ⟨areaIndex (2,4,5),false,(349297/500000)⟩, ⟨areaIndex (1,2,5),true,(83217/250000)⟩, ⟨areaIndex (2,4,5),true,(31783/100000)⟩,
   ⟨areaIndex (2,3,4),true,(150703/500000)⟩, ⟨areaIndex (1,4,5),true,(57557/200000)⟩, ⟨areaIndex (1,3,9),true,(326283/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(182789/500000)⟩, ⟨areaIndex (5,7,9),true,(141211/1000000)⟩, ⟨areaIndex (1,7,9),true,(140283/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[66, 16, 17, 14, 97, 88, 20],⟨areaIndex (2,8,9),true,(19951/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[66, 77, 18, 94, 23, 7, 26],⟨areaIndex (2,3,8),true,(346923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[67, 78, 19, 95, 28, 15, 23],⟨areaIndex (2,7,8),true,(69957/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[68, 79, 20, 96, 98, 84, 22],⟨areaIndex (3,7,8),true,(12709/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[7, 80, 88, 16, 114, 28, 112],⟨areaIndex (0,1,8),true,(121031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[6, 79, 2, 89, 11, 87, 86],⟨areaIndex (3,4,8),true,(24859/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[7, 80, 3, 90, 31, 25],⟨areaIndex (3,5,8),true,(3291/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[68, 82, 85, 88, 30, 16, 111],⟨areaIndex (0,2,7),true,(5387/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[69, 83, 86, 89, 6, 20, 7],⟨areaIndex (2,7,8),true,(28303/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[54, 19, 87, 28, 31, 13, 106],⟨areaIndex (1,2,7),true,(41093/250000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 84],⟨areaIndex (2,3,5),true,(350761/500000)⟩⟩, .regular ⟨.polynomial 19,[6, 111, 104],⟨areaIndex (0,1,4),true,(307031/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(307031/1000000)⟩, ⟨areaIndex (2,3,5),true,(350761/500000)⟩, ⟨areaIndex (1,2,7),true,(41093/250000)⟩,
   ⟨areaIndex (2,7,8),true,(28303/200000)⟩, ⟨areaIndex (0,2,7),true,(5387/31250)⟩, ⟨areaIndex (3,5,8),true,(3291/25000)⟩,
   ⟨areaIndex (3,4,8),true,(24859/200000)⟩, ⟨areaIndex (0,1,8),true,(121031/1000000)⟩, ⟨areaIndex (3,7,8),true,(12709/125000)⟩,
   ⟨areaIndex (2,7,8),true,(69957/500000)⟩, ⟨areaIndex (2,3,8),true,(346923/1000000)⟩, ⟨areaIndex (2,8,9),true,(19951/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 20,[4, 114, 101],⟨areaIndex (0,2,3),true,(22399/62500)⟩⟩, .regular ⟨.polynomial 21,[3, 108, 102],⟨areaIndex (1,2,3),true,(87593/250000)⟩⟩,
   .regular ⟨.polynomial 22,[98, 5, 88],⟨areaIndex (2,5,7),true,(65503/200000)⟩⟩, .regular ⟨.polynomial 1,[19, 103, 112, 4, 84],⟨areaIndex (2,5,9),true,(69307/500000)⟩⟩,
   .regular ⟨.polynomial 2,[112, 105, 111, 5, 85],⟨areaIndex (3,5,7),true,(175223/1000000)⟩⟩, .regular ⟨.polynomial 23,[113, 96, 25, 99, 62],⟨areaIndex (1,3,4),true,(31671/125000)⟩⟩,
   .regular ⟨.polynomial 24,[22, 11, 114, 102, 61],⟨areaIndex (1,5,8),true,(55227/500000)⟩⟩, .regular ⟨.polynomial 4,[8, 93, 103, 2, 20],⟨areaIndex (3,5,8),true,(65829/500000)⟩⟩,
   .regular ⟨.polynomial 25,[6, 119, 9, 15, 24, 121, 86],⟨areaIndex (0,2,8),true,(937/6250)⟩⟩, .regular ⟨.polynomial 26,[3, 105, 15, 25, 114, 10, 24],⟨areaIndex (1,3,8),true,(186343/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[11, 97, 6, 103, 110, 22, 67],⟨areaIndex (2,4,7),true,(116893/1000000)⟩⟩, .regular ⟨.polynomial 7,[9, 99, 12, 116, 27, 17, 89],⟨areaIndex (2,4,8),true,(140581/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(140581/1000000)⟩, ⟨areaIndex (2,4,7),true,(116893/1000000)⟩, ⟨areaIndex (1,3,8),true,(186343/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(937/6250)⟩, ⟨areaIndex (3,5,8),true,(65829/500000)⟩, ⟨areaIndex (1,5,8),true,(55227/500000)⟩,
   ⟨areaIndex (1,3,4),true,(31671/125000)⟩, ⟨areaIndex (3,5,7),true,(175223/1000000)⟩, ⟨areaIndex (2,5,9),true,(69307/500000)⟩,
   ⟨areaIndex (2,5,7),true,(65503/200000)⟩, ⟨areaIndex (1,2,3),true,(87593/250000)⟩, ⟨areaIndex (0,2,3),true,(22399/62500)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 10,[106, 107, 29, 102, 13, 99, 26],⟨areaIndex (5,7,9),true,(75823/500000)⟩⟩, .regular ⟨.polynomial 28,[4, 125, 1],⟨areaIndex (0,2,4),true,(383501/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[119, 7, 102],⟨areaIndex (1,4,5),true,(148227/500000)⟩⟩, .regular ⟨.polynomial 12,[116, 4, 108],⟨areaIndex (2,3,4),true,(302893/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[4, 112, 104],⟨areaIndex (2,4,5),true,(326581/1000000)⟩⟩, .regular ⟨.polynomial 15,[15],⟨areaIndex (1,2,5),true,(87593/250000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (2,4,5),false,(697107/1000000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (2,3,4),false,(673419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[101, 121, 127, 22, 2, 75],⟨areaIndex (2,5,7),false,(308481/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[102, 122, 128, 23, 6, 4, 115],⟨areaIndex (4,5,7),true,(30313/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[100, 14, 15, 12, 131, 122, 18],⟨areaIndex (2,8,9),true,(6349/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[100, 111, 16, 128, 21, 7, 24],⟨areaIndex (2,3,8),true,(174977/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(174977/500000)⟩, ⟨areaIndex (2,8,9),true,(6349/62500)⟩, ⟨areaIndex (4,5,7),true,(30313/200000)⟩,
   ⟨areaIndex (2,5,7),false,(308481/500000)⟩, ⟨areaIndex (2,3,4),false,(673419/1000000)⟩, ⟨areaIndex (2,4,5),false,(697107/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(87593/250000)⟩, ⟨areaIndex (2,4,5),true,(326581/1000000)⟩, ⟨areaIndex (2,3,4),true,(302893/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(148227/500000)⟩, ⟨areaIndex (0,2,4),true,(383501/1000000)⟩, ⟨areaIndex (5,7,9),true,(75823/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[101, 112, 17, 129, 26, 13, 21],⟨areaIndex (2,7,8),true,(3603/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[102, 113, 18, 130, 132, 118, 20],⟨areaIndex (3,7,8),true,(101673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[7, 114, 122, 14, 148, 26, 146],⟨areaIndex (0,1,8),true,(121553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[6, 113, 2, 123, 11, 121, 120],⟨areaIndex (3,4,8),true,(62319/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[7, 114, 3, 124, 29, 23],⟨areaIndex (3,5,8),true,(132159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[102, 116, 119, 122, 28, 15, 145],⟨areaIndex (0,2,7),true,(44033/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[103, 117, 120, 123, 6, 18, 7],⟨areaIndex (2,7,8),true,(144559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[88, 18, 121, 26, 29, 13, 140],⟨areaIndex (1,2,7),true,(2703/15625)⟩⟩,
   .regular ⟨.polynomial 18,[6, 118],⟨areaIndex (2,3,5),true,(701523/1000000)⟩⟩, .regular ⟨.polynomial 19,[6, 145, 138],⟨areaIndex (0,1,4),true,(307553/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[2, 141, 135],⟨areaIndex (1,2,3),true,(22437/62500)⟩⟩, .regular ⟨.polynomial 22,[131, 4, 121],⟨areaIndex (2,5,7),true,(330559/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(330559/1000000)⟩, ⟨areaIndex (1,2,3),true,(22437/62500)⟩, ⟨areaIndex (0,1,4),true,(307553/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(701523/1000000)⟩, ⟨areaIndex (1,2,7),true,(2703/15625)⟩, ⟨areaIndex (2,7,8),true,(144559/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(44033/250000)⟩, ⟨areaIndex (3,5,8),true,(132159/1000000)⟩, ⟨areaIndex (3,4,8),true,(62319/500000)⟩,
   ⟨areaIndex (0,1,8),true,(121553/1000000)⟩, ⟨areaIndex (3,7,8),true,(101673/1000000)⟩, ⟨areaIndex (2,7,8),true,(3603/25000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 1,[18, 136, 145, 3, 117],⟨areaIndex (2,5,9),true,(140959/1000000)⟩⟩, .regular ⟨.polynomial 24,[19, 8, 145, 133, 92],⟨areaIndex (1,5,8),true,(22639/200000)⟩⟩,
   .regular ⟨.polynomial 25,[3, 149, 5, 11, 20, 151, 116],⟨areaIndex (0,2,8),true,(19093/125000)⟩⟩, .regular ⟨.polynomial 30,[161, 132, 25, 146, 5, 140, 119],⟨areaIndex (0,3,7),true,(93979/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 127, 3, 133, 140, 18, 97],⟨areaIndex (2,4,7),true,(58723/500000)⟩⟩, .regular ⟨.polynomial 7,[6, 129, 8, 146, 23, 13, 119],⟨areaIndex (2,4,8),true,(14371/100000)⟩⟩,
   .regular ⟨.polynomial 10,[136, 137, 25, 132, 9, 129, 22],⟨areaIndex (5,7,9),true,(6193/40000)⟩⟩, .regular ⟨.polynomial 31,[13, 3, 144],⟨areaIndex (0,2,3),true,(363111/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 156, 2],⟨areaIndex (0,2,4),true,(194727/500000)⟩⟩, .regular ⟨.polynomial 29,[150, 7, 133],⟨areaIndex (1,4,5),true,(59839/200000)⟩⟩,
   .regular ⟨.polynomial 12,[147, 5, 139],⟨areaIndex (2,3,4),true,(151723/500000)⟩⟩, .regular ⟨.polynomial 13,[5, 143, 135],⟨areaIndex (2,4,5),true,(32971/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(32971/100000)⟩, ⟨areaIndex (2,3,4),true,(151723/500000)⟩, ⟨areaIndex (1,4,5),true,(59839/200000)⟩,
   ⟨areaIndex (0,2,4),true,(194727/500000)⟩, ⟨areaIndex (0,2,3),true,(363111/1000000)⟩, ⟨areaIndex (5,7,9),true,(6193/40000)⟩,
   ⟨areaIndex (2,4,8),true,(14371/100000)⟩, ⟨areaIndex (2,4,7),true,(58723/500000)⟩, ⟨areaIndex (0,3,7),true,(93979/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(19093/125000)⟩, ⟨areaIndex (1,5,8),true,(22639/200000)⟩, ⟨areaIndex (2,5,9),true,(140959/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 15,[13],⟨areaIndex (1,2,5),true,(22437/62500)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (2,4,5),false,(348277/500000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (2,3,4),false,(67029/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[132, 152, 158, 19, 2, 106],⟨areaIndex (2,5,7),false,(615807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[133, 153, 159, 20, 6, 4, 146],⟨areaIndex (4,5,7),true,(152351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[130, 141, 15, 158, 21, 12, 17],⟨areaIndex (2,7,8),true,(145787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[4, 142, 150, 12, 176, 20, 174],⟨areaIndex (0,1,8),true,(24329/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[3, 141, 1, 151, 8, 149, 148],⟨areaIndex (3,4,8),true,(124781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 142, 2, 152, 23, 51],⟨areaIndex (3,5,8),true,(132407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[130, 144, 147, 150, 13, 12, 173],⟨areaIndex (0,2,7),true,(177729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[115, 15, 148, 53, 23, 9, 167],⟨areaIndex (1,2,7),true,(35349/200000)⟩⟩, .regular ⟨.polynomial 19,[4, 171, 164],⟨areaIndex (0,1,4),true,(61529/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(61529/200000)⟩, ⟨areaIndex (1,2,7),true,(35349/200000)⟩, ⟨areaIndex (0,2,7),true,(177729/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(132407/1000000)⟩, ⟨areaIndex (3,4,8),true,(124781/1000000)⟩, ⟨areaIndex (0,1,8),true,(24329/200000)⟩,
   ⟨areaIndex (2,7,8),true,(145787/1000000)⟩, ⟨areaIndex (4,5,7),true,(152351/1000000)⟩, ⟨areaIndex (2,5,7),false,(615807/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(67029/100000)⟩, ⟨areaIndex (2,4,5),false,(348277/500000)⟩, ⟨areaIndex (1,2,5),true,(22437/62500)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 21,[1, 167, 161],⟨areaIndex (1,2,3),true,(72549/200000)⟩⟩, .regular ⟨.polynomial 22,[157, 7, 147],⟨areaIndex (2,5,7),true,(331787/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[13, 162, 171, 29, 143],⟨areaIndex (2,5,9),true,(28423/200000)⟩⟩, .regular ⟨.polynomial 24,[14, 6, 171, 159, 118],⟨areaIndex (1,5,8),true,(114549/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[3, 175, 31, 9, 15, 177, 142],⟨areaIndex (0,2,8),true,(153971/1000000)⟩⟩, .regular ⟨.polynomial 30,[187, 158, 20, 172, 5, 166, 145],⟨areaIndex (0,3,7),true,(5919/62500)⟩⟩,
   .regular ⟨.polynomial 27,[33, 153, 3, 159, 166, 13, 123],⟨areaIndex (2,4,7),true,(4707/40000)⟩⟩, .regular ⟨.polynomial 7,[6, 155, 34, 172, 18, 11, 145],⟨areaIndex (2,4,8),true,(145199/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[162, 163, 20, 158, 35, 155, 17],⟨areaIndex (5,7,9),true,(77991/500000)⟩⟩, .regular ⟨.polynomial 31,[11, 3, 170],⟨areaIndex (0,2,3),true,(365433/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 182, 2],⟨areaIndex (0,2,4),true,(39217/100000)⟩⟩, .regular ⟨.polynomial 29,[176, 7, 159],⟨areaIndex (1,4,5),true,(300549/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(300549/1000000)⟩, ⟨areaIndex (0,2,4),true,(39217/100000)⟩, ⟨areaIndex (0,2,3),true,(365433/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(77991/500000)⟩, ⟨areaIndex (2,4,8),true,(145199/1000000)⟩, ⟨areaIndex (2,4,7),true,(4707/40000)⟩,
   ⟨areaIndex (0,3,7),true,(5919/62500)⟩, ⟨areaIndex (0,2,8),true,(153971/1000000)⟩, ⟨areaIndex (1,5,8),true,(114549/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(28423/200000)⟩, ⟨areaIndex (2,5,7),true,(331787/1000000)⟩, ⟨areaIndex (1,2,3),true,(72549/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 12,[173, 5, 165],⟨areaIndex (2,3,4),true,(12147/40000)⟩⟩, .regular ⟨.polynomial 13,[5, 169, 161],⟨areaIndex (2,4,5),true,(331199/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[13],⟨areaIndex (1,2,5),true,(72549/200000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (2,4,5),false,(27853/40000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (2,3,4),false,(668801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[158, 178, 184, 18, 2, 132],⟨areaIndex (2,5,7),false,(76913/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[159, 179, 185, 19, 6, 4, 172],⟨areaIndex (4,5,7),true,(38183/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[156, 167, 15, 184, 20, 12, 17],⟨areaIndex (2,7,8),true,(146493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[4, 168, 176, 12, 202, 20, 200],⟨areaIndex (0,1,8),true,(121667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[3, 167, 1, 177, 8, 175, 174],⟨areaIndex (3,4,8),true,(62421/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 168, 2, 178, 49, 77],⟨areaIndex (3,5,8),true,(26503/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[156, 170, 173, 176, 13, 12, 199],⟨areaIndex (0,2,7),true,(89241/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(89241/500000)⟩, ⟨areaIndex (3,5,8),true,(26503/200000)⟩, ⟨areaIndex (3,4,8),true,(62421/500000)⟩,
   ⟨areaIndex (0,1,8),true,(121667/1000000)⟩, ⟨areaIndex (2,7,8),true,(146493/1000000)⟩, ⟨areaIndex (4,5,7),true,(38183/250000)⟩,
   ⟨areaIndex (2,5,7),false,(76913/125000)⟩, ⟨areaIndex (2,3,4),false,(668801/1000000)⟩, ⟨areaIndex (2,4,5),false,(27853/40000)⟩,
   ⟨areaIndex (1,2,5),true,(72549/200000)⟩, ⟨areaIndex (2,4,5),true,(331199/1000000)⟩, ⟨areaIndex (2,3,4),true,(12147/40000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[141, 15, 174, 79, 23, 9, 193],⟨areaIndex (1,2,7),true,(178323/1000000)⟩⟩, .regular ⟨.polynomial 19,[4, 197, 190],⟨areaIndex (0,1,4),true,(307667/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 193, 187],⟨areaIndex (1,2,3),true,(364323/1000000)⟩⟩, .regular ⟨.polynomial 22,[183, 7, 173],⟨areaIndex (2,5,7),true,(332493/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[13, 188, 197, 55, 169],⟨areaIndex (2,5,9),true,(71309/500000)⟩⟩, .regular ⟨.polynomial 24,[14, 6, 197, 185, 144],⟨areaIndex (1,5,8),true,(5757/50000)⟩⟩,
   .regular ⟨.polynomial 25,[3, 201, 57, 9, 15, 203, 168],⟨areaIndex (0,2,8),true,(19311/125000)⟩⟩, .regular ⟨.polynomial 30,[213, 184, 20, 198, 5, 192, 171],⟨areaIndex (0,3,7),true,(11879/125000)⟩⟩,
   .regular ⟨.polynomial 27,[59, 179, 3, 185, 192, 13, 149],⟨areaIndex (2,4,7),true,(5889/50000)⟩⟩, .regular ⟨.polynomial 7,[6, 181, 60, 198, 18, 11, 171],⟨areaIndex (2,4,8),true,(145843/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[188, 189, 20, 184, 61, 181, 17],⟨areaIndex (5,7,9),true,(156537/1000000)⟩⟩, .regular ⟨.polynomial 31,[11, 3, 196],⟨areaIndex (0,2,3),true,(183257/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(183257/500000)⟩, ⟨areaIndex (5,7,9),true,(156537/1000000)⟩, ⟨areaIndex (2,4,8),true,(145843/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(5889/50000)⟩, ⟨areaIndex (0,3,7),true,(11879/125000)⟩, ⟨areaIndex (0,2,8),true,(19311/125000)⟩,
   ⟨areaIndex (1,5,8),true,(5757/50000)⟩, ⟨areaIndex (2,5,9),true,(71309/500000)⟩, ⟨areaIndex (2,5,7),true,(332493/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(364323/1000000)⟩, ⟨areaIndex (0,1,4),true,(307667/1000000)⟩, ⟨areaIndex (1,2,7),true,(178323/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 28,[5, 208, 2],⟨areaIndex (0,2,4),true,(393331/1000000)⟩⟩, .regular ⟨.polynomial 29,[202, 7, 185],⟨areaIndex (1,4,5),true,(15057/50000)⟩⟩,
   .regular ⟨.polynomial 12,[199, 5, 191],⟨areaIndex (2,3,4),true,(15189/50000)⟩⟩, .regular ⟨.polynomial 13,[5, 195, 187],⟨areaIndex (2,4,5),true,(331843/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[13],⟨areaIndex (1,2,5),true,(364323/1000000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (2,4,5),false,(34811/50000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (2,3,4),false,(668157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[184, 204, 210, 18, 2, 158],⟨areaIndex (2,5,7),false,(615093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[185, 205, 211, 19, 6, 4, 198],⟨areaIndex (4,5,7),true,(76449/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[182, 193, 15, 210, 20, 12, 17],⟨areaIndex (2,7,8),true,(146817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[4, 194, 202, 12, 228, 20, 226],⟨areaIndex (0,1,8),true,(60837/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[3, 193, 1, 203, 8, 201, 200],⟨areaIndex (3,4,8),true,(124869/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(124869/1000000)⟩, ⟨areaIndex (0,1,8),true,(60837/500000)⟩, ⟨areaIndex (2,7,8),true,(146817/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(76449/500000)⟩, ⟨areaIndex (2,5,7),false,(615093/1000000)⟩, ⟨areaIndex (2,3,4),false,(668157/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(34811/50000)⟩, ⟨areaIndex (1,2,5),true,(364323/1000000)⟩, ⟨areaIndex (2,4,5),true,(331843/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(15189/50000)⟩, ⟨areaIndex (1,4,5),true,(15057/50000)⟩, ⟨areaIndex (0,2,4),true,(393331/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 194, 2, 204, 75, 103],⟨areaIndex (3,5,8),true,(132561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[182, 196, 199, 202, 13, 12, 225],⟨areaIndex (0,2,7),true,(178817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[167, 15, 200, 105, 23, 9, 219],⟨areaIndex (1,2,7),true,(89507/500000)⟩⟩, .regular ⟨.polynomial 19,[4, 223, 216],⟨areaIndex (0,1,4),true,(153837/500000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 219, 213],⟨areaIndex (1,2,3),true,(182507/500000)⟩⟩, .regular ⟨.polynomial 22,[209, 7, 199],⟨areaIndex (2,5,7),true,(332817/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[13, 214, 223, 81, 195],⟨areaIndex (2,5,9),true,(142829/1000000)⟩⟩, .regular ⟨.polynomial 24,[14, 6, 223, 211, 170],⟨areaIndex (1,5,8),true,(115389/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[3, 227, 83, 9, 15, 229, 194],⟨areaIndex (0,2,8),true,(77353/500000)⟩⟩, .regular ⟨.polynomial 30,[239, 210, 20, 224, 5, 218, 197],⟨areaIndex (0,3,7),true,(23793/250000)⟩⟩,
   .regular ⟨.polynomial 27,[85, 205, 3, 211, 218, 13, 175],⟨areaIndex (2,4,7),true,(1841/15625)⟩⟩, .regular ⟨.polynomial 7,[6, 207, 86, 224, 18, 11, 197],⟨areaIndex (2,4,8),true,(36529/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(36529/250000)⟩, ⟨areaIndex (2,4,7),true,(1841/15625)⟩, ⟨areaIndex (0,3,7),true,(23793/250000)⟩,
   ⟨areaIndex (0,2,8),true,(77353/500000)⟩, ⟨areaIndex (1,5,8),true,(115389/1000000)⟩, ⟨areaIndex (2,5,9),true,(142829/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(332817/1000000)⟩, ⟨areaIndex (1,2,3),true,(182507/500000)⟩, ⟨areaIndex (0,1,4),true,(153837/500000)⟩,
   ⟨areaIndex (1,2,7),true,(89507/500000)⟩, ⟨areaIndex (0,2,7),true,(178817/1000000)⟩, ⟨areaIndex (3,5,8),true,(132561/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 10,[214, 215, 20, 210, 87, 207, 17],⟨areaIndex (5,7,9),true,(156777/1000000)⟩⟩, .regular ⟨.polynomial 31,[11, 3, 222],⟨areaIndex (0,2,3),true,(366989/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 234, 2],⟨areaIndex (0,2,4),true,(196911/500000)⟩⟩, .regular ⟨.polynomial 29,[228, 7, 211],⟨areaIndex (1,4,5),true,(301389/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[225, 5, 217],⟨areaIndex (2,3,4),true,(18989/62500)⟩⟩, .regular ⟨.polynomial 13,[5, 221, 213],⟨areaIndex (2,4,5),true,(83029/250000)⟩⟩,
   .regular ⟨.polynomial 15,[13],⟨areaIndex (1,2,5),true,(182507/500000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (2,4,5),false,(43511/62500)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (2,3,4),false,(166971/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[210, 230, 236, 18, 2, 184],⟨areaIndex (2,5,7),false,(123/200)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[211, 231, 237, 19, 6, 4, 224],⟨areaIndex (4,5,7),true,(19121/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[208, 219, 15, 236, 20, 12, 17],⟨areaIndex (2,7,8),true,(146959/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(146959/1000000)⟩, ⟨areaIndex (4,5,7),true,(19121/125000)⟩, ⟨areaIndex (2,5,7),false,(123/200)⟩,
   ⟨areaIndex (2,3,4),false,(166971/250000)⟩, ⟨areaIndex (2,4,5),false,(43511/62500)⟩, ⟨areaIndex (1,2,5),true,(182507/500000)⟩,
   ⟨areaIndex (2,4,5),true,(83029/250000)⟩, ⟨areaIndex (2,3,4),true,(18989/62500)⟩, ⟨areaIndex (1,4,5),true,(301389/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(196911/500000)⟩, ⟨areaIndex (0,2,3),true,(366989/1000000)⟩, ⟨areaIndex (5,7,9),true,(156777/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[4, 220, 228, 12, 254, 20, 252],⟨areaIndex (0,1,8),true,(121677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[3, 219, 1, 229, 8, 227, 226],⟨areaIndex (3,4,8),true,(1561/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 220, 2, 230, 101, 129],⟨areaIndex (3,5,8),true,(132581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[208, 222, 225, 228, 13, 12, 251],⟨areaIndex (0,2,7),true,(89481/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[193, 15, 226, 131, 23, 9, 245],⟨areaIndex (1,2,7),true,(44829/250000)⟩⟩, .regular ⟨.polynomial 19,[4, 249, 242],⟨areaIndex (0,1,4),true,(307677/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 245, 239],⟨areaIndex (1,2,3),true,(91329/250000)⟩⟩, .regular ⟨.polynomial 22,[235, 7, 225],⟨areaIndex (2,5,7),true,(332959/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[13, 240, 249, 107, 221],⟨areaIndex (2,5,9),true,(71461/500000)⟩⟩, .regular ⟨.polynomial 24,[14, 6, 249, 237, 196],⟨areaIndex (1,5,8),true,(115499/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[3, 253, 109, 9, 15, 255, 220],⟨areaIndex (0,2,8),true,(154801/1000000)⟩⟩, .regular ⟨.polynomial 30,[265, 236, 20, 250, 5, 244, 223],⟨areaIndex (0,3,7),true,(95231/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(95231/1000000)⟩, ⟨areaIndex (0,2,8),true,(154801/1000000)⟩, ⟨areaIndex (1,5,8),true,(115499/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(71461/500000)⟩, ⟨areaIndex (2,5,7),true,(332959/1000000)⟩, ⟨areaIndex (1,2,3),true,(91329/250000)⟩,
   ⟨areaIndex (0,1,4),true,(307677/1000000)⟩, ⟨areaIndex (1,2,7),true,(44829/250000)⟩, ⟨areaIndex (0,2,7),true,(89481/500000)⟩,
   ⟨areaIndex (3,5,8),true,(132581/1000000)⟩, ⟨areaIndex (3,4,8),true,(1561/12500)⟩, ⟨areaIndex (0,1,8),true,(121677/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 27,[111, 231, 3, 237, 244, 13, 201],⟨areaIndex (2,4,7),true,(29461/250000)⟩⟩, .regular ⟨.polynomial 7,[6, 233, 112, 250, 18, 11, 223],⟨areaIndex (2,4,8),true,(36559/250000)⟩⟩,
   .regular ⟨.polynomial 10,[240, 241, 20, 236, 113, 233, 17],⟨areaIndex (5,7,9),true,(156879/1000000)⟩⟩, .regular ⟨.polynomial 31,[11, 3, 248],⟨areaIndex (0,2,3),true,(367193/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 260, 2],⟨areaIndex (0,2,4),true,(394037/1000000)⟩⟩, .regular ⟨.polynomial 29,[254, 7, 237],⟨areaIndex (1,4,5),true,(301499/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[251, 5, 243],⟨areaIndex (2,3,4),true,(75961/250000)⟩⟩, .regular ⟨.polynomial 13,[5, 247, 239],⟨areaIndex (2,4,5),true,(83059/250000)⟩⟩,
   .regular ⟨.polynomial 15,[13],⟨areaIndex (1,2,5),true,(91329/250000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (2,4,5),false,(174039/250000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (2,3,4),false,(166941/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[236, 256, 262, 18, 2, 210],⟨areaIndex (2,5,7),false,(7687/12500)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(7687/12500)⟩, ⟨areaIndex (2,3,4),false,(166941/250000)⟩, ⟨areaIndex (2,4,5),false,(174039/250000)⟩,
   ⟨areaIndex (1,2,5),true,(91329/250000)⟩, ⟨areaIndex (2,4,5),true,(83059/250000)⟩, ⟨areaIndex (2,3,4),true,(75961/250000)⟩,
   ⟨areaIndex (1,4,5),true,(301499/1000000)⟩, ⟨areaIndex (0,2,4),true,(394037/1000000)⟩, ⟨areaIndex (0,2,3),true,(367193/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(156879/1000000)⟩, ⟨areaIndex (2,4,8),true,(36559/250000)⟩, ⟨areaIndex (2,4,7),true,(29461/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[237, 257, 263, 19, 6, 4, 250],⟨areaIndex (4,5,7),true,(152999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[234, 245, 15, 262, 20, 12, 17],⟨areaIndex (2,7,8),true,(147021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[4, 246, 254, 12, 280, 20, 278],⟨areaIndex (0,1,8),true,(60839/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[3, 245, 1, 255, 8, 253, 252],⟨areaIndex (3,4,8),true,(24977/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 246, 2, 256, 127, 155],⟨areaIndex (3,5,8),true,(132589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[234, 248, 251, 254, 13, 12, 277],⟨areaIndex (0,2,7),true,(7161/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[219, 15, 252, 157, 23, 9, 271],⟨areaIndex (1,2,7),true,(179447/1000000)⟩⟩, .regular ⟨.polynomial 19,[4, 275, 268],⟨areaIndex (0,1,4),true,(153839/500000)⟩⟩,
   .regular ⟨.polynomial 20,[2, 20, 265],⟨areaIndex (0,2,3),true,(45907/125000)⟩⟩, .regular ⟨.polynomial 32,[278, 277, 5],⟨areaIndex (0,3,4),true,(62177/200000)⟩⟩,
   .regular ⟨.polynomial 21,[3, 273, 267],⟨areaIndex (1,2,3),true,(365447/1000000)⟩⟩, .regular ⟨.polynomial 22,[263, 9, 253],⟨areaIndex (2,5,7),true,(333021/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(333021/1000000)⟩, ⟨areaIndex (1,2,3),true,(365447/1000000)⟩, ⟨areaIndex (0,3,4),true,(62177/200000)⟩,
   ⟨areaIndex (0,2,3),true,(45907/125000)⟩, ⟨areaIndex (0,1,4),true,(153839/500000)⟩, ⟨areaIndex (1,2,7),true,(179447/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(7161/40000)⟩, ⟨areaIndex (3,5,8),true,(132589/1000000)⟩, ⟨areaIndex (3,4,8),true,(24977/200000)⟩,
   ⟨areaIndex (0,1,8),true,(60839/500000)⟩, ⟨areaIndex (2,7,8),true,(147021/1000000)⟩, ⟨areaIndex (4,5,7),true,(152999/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 1,[15, 268, 277, 135, 249],⟨areaIndex (2,5,9),true,(71481/500000)⟩⟩, .regular ⟨.polynomial 24,[16, 8, 277, 265, 224],⟨areaIndex (1,5,8),true,(57773/500000)⟩⟩,
   .regular ⟨.polynomial 25,[3, 281, 137, 11, 17, 283, 248],⟨areaIndex (0,2,8),true,(77421/500000)⟩⟩, .regular ⟨.polynomial 30,[293, 264, 22, 278, 7, 272, 251],⟨areaIndex (0,3,7),true,(95257/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[139, 259, 3, 265, 272, 15, 229],⟨areaIndex (2,4,7),true,(29463/250000)⟩⟩, .regular ⟨.polynomial 7,[6, 261, 140, 278, 20, 13, 251],⟨areaIndex (2,4,8),true,(9143/62500)⟩⟩,
   .regular ⟨.polynomial 8,[9, 261, 8, 269, 25, 264, 19],⟨areaIndex (0,7,9),true,(149323/1000000)⟩⟩, .regular ⟨.polynomial 9,[8, 28, 283, 270, 22, 265, 230],⟨areaIndex (1,7,9),true,(16281/100000)⟩⟩,
   .regular ⟨.polynomial 10,[270, 271, 24, 266, 143, 263, 21],⟨areaIndex (5,7,9),true,(39231/250000)⟩⟩, .regular ⟨.polynomial 31,[15, 5, 278],⟨areaIndex (0,2,3),true,(183641/500000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 290, 4],⟨areaIndex (0,2,4),true,(39413/100000)⟩⟩, .regular ⟨.polynomial 29,[284, 9, 267],⟨areaIndex (1,4,5),true,(150773/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(150773/500000)⟩, ⟨areaIndex (0,2,4),true,(39413/100000)⟩, ⟨areaIndex (0,2,3),true,(183641/500000)⟩,
   ⟨areaIndex (5,7,9),true,(39231/250000)⟩, ⟨areaIndex (1,7,9),true,(16281/100000)⟩, ⟨areaIndex (0,7,9),true,(149323/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(9143/62500)⟩, ⟨areaIndex (2,4,7),true,(29463/250000)⟩, ⟨areaIndex (0,3,7),true,(95257/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(77421/500000)⟩, ⟨areaIndex (1,5,8),true,(57773/500000)⟩, ⟨areaIndex (2,5,9),true,(71481/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 12,[281, 7, 273],⟨areaIndex (2,3,4),true,(75963/250000)⟩⟩, .regular ⟨.polynomial 13,[7, 277, 269],⟨areaIndex (2,4,5),true,(5192/15625)⟩⟩,
   .regular ⟨.polynomial 15,[15],⟨areaIndex (1,2,5),true,(365447/1000000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (2,4,5),false,(174037/250000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (2,3,4),false,(10433/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[269, 290, 297, 26, 10, 9, 272],⟨areaIndex (7,8,9),true,(54601/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[267, 287, 293, 23, 27, 15, 299],⟨areaIndex (0,7,8),true,(10513/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[268, 288, 294, 24, 4, 242],⟨areaIndex (2,5,7),false,(307471/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[269, 289, 295, 25, 8, 6, 282],⟨areaIndex (4,5,7),true,(38253/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[266, 277, 19, 294, 26, 16, 21],⟨areaIndex (2,7,8),true,(18381/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[6, 278, 286, 16, 312, 26, 310],⟨areaIndex (0,1,8),true,(121679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[3, 277, 1, 287, 10, 285, 284],⟨areaIndex (3,4,8),true,(124887/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(124887/1000000)⟩, ⟨areaIndex (0,1,8),true,(121679/1000000)⟩, ⟨areaIndex (2,7,8),true,(18381/125000)⟩,
   ⟨areaIndex (4,5,7),true,(38253/250000)⟩, ⟨areaIndex (2,5,7),false,(307471/500000)⟩, ⟨areaIndex (0,7,8),true,(10513/100000)⟩,
   ⟨areaIndex (7,8,9),true,(54601/500000)⟩, ⟨areaIndex (2,3,4),false,(10433/15625)⟩, ⟨areaIndex (2,4,5),false,(174037/250000)⟩,
   ⟨areaIndex (1,2,5),true,(365447/1000000)⟩, ⟨areaIndex (2,4,5),true,(5192/15625)⟩, ⟨areaIndex (2,3,4),true,(75963/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[265, 279, 282, 285, 14, 13, 308],⟨areaIndex (0,2,7),true,(44763/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[250, 16, 283, 188, 26, 10, 302],⟨areaIndex (1,2,7),true,(11219/62500)⟩⟩,
   .regular ⟨.polynomial 19,[3, 306, 299],⟨areaIndex (0,1,4),true,(307679/1000000)⟩⟩, .regular ⟨.polynomial 20,[2, 23, 296],⟨areaIndex (0,2,3),true,(367309/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[309, 308, 4],⟨areaIndex (0,3,4),true,(310887/1000000)⟩⟩, .regular ⟨.polynomial 33,[308, 10, 283],⟨areaIndex (0,5,7),true,(29113/100000)⟩⟩,
   .regular ⟨.polynomial 21,[4, 305, 299],⟨areaIndex (1,2,3),true,(5711/15625)⟩⟩, .regular ⟨.polynomial 22,[295, 9, 285],⟨areaIndex (2,5,7),true,(41631/125000)⟩⟩,
   .regular ⟨.polynomial 34,[174, 290, 14],⟨areaIndex (3,8,9),true,(2431/8000)⟩⟩, .regular ⟨.polynomial 1,[18, 301, 310, 168, 282],⟨areaIndex (2,5,9),true,(7149/50000)⟩⟩,
   .regular ⟨.polynomial 30,[324, 295, 23, 309, 7, 303, 282],⟨areaIndex (0,3,7),true,(23817/250000)⟩⟩, .regular ⟨.polynomial 27,[170, 290, 1, 296, 303, 14, 260],⟨areaIndex (2,4,7),true,(3683/31250)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(3683/31250)⟩, ⟨areaIndex (0,3,7),true,(23817/250000)⟩, ⟨areaIndex (2,5,9),true,(7149/50000)⟩,
   ⟨areaIndex (3,8,9),true,(2431/8000)⟩, ⟨areaIndex (2,5,7),true,(41631/125000)⟩, ⟨areaIndex (1,2,3),true,(5711/15625)⟩,
   ⟨areaIndex (0,5,7),true,(29113/100000)⟩, ⟨areaIndex (0,3,4),true,(310887/1000000)⟩, ⟨areaIndex (0,2,3),true,(367309/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(307679/1000000)⟩, ⟨areaIndex (1,2,7),true,(11219/62500)⟩, ⟨areaIndex (0,2,7),true,(44763/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 8,[8, 291, 7, 299, 25, 294, 19],⟨areaIndex (0,7,9),true,(29871/200000)⟩⟩, .regular ⟨.polynomial 9,[6, 28, 313, 300, 22, 295, 260],⟨areaIndex (1,7,9),true,(162851/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[300, 301, 24, 296, 173, 293, 21],⟨areaIndex (5,7,9),true,(9809/62500)⟩⟩, .regular ⟨.polynomial 35,[4, 2, 297],⟨areaIndex (0,3,9),true,(337623/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[315, 2, 298],⟨areaIndex (1,3,9),true,(348851/1000000)⟩⟩, .regular ⟨.polynomial 12,[310, 5, 302],⟨areaIndex (2,3,4),true,(18991/62500)⟩⟩,
   .regular ⟨.polynomial 36,[205, 300, 3],⟨areaIndex (3,5,9),true,(425167/1000000)⟩⟩, .regular ⟨.polynomial 37,[16],⟨areaIndex (1,3,4),false,(692321/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[13],⟨areaIndex (1,2,5),true,(5711/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[270, 6, 303, 208, 14, 0, 322],⟨areaIndex (1,2,7),true,(179529/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(179529/1000000)⟩, ⟨areaIndex (1,2,5),true,(5711/15625)⟩, ⟨areaIndex (1,3,4),false,(692321/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(425167/1000000)⟩, ⟨areaIndex (2,3,4),true,(18991/62500)⟩, ⟨areaIndex (1,3,9),true,(348851/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(337623/1000000)⟩, ⟨areaIndex (5,7,9),true,(9809/62500)⟩, ⟨areaIndex (1,7,9),true,(162851/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(29871/200000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(337623/1000000)⟩, ⟨areaIndex (0,5,7),true,(29113/100000)⟩, ⟨areaIndex (1,2,3),true,(5711/15625)⟩,
   ⟨areaIndex (1,2,7),true,(179529/1000000)⟩, ⟨areaIndex (1,3,4),false,(692321/1000000)⟩, ⟨areaIndex (1,3,9),true,(348851/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(162851/1000000)⟩, ⟨areaIndex (2,3,4),true,(18991/62500)⟩,
   ⟨areaIndex (2,4,7),true,(3683/31250)⟩, ⟨areaIndex (2,5,7),true,(41631/125000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,9),true,(425167/1000000)⟩, ⟨areaIndex (3,8,9),true,(2431/8000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state23.contains) = true := by decide +kernel
  intro e he
  exact hb24 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmppmStage0
