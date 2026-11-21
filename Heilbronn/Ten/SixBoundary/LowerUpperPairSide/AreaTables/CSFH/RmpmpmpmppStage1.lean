module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmpmpmpp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmpmppStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((118677/1000000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((55073/200000),(907/1000)), ((119863/1000000),(374293/500000)), ((21133/200000),(95181/125000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(119149/157000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,4,7) false, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,4),false,(88890494237/100000000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (88890494237/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .six 1 3 2 4 5 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .six 3 5 0 1 4 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 3 5 0 2 4 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .affine (0,1,4,8)

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .affine (0,2,4,8)

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .affine (1,4,5,8)

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (2,4,5,8)

def clause8 : Clause := [(relation8.index facts true).getD []]

def terms9 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause9 : Clause := [(terms9.index facts).getD []]

theorem clause9_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause9).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms10 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause10 : Clause := [(terms10.index facts).getD []]

theorem clause10_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause10).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms11 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms12 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation14 : Relation := .fan (0,1,3) 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .fan (0,1,4) 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .fan (0,1,9) 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (0,2,4) 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (0,4,7) 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .fan (0,4,9) 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .fan (1,3,8) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (1,5,9) 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .fan (2,3,4) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (2,3,8) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,4,5) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (4,5,7) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 0 4 1 3 5 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 0 4 2 3 5 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 1 3 0 2 4 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 2 4 0 3 5 8

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 2 4 0 3 7 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 4 7 1 2 3 5

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 7 9 2 3 4 5

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (0,1,3,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (0,2,3,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,2,7,9)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (0,3,4,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (1,3,4,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,4,7,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def terms39 : SignedPoly := [((-1),[(0,4,7),(0,1,4)]), ((1023/1000),[(0,4,7)]), ((-1023/1000),[(1,4,7)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms40 : SignedPoly := [((-1),[(0,4,7),(0,3,4)]), ((1023/1000),[(0,4,7)]), ((-1023/1000),[(0,3,7)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation41 : Relation := .fan (1,3,4) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,4,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨0,1,5,8,9⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨3,0,1,4,9⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (1,4,7,9)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (3,4,5,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (0,3,4) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (1,3,5) 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (1,4,9) 7

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (3,4,5) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 5 8 0 1 3 4

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (0,4,8,9)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨0,1,3,5,8⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (0,2,3) 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 2 7 0 1 3 4

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 2 7 1 3 4 5

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 5 8 0 2 3 4

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 5 8 1 3 4 9

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 7 9 0 1 3 4

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 7 9 0 1 4 5

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (1,5,7,9)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (2,5,7,9)

def clause68 : Clause := [(relation68.index facts true).getD []]

def terms69 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause69 : Clause := [(terms69.index facts).getD []]

theorem clause69_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause69).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms69 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms69,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms70 : SignedPoly := [((1),[(0,1,3),(1,3,8)]), ((-1023/1000),[(0,1,3)]), ((1023/1000),[(0,1,8)])]

def clause70 : Clause := [(terms70.index facts).getD []]

theorem clause70_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause70).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms70 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 8) (e := 3) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms70,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation71 : Relation := .fan (2,8,9) 7

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨1,0,2,4,7⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 1 7 2 3 8 9

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .affine (0,1,7,9)

def clause74 : Clause := [(relation74.index facts false).getD []]

def terms75 : SignedPoly := [((1),[(1,4,5),(4,5,7)]), ((-1023/1000),[(1,4,5)]), ((-1023/1000),[(1,5,7)])]

def clause75 : Clause := [(terms75.index facts).getD []]

theorem clause75_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause75).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms75 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 1) (c := 2) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms75,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation76 : Relation := .fan (2,5,9) 7

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 1 7 2 3 5 9

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .affine (2,3,5,7)

def clause78 : Clause := [(relation78.index facts true).getD []]

def terms79 : SignedPoly := [((-1),[(0,1,4),(0,4,7)]), ((-1023/1000),[(0,1,4)]), ((1023/1000),[(0,1,7)])]

def clause79 : Clause := [(terms79.index facts).getD []]

theorem clause79_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause79).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms79 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms79,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   clause9_holds S hbox hs,
   clause10_holds S hbox hs,
   clause11_holds S hbox hs,
   clause12_holds S hs,
   clause13_holds S hs,
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   clause39_holds S hs,
   clause40_holds S hs,
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   clause69_holds S hbox hs,
   clause70_holds S hs,
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   clause75_holds S hs,
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   clause79_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[34, 9, 30, 13, 0],⟨areaIndex (1,5,8),true,(13833/125000)⟩⟩, .regular ⟨.polynomial 1,[26, 10, 22, 14, 1],⟨areaIndex (2,5,8),true,(13833/125000)⟩⟩,
   .regular ⟨.polynomial 2,[23, 35, 12, 42, 22, 36, 4],⟨areaIndex (2,5,7),true,(101899/1000000)⟩⟩, .regular ⟨.polynomial 3,[65, 16, 32, 55, 49, 37, 3],⟨areaIndex (0,1,8),true,(125473/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[61, 17, 23, 56, 50, 29, 4],⟨areaIndex (0,2,8),true,(125473/1000000)⟩⟩, .regular ⟨.polynomial 5,[1, 51, 34],⟨areaIndex (0,1,4),true,(311473/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 52, 25],⟨areaIndex (0,2,4),true,(311473/1000000)⟩⟩, .regular ⟨.polynomial 7,[36, 6, 16],⟨areaIndex (1,4,5),true,(37083/125000)⟩⟩,
   .regular ⟨.polynomial 8,[27, 6, 17],⟨areaIndex (2,4,5),true,(37083/125000)⟩⟩, .regular ⟨.polynomial 9,[62],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 9,[73],⟨areaIndex (0,3,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 10,[46],⟨areaIndex (0,1,4),false,(721/1000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(721/1000)⟩, ⟨areaIndex (0,3,4),false,(721/1000)⟩, ⟨areaIndex (0,1,3),false,(721/1000)⟩,
   ⟨areaIndex (2,4,5),true,(37083/125000)⟩, ⟨areaIndex (1,4,5),true,(37083/125000)⟩, ⟨areaIndex (0,2,4),true,(311473/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(311473/1000000)⟩, ⟨areaIndex (0,2,8),true,(125473/1000000)⟩, ⟨areaIndex (0,1,8),true,(125473/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(101899/1000000)⟩, ⟨areaIndex (2,5,8),true,(13833/125000)⟩, ⟨areaIndex (1,5,8),true,(13833/125000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[6],⟨areaIndex (1,3,4),false,(688527/1000000)⟩⟩, .regular ⟨.polynomial 11,[4],⟨areaIndex (2,4,9),false,(87917/125000)⟩⟩,
   .regular ⟨.polynomial 11,[32],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 12,[31],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 13,[7],⟨areaIndex (2,3,4),false,(87917/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[7, 50, 68, 77, 71, 53, 39],⟨areaIndex (2,7,9),true,(116991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[6, 47, 64, 14, 8, 5],⟨areaIndex (1,3,8),false,(622349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[22, 1, 60, 74, 72, 45, 33],⟨areaIndex (3,4,7),true,(933/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[23, 2, 61, 75, 70, 43, 31],⟨areaIndex (3,7,8),true,(4717/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[24, 3, 62, 76, 64, 19, 25],⟨areaIndex (5,7,8),true,(95367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[3, 1, 50, 55, 58, 44, 39],⟨areaIndex (2,7,9),true,(60397/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[24, 32, 22, 52, 61, 43, 20],⟨areaIndex (2,7,8),true,(46969/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(46969/500000)⟩, ⟨areaIndex (2,7,9),true,(60397/500000)⟩, ⟨areaIndex (5,7,8),true,(95367/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(4717/40000)⟩, ⟨areaIndex (3,4,7),true,(933/6250)⟩, ⟨areaIndex (1,3,8),false,(622349/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(116991/1000000)⟩, ⟨areaIndex (2,3,4),false,(87917/125000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,4,9),false,(87917/125000)⟩, ⟨areaIndex (1,3,4),false,(688527/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 4, 44, 48, 63, 58, 16],⟨areaIndex (1,5,7),true,(81317/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[8, 5, 45, 49, 62, 57, 54],⟨areaIndex (1,7,8),true,(58797/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[12, 33, 3, 46, 90, 20, 85],⟨areaIndex (0,1,7),true,(31023/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[27, 36, 40, 42, 90, 21, 88],⟨areaIndex (0,1,8),true,(157407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[28, 37, 41, 43, 86, 21, 84],⟨areaIndex (0,2,8),true,(157407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[29, 38, 42, 44, 80, 76, 73],⟨areaIndex (0,7,8),true,(61309/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[30, 39, 43, 45, 79, 75, 72],⟨areaIndex (0,8,9),true,(61309/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[31, 40, 44, 46, 56, 22],⟨areaIndex (2,5,8),true,(28369/250000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 83, 65],⟨areaIndex (0,1,3),true,(68223/200000)⟩⟩, .regular ⟨.polynomial 15,[5, 79, 62],⟨areaIndex (0,1,4),true,(343407/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 75, 61],⟨areaIndex (0,1,9),true,(68223/200000)⟩⟩, .regular ⟨.polynomial 17,[6, 81, 54],⟨areaIndex (0,2,4),true,(343407/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(343407/1000000)⟩, ⟨areaIndex (0,1,9),true,(68223/200000)⟩, ⟨areaIndex (0,1,4),true,(343407/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(68223/200000)⟩, ⟨areaIndex (2,5,8),true,(28369/250000)⟩, ⟨areaIndex (0,8,9),true,(61309/500000)⟩,
   ⟨areaIndex (0,7,8),true,(61309/500000)⟩, ⟨areaIndex (0,2,8),true,(157407/1000000)⟩, ⟨areaIndex (0,1,8),true,(157407/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(31023/200000)⟩, ⟨areaIndex (1,7,8),true,(58797/500000)⟩, ⟨areaIndex (1,5,7),true,(81317/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 18,[82, 6, 44],⟨areaIndex (0,4,7),true,(154309/500000)⟩⟩, .regular ⟨.polynomial 19,[83, 6, 43],⟨areaIndex (0,4,9),true,(154309/500000)⟩⟩,
   .regular ⟨.polynomial 20,[71, 12, 17],⟨areaIndex (1,3,8),true,(328519/1000000)⟩⟩, .regular ⟨.polynomial 21,[14, 66, 44],⟨areaIndex (1,5,9),true,(174317/500000)⟩⟩,
   .regular ⟨.polynomial 22,[64, 60, 20],⟨areaIndex (2,3,4),true,(4191/12500)⟩⟩, .regular ⟨.polynomial 23,[65, 17, 20],⟨areaIndex (2,3,8),true,(304863/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[61, 10, 51],⟨areaIndex (2,4,5),true,(74869/250000)⟩⟩, .regular ⟨.polynomial 25,[52, 51, 21],⟨areaIndex (4,5,7),true,(281367/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[78, 90, 57, 10, 5, 92, 33],⟨areaIndex (1,5,8),true,(35081/250000)⟩⟩, .regular ⟨.polynomial 27,[70, 91, 58, 9, 3, 93, 34],⟨areaIndex (2,5,8),true,(137273/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 79, 66, 13, 9, 86, 33],⟨areaIndex (0,2,7),true,(2096/15625)⟩⟩, .regular ⟨.polynomial 29,[99, 66, 60, 11, 90, 6, 32],⟨areaIndex (0,3,8),true,(99537/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(99537/1000000)⟩, ⟨areaIndex (0,2,7),true,(2096/15625)⟩, ⟨areaIndex (2,5,8),true,(137273/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(35081/250000)⟩, ⟨areaIndex (4,5,7),true,(281367/1000000)⟩, ⟨areaIndex (2,4,5),true,(74869/250000)⟩,
   ⟨areaIndex (2,3,8),true,(304863/1000000)⟩, ⟨areaIndex (2,3,4),true,(4191/12500)⟩, ⟨areaIndex (1,5,9),true,(174317/500000)⟩,
   ⟨areaIndex (1,3,8),true,(328519/1000000)⟩, ⟨areaIndex (0,4,9),true,(154309/500000)⟩, ⟨areaIndex (0,4,7),true,(154309/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[60, 12, 89, 7, 97, 68, 34],⟨areaIndex (0,3,7),true,(102037/1000000)⟩⟩, .regular ⟨.polynomial 31,[89, 5, 83, 69, 88, 29, 33],⟨areaIndex (1,4,7),true,(54601/500000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 55, 66, 27, 7, 62, 34],⟨areaIndex (4,7,9),true,(64309/500000)⟩⟩, .regular ⟨.polynomial 33,[24, 2, 84],⟨areaIndex (0,1,3),true,(43769/125000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 3, 76],⟨areaIndex (0,2,3),true,(329181/1000000)⟩⟩, .regular ⟨.polynomial 35,[6, 94, 30],⟨areaIndex (0,2,9),true,(173969/500000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 100, 69],⟨areaIndex (0,3,4),true,(285537/1000000)⟩⟩, .regular ⟨.polynomial 37,[88, 5, 35],⟨areaIndex (1,3,4),true,(175741/500000)⟩⟩,
   .regular ⟨.polynomial 7,[85, 11, 65],⟨areaIndex (1,4,5),true,(81581/250000)⟩⟩, .regular ⟨.polynomial 8,[76, 11, 66],⟨areaIndex (2,4,5),true,(323273/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[78, 35, 7],⟨areaIndex (2,4,9),true,(85603/250000)⟩⟩, .regular ⟨.polynomial 9,[4],⟨areaIndex (0,1,3),false,(714463/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(714463/1000000)⟩, ⟨areaIndex (2,4,9),true,(85603/250000)⟩, ⟨areaIndex (2,4,5),true,(323273/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(81581/250000)⟩, ⟨areaIndex (1,3,4),true,(175741/500000)⟩, ⟨areaIndex (0,3,4),true,(285537/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(173969/500000)⟩, ⟨areaIndex (0,2,3),true,(329181/1000000)⟩, ⟨areaIndex (0,1,3),true,(43769/125000)⟩,
   ⟨areaIndex (4,7,9),true,(64309/500000)⟩, ⟨areaIndex (1,4,7),true,(54601/500000)⟩, ⟨areaIndex (0,3,7),true,(102037/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 9,[8],⟨areaIndex (0,3,4),false,(81231/125000)⟩⟩, .regular ⟨.polynomial 10,[5],⟨areaIndex (0,1,4),false,(324259/500000)⟩⟩,
   .regular ⟨.polynomial 10,[28],⟨areaIndex (1,3,4),false,(656593/1000000)⟩⟩, .regular ⟨.polynomial 11,[5],⟨areaIndex (2,4,9),false,(676727/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[5],⟨areaIndex (2,4,5),false,(164397/250000)⟩⟩, .support 39 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [28, 3] ⟨areaIndex (1,4,7),true,(112973/1000000)⟩,
   .support 40 ⟨areaIndex (0,4,7), areaIndex (0,3,4), areaIndex (0,3,7), (1023/1000)⟩ [29, 5] ⟨areaIndex (0,3,7),true,(28143/250000)⟩, .regular ⟨.polynomial 13,[9],⟨areaIndex (2,3,4),false,(676727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[8, 101, 1, 41, 14, 104, 90],⟨areaIndex (2,7,9),true,(15773/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[7, 98, 115, 41, 7],⟨areaIndex (0,1,8),false,(231259/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[8, 99, 116, 42, 126, 109, 5],⟨areaIndex (2,5,8),false,(221157/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[9, 100, 117, 43, 24, 109, 91],⟨areaIndex (2,7,8),true,(989/10000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(989/10000)⟩, ⟨areaIndex (2,5,8),false,(221157/500000)⟩, ⟨areaIndex (0,1,8),false,(231259/500000)⟩,
   ⟨areaIndex (2,7,9),true,(15773/125000)⟩, ⟨areaIndex (2,3,4),false,(676727/1000000)⟩, ⟨areaIndex (0,3,7),true,(28143/250000)⟩,
   ⟨areaIndex (1,4,7),true,(112973/1000000)⟩, ⟨areaIndex (2,4,5),false,(164397/250000)⟩, ⟨areaIndex (2,4,9),false,(676727/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(656593/1000000)⟩, ⟨areaIndex (0,1,4),false,(324259/500000)⟩, ⟨areaIndex (0,3,4),false,(81231/125000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[75, 3, 113, 25, 17, 31, 86],⟨areaIndex (3,4,7),true,(80237/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[76, 4, 114, 26, 25, 31, 84],⟨areaIndex (3,7,8),true,(122579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 1, 8, 107, 110, 96, 15],⟨areaIndex (2,7,9),true,(64163/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[7, 2, 95, 99, 112, 36, 104],⟨areaIndex (1,7,8),true,(62683/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[12, 25, 1, 96, 140, 42, 41],⟨areaIndex (0,1,7),true,(174581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[13, 26, 2, 97, 116, 20, 37],⟨areaIndex (1,5,7),true,(1379/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[78, 87, 91, 93, 26, 44, 139],⟨areaIndex (0,1,8),true,(86911/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[79, 88, 92, 94, 26, 43, 135],⟨areaIndex (0,2,8),true,(85241/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[80, 89, 93, 95, 13, 43, 124],⟨areaIndex (0,7,8),true,(2609/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[81, 90, 94, 96, 130, 43, 123],⟨areaIndex (0,8,9),true,(63667/500000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 15, 115],⟨areaIndex (0,1,3),true,(380153/1000000)⟩⟩, .regular ⟨.polynomial 15,[4, 129, 112],⟨areaIndex (0,1,4),true,(179911/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(179911/500000)⟩, ⟨areaIndex (0,1,3),true,(380153/1000000)⟩, ⟨areaIndex (0,8,9),true,(63667/500000)⟩,
   ⟨areaIndex (0,7,8),true,(2609/20000)⟩, ⟨areaIndex (0,2,8),true,(85241/500000)⟩, ⟨areaIndex (0,1,8),true,(86911/500000)⟩,
   ⟨areaIndex (1,5,7),true,(1379/8000)⟩, ⟨areaIndex (0,1,7),true,(174581/1000000)⟩, ⟨areaIndex (1,7,8),true,(62683/500000)⟩,
   ⟨areaIndex (2,7,9),true,(64163/500000)⟩, ⟨areaIndex (3,7,8),true,(122579/1000000)⟩, ⟨areaIndex (3,4,7),true,(80237/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 16,[7, 125, 111],⟨areaIndex (0,1,9),true,(360581/1000000)⟩⟩, .regular ⟨.polynomial 17,[5, 131, 104],⟨areaIndex (0,2,4),true,(178241/500000)⟩⟩,
   .regular ⟨.polynomial 18,[132, 5, 94],⟨areaIndex (0,4,7),true,(6329/20000)⟩⟩, .regular ⟨.polynomial 19,[133, 5, 93],⟨areaIndex (0,4,9),true,(156667/500000)⟩⟩,
   .regular ⟨.polynomial 41,[121, 22, 15],⟨areaIndex (1,3,4),true,(366447/1000000)⟩⟩, .regular ⟨.polynomial 20,[122, 13, 15],⟨areaIndex (1,3,8),true,(68189/200000)⟩⟩,
   .regular ⟨.polynomial 21,[12, 117, 95],⟨areaIndex (1,5,9),true,(2867/8000)⟩⟩, .regular ⟨.polynomial 22,[115, 111, 18],⟨areaIndex (2,3,4),true,(173237/500000)⟩⟩,
   .regular ⟨.polynomial 23,[116, 20, 18],⟨areaIndex (2,3,8),true,(314479/1000000)⟩⟩, .regular ⟨.polynomial 42,[113, 18, 42],⟨areaIndex (2,4,9),true,(43743/125000)⟩⟩,
   .regular ⟨.polynomial 43,[155, 12, 9, 137, 24],⟨areaIndex (0,5,9),true,(49053/500000)⟩⟩, .regular ⟨.polynomial 44,[159, 1, 9, 131, 98],⟨areaIndex (1,2,4),true,(18933/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(18933/200000)⟩, ⟨areaIndex (0,5,9),true,(49053/500000)⟩, ⟨areaIndex (2,4,9),true,(43743/125000)⟩,
   ⟨areaIndex (2,3,8),true,(314479/1000000)⟩, ⟨areaIndex (2,3,4),true,(173237/500000)⟩, ⟨areaIndex (1,5,9),true,(2867/8000)⟩,
   ⟨areaIndex (1,3,8),true,(68189/200000)⟩, ⟨areaIndex (1,3,4),true,(366447/1000000)⟩, ⟨areaIndex (0,4,9),true,(156667/500000)⟩,
   ⟨areaIndex (0,4,7),true,(6329/20000)⟩, ⟨areaIndex (0,2,4),true,(178241/500000)⟩, ⟨areaIndex (0,1,9),true,(360581/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 45,[13, 110, 41, 127, 33],⟨areaIndex (0,3,9),true,(5893/62500)⟩⟩, .regular ⟨.polynomial 46,[131, 111, 128, 113, 34],⟨areaIndex (3,5,9),true,(19687/200000)⟩⟩,
   .regular ⟨.polynomial 47,[43, 127, 144, 9, 36],⟨areaIndex (3,4,8),true,(93497/1000000)⟩⟩, .regular ⟨.polynomial 48,[155, 112, 142, 124, 28],⟨areaIndex (0,3,5),true,(107013/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[134, 146, 113, 16, 10, 148, 39],⟨areaIndex (1,5,8),true,(31963/200000)⟩⟩, .regular ⟨.polynomial 27,[126, 147, 114, 15, 8, 149, 40],⟨areaIndex (2,5,8),true,(3111/20000)⟩⟩,
   .regular ⟨.polynomial 28,[16, 135, 122, 19, 15, 142, 39],⟨areaIndex (0,2,7),true,(149159/1000000)⟩⟩, .regular ⟨.polynomial 29,[3, 122, 116, 17, 146, 11, 38],⟨areaIndex (0,3,8),true,(2291/20000)⟩⟩,
   .regular ⟨.polynomial 32,[12, 109, 120, 29, 46, 116, 88],⟨areaIndex (4,7,9),true,(68023/500000)⟩⟩, .regular ⟨.polynomial 34,[2, 38, 129],⟨areaIndex (0,2,3),true,(354731/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[3, 147, 31],⟨areaIndex (0,2,9),true,(74097/200000)⟩⟩, .regular ⟨.polynomial 36,[3, 153, 8],⟨areaIndex (0,3,4),true,(301047/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(301047/1000000)⟩, ⟨areaIndex (0,2,9),true,(74097/200000)⟩, ⟨areaIndex (0,2,3),true,(354731/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(68023/500000)⟩, ⟨areaIndex (0,3,8),true,(2291/20000)⟩, ⟨areaIndex (0,2,7),true,(149159/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(3111/20000)⟩, ⟨areaIndex (1,5,8),true,(31963/200000)⟩, ⟨areaIndex (0,3,5),true,(107013/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(93497/1000000)⟩, ⟨areaIndex (3,5,9),true,(19687/200000)⟩, ⟨areaIndex (0,3,9),true,(5893/62500)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 7,[137, 7, 117],⟨areaIndex (1,4,5),true,(69163/200000)⟩⟩, .regular ⟨.polynomial 49,[43, 136, 4],⟨areaIndex (1,4,9),true,(342019/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[129, 8, 119],⟨areaIndex (2,4,5),true,(6831/20000)⟩⟩, .regular ⟨.polynomial 38,[131, 36, 6],⟨areaIndex (2,4,9),true,(89343/250000)⟩⟩,
   .regular ⟨.polynomial 50,[13, 125, 121],⟨areaIndex (3,4,5),true,(279497/1000000)⟩⟩, .regular ⟨.polynomial 9,[5],⟨areaIndex (0,1,3),false,(698953/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[31],⟨areaIndex (0,3,4),false,(619847/1000000)⟩⟩, .regular ⟨.polynomial 10,[26],⟨areaIndex (0,1,4),false,(633553/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[32],⟨areaIndex (1,3,4),false,(320089/500000)⟩⟩, .regular ⟨.polynomial 11,[6],⟨areaIndex (2,4,9),false,(13169/20000)⟩⟩,
   .regular ⟨.polynomial 11,[6],⟨areaIndex (2,4,5),false,(160657/250000)⟩⟩, .support 39 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [32, 3] ⟨areaIndex (1,4,7),true,(120469/1000000)⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(120469/1000000)⟩, ⟨areaIndex (2,4,5),false,(160657/250000)⟩, ⟨areaIndex (2,4,9),false,(13169/20000)⟩,
   ⟨areaIndex (1,3,4),false,(320089/500000)⟩, ⟨areaIndex (0,1,4),false,(633553/1000000)⟩, ⟨areaIndex (0,3,4),false,(619847/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(698953/1000000)⟩, ⟨areaIndex (3,4,5),true,(279497/1000000)⟩, ⟨areaIndex (2,4,9),true,(89343/250000)⟩,
   ⟨areaIndex (2,4,5),true,(6831/20000)⟩, ⟨areaIndex (1,4,9),true,(342019/1000000)⟩, ⟨areaIndex (1,4,5),true,(69163/200000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.support 40 ⟨areaIndex (0,4,7), areaIndex (0,3,4), areaIndex (0,3,7), (1023/1000)⟩ [33, 5] ⟨areaIndex (0,3,7),true,(124709/1000000)⟩, .regular ⟨.polynomial 12,[8],⟨areaIndex (2,3,5),false,(720503/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[11],⟨areaIndex (2,3,4),false,(13169/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[9, 156, 2, 46, 7, 8],⟨areaIndex (0,4,7),false,(68229/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[10, 157, 3, 47, 17, 160, 146],⟨areaIndex (2,7,9),true,(129921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[9, 154, 171, 46, 9],⟨areaIndex (0,1,8),false,(447553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[10, 155, 172, 47, 12, 9],⟨areaIndex (1,3,8),false,(145057/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[11, 156, 173, 48, 183, 166, 8],⟨areaIndex (2,5,8),false,(426661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[12, 157, 174, 49, 25, 166, 148],⟨areaIndex (2,7,8),true,(101243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[13, 158, 175, 50, 21, 40],⟨areaIndex (3,4,8),true,(48991/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[14, 159, 176, 51, 33, 161, 144],⟨areaIndex (3,8,9),true,(93189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[15, 160, 177, 52, 43, 21],⟨areaIndex (4,8,9),true,(481/5000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(481/5000)⟩, ⟨areaIndex (3,8,9),true,(93189/1000000)⟩, ⟨areaIndex (3,4,8),true,(48991/500000)⟩,
   ⟨areaIndex (2,7,8),true,(101243/1000000)⟩, ⟨areaIndex (2,5,8),false,(426661/1000000)⟩, ⟨areaIndex (1,3,8),false,(145057/250000)⟩,
   ⟨areaIndex (0,1,8),false,(447553/1000000)⟩, ⟨areaIndex (2,7,9),true,(129921/1000000)⟩, ⟨areaIndex (0,4,7),false,(68229/125000)⟩,
   ⟨areaIndex (2,3,4),false,(13169/20000)⟩, ⟨areaIndex (2,3,5),false,(720503/1000000)⟩, ⟨areaIndex (0,3,7),true,(124709/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[135, 7, 173, 29, 24, 40, 146],⟨areaIndex (3,4,7),true,(82957/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[136, 8, 174, 30, 33, 158, 35],⟨areaIndex (3,5,7),true,(142591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[137, 9, 175, 31, 30, 41, 3],⟨areaIndex (3,7,8),true,(63421/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[11, 143, 54, 181, 199, 39, 173],⟨areaIndex (1,2,8),true,(93397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[19, 3, 16, 169, 172, 158, 24],⟨areaIndex (2,7,9),true,(26281/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[10, 2, 61, 170, 198, 37, 180],⟨areaIndex (0,5,7),true,(96027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[15, 5, 158, 162, 2, 48, 167],⟨areaIndex (1,7,8),true,(128119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[21, 34, 2, 159, 203, 55, 54],⟨areaIndex (0,1,7),true,(92021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[22, 35, 3, 160, 179, 31, 49],⟨areaIndex (1,5,7),true,(36187/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[141, 150, 154, 11, 58, 57, 202],⟨areaIndex (0,1,8),true,(181213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[142, 151, 155, 12, 36, 56, 198],⟨areaIndex (0,2,8),true,(176633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[143, 152, 156, 13, 22, 56, 5],⟨areaIndex (0,7,8),true,(135693/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(135693/1000000)⟩, ⟨areaIndex (0,2,8),true,(176633/1000000)⟩, ⟨areaIndex (0,1,8),true,(181213/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(36187/200000)⟩, ⟨areaIndex (0,1,7),true,(92021/500000)⟩, ⟨areaIndex (1,7,8),true,(128119/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(96027/1000000)⟩, ⟨areaIndex (2,7,9),true,(26281/200000)⟩, ⟨areaIndex (1,2,8),true,(93397/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(63421/500000)⟩, ⟨areaIndex (3,5,7),true,(142591/1000000)⟩, ⟨areaIndex (3,4,7),true,(82957/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[144, 153, 157, 14, 47, 56, 49],⟨areaIndex (0,8,9),true,(8113/62500)⟩⟩, .regular ⟨.polynomial 14,[5, 24, 178],⟨areaIndex (0,1,3),true,(401751/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 192, 175],⟨areaIndex (0,1,4),true,(367213/1000000)⟩⟩, .regular ⟨.polynomial 16,[7, 188, 174],⟨areaIndex (0,1,9),true,(185021/500000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 194, 167],⟨areaIndex (0,2,4),true,(362633/1000000)⟩⟩, .regular ⟨.polynomial 51,[45, 195, 19],⟨areaIndex (0,3,4),true,(76383/250000)⟩⟩,
   .regular ⟨.polynomial 18,[196, 6, 158],⟨areaIndex (0,4,7),true,(321693/1000000)⟩⟩, .regular ⟨.polynomial 19,[197, 6, 19],⟨areaIndex (0,4,9),true,(9969/31250)⟩⟩,
   .regular ⟨.polynomial 41,[185, 32, 19],⟨areaIndex (1,3,4),true,(379383/1000000)⟩⟩, .regular ⟨.polynomial 52,[186, 12, 19],⟨areaIndex (1,3,5),true,(208263/500000)⟩⟩,
   .regular ⟨.polynomial 20,[187, 15, 19],⟨areaIndex (1,3,8),true,(347961/1000000)⟩⟩, .regular ⟨.polynomial 53,[35, 182, 50],⟨areaIndex (1,4,9),true,(69903/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(69903/200000)⟩, ⟨areaIndex (1,3,8),true,(347961/1000000)⟩, ⟨areaIndex (1,3,5),true,(208263/500000)⟩,
   ⟨areaIndex (1,3,4),true,(379383/1000000)⟩, ⟨areaIndex (0,4,9),true,(9969/31250)⟩, ⟨areaIndex (0,4,7),true,(321693/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(76383/250000)⟩, ⟨areaIndex (0,2,4),true,(362633/1000000)⟩, ⟨areaIndex (0,1,9),true,(185021/500000)⟩,
   ⟨areaIndex (0,1,4),true,(367213/1000000)⟩, ⟨areaIndex (0,1,3),true,(401751/1000000)⟩, ⟨areaIndex (0,8,9),true,(8113/62500)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 21,[15, 183, 161],⟨areaIndex (1,5,9),true,(73387/200000)⟩⟩, .regular ⟨.polynomial 22,[181, 177, 24],⟨areaIndex (2,3,4),true,(175957/500000)⟩⟩,
   .regular ⟨.polynomial 23,[182, 29, 23],⟨areaIndex (2,3,8),true,(64217/200000)⟩⟩, .regular ⟨.polynomial 54,[29, 172, 168],⟨areaIndex (3,4,5),true,(141991/500000)⟩⟩,
   .regular ⟨.polynomial 43,[221, 15, 12, 203, 34],⟨areaIndex (0,5,9),true,(103867/1000000)⟩⟩, .regular ⟨.polynomial 55,[225, 8, 14, 201, 47],⟨areaIndex (1,2,4),true,(99339/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[16, 176, 12, 193, 45],⟨areaIndex (0,3,9),true,(25687/250000)⟩⟩, .regular ⟨.polynomial 46,[9, 177, 194, 3, 46],⟨areaIndex (3,5,9),true,(25441/250000)⟩⟩,
   .regular ⟨.polynomial 47,[14, 193, 210, 11, 48],⟨areaIndex (3,4,8),true,(100539/1000000)⟩⟩, .regular ⟨.polynomial 56,[211, 9, 13, 194, 49],⟨areaIndex (4,8,9),true,(98133/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[222, 179, 209, 191, 38],⟨areaIndex (0,3,5),true,(110939/1000000)⟩⟩, .regular ⟨.polynomial 27,[192, 213, 180, 18, 8, 215, 52],⟨areaIndex (2,5,8),true,(164993/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(164993/1000000)⟩, ⟨areaIndex (0,3,5),true,(110939/1000000)⟩, ⟨areaIndex (4,8,9),true,(98133/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(100539/1000000)⟩, ⟨areaIndex (3,5,9),true,(25441/250000)⟩, ⟨areaIndex (0,3,9),true,(25687/250000)⟩,
   ⟨areaIndex (1,2,4),true,(99339/1000000)⟩, ⟨areaIndex (0,5,9),true,(103867/1000000)⟩, ⟨areaIndex (3,4,5),true,(141991/500000)⟩,
   ⟨areaIndex (2,3,8),true,(64217/200000)⟩, ⟨areaIndex (2,3,4),true,(175957/500000)⟩, ⟨areaIndex (1,5,9),true,(73387/200000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 28,[19, 201, 188, 22, 17, 208, 51],⟨areaIndex (0,2,7),true,(9861/62500)⟩⟩, .regular ⟨.polynomial 29,[2, 188, 182, 20, 212, 11, 50],⟨areaIndex (0,3,8),true,(59731/500000)⟩⟩,
   .regular ⟨.polynomial 57,[24, 179, 17, 213, 23, 183, 55],⟨areaIndex (1,5,8),true,(86147/500000)⟩⟩, .regular ⟨.polynomial 32,[13, 176, 11, 34, 60, 183, 49],⟨areaIndex (4,7,9),true,(70651/500000)⟩⟩,
   .regular ⟨.polynomial 34,[3, 51, 196],⟨areaIndex (0,2,3),true,(75097/200000)⟩⟩, .regular ⟨.polynomial 35,[4, 214, 36],⟨areaIndex (0,2,9),true,(382181/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 220, 9],⟨areaIndex (0,3,4),true,(313001/1000000)⟩⟩, .regular ⟨.polynomial 58,[221, 30, 9],⟨areaIndex (0,4,9),true,(320941/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[205, 5, 185],⟨areaIndex (1,4,5),true,(179147/500000)⟩⟩, .regular ⟨.polynomial 49,[57, 204, 5],⟨areaIndex (1,4,9),true,(354771/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[197, 10, 187],⟨areaIndex (2,4,5),true,(350993/1000000)⟩⟩, .regular ⟨.polynomial 38,[199, 42, 7],⟨areaIndex (2,4,9),true,(365707/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(365707/1000000)⟩, ⟨areaIndex (2,4,5),true,(350993/1000000)⟩, ⟨areaIndex (1,4,9),true,(354771/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(179147/500000)⟩, ⟨areaIndex (0,4,9),true,(320941/1000000)⟩, ⟨areaIndex (0,3,4),true,(313001/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(382181/1000000)⟩, ⟨areaIndex (0,2,3),true,(75097/200000)⟩, ⟨areaIndex (4,7,9),true,(70651/500000)⟩,
   ⟨areaIndex (1,5,8),true,(86147/500000)⟩, ⟨areaIndex (0,3,8),true,(59731/500000)⟩, ⟨areaIndex (0,2,7),true,(9861/62500)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 50,[15, 193, 189],⟨areaIndex (3,4,5),true,(286539/1000000)⟩⟩, .regular ⟨.polynomial 9,[6],⟨areaIndex (0,1,3),false,(686999/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[36],⟨areaIndex (0,3,4),false,(598249/1000000)⟩⟩, .regular ⟨.polynomial 10,[30],⟨areaIndex (0,1,4),false,(620617/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[37],⟨areaIndex (1,3,4),false,(632787/1000000)⟩⟩, .regular ⟨.polynomial 11,[6],⟨areaIndex (2,4,9),false,(649007/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[6],⟨areaIndex (2,4,5),false,(634293/1000000)⟩⟩, .support 39 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [36, 3] ⟨areaIndex (1,4,7),true,(126533/1000000)⟩,
   .support 40 ⟨areaIndex (0,4,7), areaIndex (0,3,4), areaIndex (0,3,7), (1023/1000)⟩ [37, 5] ⟨areaIndex (0,3,7),true,(133567/1000000)⟩, .regular ⟨.polynomial 12,[8],⟨areaIndex (2,3,5),false,(713461/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[11],⟨areaIndex (2,3,4),false,(649007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[9, 224, 2, 51, 7, 8],⟨areaIndex (0,4,7),false,(530611/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(530611/1000000)⟩, ⟨areaIndex (2,3,4),false,(649007/1000000)⟩, ⟨areaIndex (2,3,5),false,(713461/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(133567/1000000)⟩, ⟨areaIndex (1,4,7),true,(126533/1000000)⟩, ⟨areaIndex (2,4,5),false,(634293/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(649007/1000000)⟩, ⟨areaIndex (1,3,4),false,(632787/1000000)⟩, ⟨areaIndex (0,1,4),false,(620617/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(598249/1000000)⟩, ⟨areaIndex (0,1,3),false,(686999/1000000)⟩, ⟨areaIndex (3,4,5),true,(286539/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[10, 225, 3, 52, 18, 228, 214],⟨areaIndex (2,7,9),true,(66073/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[9, 222, 239, 51, 9],⟨areaIndex (0,1,8),false,(434617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[10, 223, 240, 52, 12, 9],⟨areaIndex (1,3,8),false,(568223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[11, 224, 241, 53, 26, 233, 215],⟨areaIndex (2,7,8),true,(51353/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[12, 225, 242, 54, 21, 43],⟨areaIndex (3,4,8),true,(51877/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[13, 226, 243, 55, 34, 228, 211],⟨areaIndex (3,8,9),true,(4723/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[14, 227, 244, 56, 22, 20],⟨areaIndex (4,8,9),true,(12657/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[202, 6, 240, 30, 24, 41, 213],⟨areaIndex (3,4,7),true,(84793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[203, 7, 241, 31, 33, 225, 36],⟨areaIndex (3,5,7),true,(29123/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[204, 8, 242, 32, 31, 42, 3],⟨areaIndex (3,7,8),true,(129589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[10, 210, 58, 248, 266, 40, 240],⟨areaIndex (1,2,8),true,(94621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[18, 3, 15, 236, 239, 225, 23],⟨areaIndex (2,7,9),true,(133079/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(133079/1000000)⟩, ⟨areaIndex (1,2,8),true,(94621/1000000)⟩, ⟨areaIndex (3,7,8),true,(129589/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(29123/200000)⟩, ⟨areaIndex (3,4,7),true,(84793/500000)⟩, ⟨areaIndex (4,8,9),true,(12657/125000)⟩,
   ⟨areaIndex (3,8,9),true,(4723/50000)⟩, ⟨areaIndex (3,4,8),true,(51877/500000)⟩, ⟨areaIndex (2,7,8),true,(51353/500000)⟩,
   ⟨areaIndex (1,3,8),false,(568223/1000000)⟩, ⟨areaIndex (0,1,8),false,(434617/1000000)⟩, ⟨areaIndex (2,7,9),true,(66073/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[9, 2, 65, 237, 265, 37, 247],⟨areaIndex (0,5,7),true,(24261/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[14, 5, 225, 229, 2, 50, 234],⟨areaIndex (1,7,8),true,(64979/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[20, 34, 2, 226, 270, 59, 58],⟨areaIndex (0,1,7),true,(94463/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[21, 35, 3, 227, 246, 30, 50],⟨areaIndex (1,5,7),true,(46663/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[208, 217, 221, 11, 62, 61, 269],⟨areaIndex (0,1,8),true,(185829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[209, 218, 222, 12, 36, 60, 265],⟨areaIndex (0,2,8),true,(180917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[210, 219, 223, 13, 21, 59, 5],⟨areaIndex (0,7,8),true,(17329/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[211, 220, 224, 14, 48, 35, 50],⟨areaIndex (0,8,9),true,(137691/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 23, 245],⟨areaIndex (0,1,3),true,(415493/1000000)⟩⟩, .regular ⟨.polynomial 15,[4, 259, 242],⟨areaIndex (0,1,4),true,(371829/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 255, 241],⟨areaIndex (0,1,9),true,(187463/500000)⟩⟩, .regular ⟨.polynomial 17,[5, 261, 234],⟨areaIndex (0,2,4),true,(366917/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(366917/1000000)⟩, ⟨areaIndex (0,1,9),true,(187463/500000)⟩, ⟨areaIndex (0,1,4),true,(371829/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(415493/1000000)⟩, ⟨areaIndex (0,8,9),true,(137691/1000000)⟩, ⟨areaIndex (0,7,8),true,(17329/125000)⟩,
   ⟨areaIndex (0,2,8),true,(180917/1000000)⟩, ⟨areaIndex (0,1,8),true,(185829/1000000)⟩, ⟨areaIndex (1,5,7),true,(46663/250000)⟩,
   ⟨areaIndex (0,1,7),true,(94463/500000)⟩, ⟨areaIndex (1,7,8),true,(64979/500000)⟩, ⟨areaIndex (0,5,7),true,(24261/250000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 51,[46, 262, 19],⟨areaIndex (0,3,4),true,(39527/125000)⟩⟩, .regular ⟨.polynomial 18,[263, 6, 225],⟨areaIndex (0,4,7),true,(40579/125000)⟩⟩,
   .regular ⟨.polynomial 19,[264, 6, 19],⟨areaIndex (0,4,9),true,(331947/1000000)⟩⟩, .regular ⟨.polynomial 41,[252, 31, 19],⟨areaIndex (1,3,4),true,(389119/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[253, 12, 19],⟨areaIndex (1,3,5),true,(425267/1000000)⟩⟩, .regular ⟨.polynomial 20,[254, 15, 19],⟨areaIndex (1,3,8),true,(352547/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[34, 249, 50],⟨areaIndex (1,4,9),true,(72167/200000)⟩⟩, .regular ⟨.polynomial 21,[15, 250, 228],⟨areaIndex (1,5,9),true,(93163/250000)⟩⟩,
   .regular ⟨.polynomial 22,[248, 244, 24],⟨areaIndex (2,3,4),true,(177793/500000)⟩⟩, .regular ⟨.polynomial 23,[249, 29, 23],⟨areaIndex (2,3,8),true,(65059/200000)⟩⟩,
   .regular ⟨.polynomial 54,[29, 239, 235],⟨areaIndex (3,4,5),true,(144877/500000)⟩⟩, .regular ⟨.polynomial 59,[14, 270, 288, 57, 33],⟨areaIndex (0,3,5),true,(11447/100000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(11447/100000)⟩, ⟨areaIndex (3,4,5),true,(144877/500000)⟩, ⟨areaIndex (2,3,8),true,(65059/200000)⟩,
   ⟨areaIndex (2,3,4),true,(177793/500000)⟩, ⟨areaIndex (1,5,9),true,(93163/250000)⟩, ⟨areaIndex (1,4,9),true,(72167/200000)⟩,
   ⟨areaIndex (1,3,8),true,(352547/1000000)⟩, ⟨areaIndex (1,3,5),true,(425267/1000000)⟩, ⟨areaIndex (1,3,4),true,(389119/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(331947/1000000)⟩, ⟨areaIndex (0,4,7),true,(40579/125000)⟩, ⟨areaIndex (0,3,4),true,(39527/125000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 43,[289, 16, 13, 271, 34],⟨areaIndex (0,5,9),true,(10969/100000)⟩⟩, .regular ⟨.polynomial 55,[293, 9, 15, 269, 47],⟨areaIndex (1,2,4),true,(10301/100000)⟩⟩,
   .regular ⟨.polynomial 45,[17, 244, 13, 261, 45],⟨areaIndex (0,3,9),true,(53769/500000)⟩⟩, .regular ⟨.polynomial 46,[10, 245, 262, 4, 46],⟨areaIndex (3,5,9),true,(21017/200000)⟩⟩,
   .regular ⟨.polynomial 47,[15, 261, 278, 12, 48],⟨areaIndex (3,4,8),true,(21139/200000)⟩⟩, .regular ⟨.polynomial 56,[279, 10, 14, 262, 49],⟨areaIndex (4,8,9),true,(103813/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[259, 280, 247, 18, 8, 282, 51],⟨areaIndex (2,5,8),true,(17227/100000)⟩⟩, .regular ⟨.polynomial 28,[19, 268, 255, 22, 17, 275, 50],⟨areaIndex (0,2,7),true,(1627/10000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 255, 249, 20, 279, 11, 49],⟨areaIndex (0,3,8),true,(30679/250000)⟩⟩, .regular ⟨.polynomial 57,[24, 246, 17, 280, 23, 250, 54],⟨areaIndex (1,5,8),true,(91441/500000)⟩⟩,
   .regular ⟨.polynomial 32,[13, 243, 11, 34, 59, 250, 48],⟨areaIndex (4,7,9),true,(146149/1000000)⟩⟩, .regular ⟨.polynomial 34,[3, 50, 263],⟨areaIndex (0,2,3),true,(389267/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(389267/1000000)⟩, ⟨areaIndex (4,7,9),true,(146149/1000000)⟩, ⟨areaIndex (1,5,8),true,(91441/500000)⟩,
   ⟨areaIndex (0,3,8),true,(30679/250000)⟩, ⟨areaIndex (0,2,7),true,(1627/10000)⟩, ⟨areaIndex (2,5,8),true,(17227/100000)⟩,
   ⟨areaIndex (4,8,9),true,(103813/1000000)⟩, ⟨areaIndex (3,4,8),true,(21139/200000)⟩, ⟨areaIndex (3,5,9),true,(21017/200000)⟩,
   ⟨areaIndex (0,3,9),true,(53769/500000)⟩, ⟨areaIndex (1,2,4),true,(10301/100000)⟩, ⟨areaIndex (0,5,9),true,(10969/100000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 35,[4, 281, 36],⟨areaIndex (0,2,9),true,(388779/1000000)⟩⟩, .regular ⟨.polynomial 36,[4, 287, 8],⟨areaIndex (0,3,4),true,(321411/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[288, 30, 8],⟨areaIndex (0,4,9),true,(41813/125000)⟩⟩, .regular ⟨.polynomial 7,[272, 5, 252],⟨areaIndex (1,4,5),true,(184441/500000)⟩⟩,
   .regular ⟨.polynomial 49,[56, 271, 5],⟨areaIndex (1,4,9),true,(182841/500000)⟩⟩, .regular ⟨.polynomial 8,[264, 10, 254],⟨areaIndex (2,4,5),true,(35827/100000)⟩⟩,
   .regular ⟨.polynomial 38,[266, 42, 7],⟨areaIndex (2,4,9),true,(93057/250000)⟩⟩, .regular ⟨.polynomial 9,[5],⟨areaIndex (0,1,3),false,(678589/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[35],⟨areaIndex (0,3,4),false,(584507/1000000)⟩⟩, .regular ⟨.polynomial 10,[29],⟨areaIndex (0,1,4),false,(610881/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[36],⟨areaIndex (1,3,4),false,(628171/1000000)⟩⟩, .regular ⟨.polynomial 11,[5],⟨areaIndex (2,4,9),false,(64173/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(64173/100000)⟩, ⟨areaIndex (1,3,4),false,(628171/1000000)⟩, ⟨areaIndex (0,1,4),false,(610881/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(584507/1000000)⟩, ⟨areaIndex (0,1,3),false,(678589/1000000)⟩, ⟨areaIndex (2,4,9),true,(93057/250000)⟩,
   ⟨areaIndex (2,4,5),true,(35827/100000)⟩, ⟨areaIndex (1,4,9),true,(182841/500000)⟩, ⟨areaIndex (1,4,5),true,(184441/500000)⟩,
   ⟨areaIndex (0,4,9),true,(41813/125000)⟩, ⟨areaIndex (0,3,4),true,(321411/1000000)⟩, ⟨areaIndex (0,2,9),true,(388779/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 11,[5],⟨areaIndex (2,4,5),false,(156943/250000)⟩⟩, .support 39 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [35, 3] ⟨areaIndex (1,4,7),true,(130779/1000000)⟩,
   .support 40 ⟨areaIndex (0,4,7), areaIndex (0,3,4), areaIndex (0,3,7), (1023/1000)⟩ [36, 5] ⟨areaIndex (0,3,7),true,(34787/250000)⟩, .regular ⟨.polynomial 13,[9],⟨areaIndex (2,3,4),false,(64173/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[8, 289, 1, 49, 6, 7],⟨areaIndex (0,4,7),false,(259909/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[9, 290, 2, 50, 16, 293, 279],⟨areaIndex (2,7,9),true,(4173/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[8, 287, 304, 49, 8],⟨areaIndex (0,1,8),false,(424881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[9, 288, 305, 50, 11, 8],⟨areaIndex (1,3,8),false,(111989/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[10, 289, 306, 51, 24, 298, 280],⟨areaIndex (2,7,8),true,(103611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[11, 290, 307, 52, 19, 41],⟨areaIndex (3,4,8),true,(10817/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[12, 291, 308, 53, 31, 293, 276],⟨areaIndex (3,8,9),true,(95213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[13, 292, 309, 54, 20, 18],⟨areaIndex (4,8,9),true,(21319/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(21319/200000)⟩, ⟨areaIndex (3,8,9),true,(95213/1000000)⟩, ⟨areaIndex (3,4,8),true,(10817/100000)⟩,
   ⟨areaIndex (2,7,8),true,(103611/1000000)⟩, ⟨areaIndex (1,3,8),false,(111989/200000)⟩, ⟨areaIndex (0,1,8),false,(424881/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(4173/31250)⟩, ⟨areaIndex (0,4,7),false,(259909/500000)⟩, ⟨areaIndex (2,3,4),false,(64173/100000)⟩,
   ⟨areaIndex (0,3,7),true,(34787/250000)⟩, ⟨areaIndex (1,4,7),true,(130779/1000000)⟩, ⟨areaIndex (2,4,5),false,(156943/250000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[267, 6, 305, 28, 22, 39, 278],⟨areaIndex (3,4,7),true,(172137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[268, 7, 306, 29, 37, 290, 33],⟨areaIndex (3,5,7),true,(2971/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[269, 8, 307, 30, 29, 40, 3],⟨areaIndex (3,7,8),true,(131337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[10, 275, 56, 313, 331, 37, 305],⟨areaIndex (1,2,8),true,(95669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[17, 3, 14, 301, 304, 290, 21],⟨areaIndex (2,7,9),true,(134339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[9, 2, 63, 302, 330, 41, 312],⟨areaIndex (0,5,7),true,(48991/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[14, 5, 290, 294, 2, 48, 299],⟨areaIndex (1,7,8),true,(131329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[19, 32, 2, 291, 335, 57, 56],⟨areaIndex (0,1,7),true,(96113/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[20, 33, 3, 292, 311, 28, 48],⟨areaIndex (1,5,7),true,(2391/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[273, 282, 286, 11, 60, 59, 334],⟨areaIndex (0,1,8),true,(11797/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[274, 283, 287, 12, 34, 58, 330],⟨areaIndex (0,2,8),true,(91897/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[275, 284, 288, 13, 20, 57, 5],⟨areaIndex (0,7,8),true,(35157/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(35157/250000)⟩, ⟨areaIndex (0,2,8),true,(91897/500000)⟩, ⟨areaIndex (0,1,8),true,(11797/62500)⟩,
   ⟨areaIndex (1,5,7),true,(2391/12500)⟩, ⟨areaIndex (0,1,7),true,(96113/500000)⟩, ⟨areaIndex (1,7,8),true,(131329/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(48991/500000)⟩, ⟨areaIndex (2,7,9),true,(134339/1000000)⟩, ⟨areaIndex (1,2,8),true,(95669/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(131337/1000000)⟩, ⟨areaIndex (3,5,7),true,(2971/20000)⟩, ⟨areaIndex (3,4,7),true,(172137/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[276, 285, 289, 14, 45, 33, 47],⟨areaIndex (0,8,9),true,(144077/1000000)⟩⟩, .regular ⟨.polynomial 14,[5, 22, 310],⟨areaIndex (0,1,3),true,(212187/500000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 324, 307],⟨areaIndex (0,1,4),true,(11711/31250)⟩⟩, .regular ⟨.polynomial 16,[7, 320, 306],⟨areaIndex (0,1,9),true,(189113/500000)⟩⟩,
   .regular ⟨.polynomial 60,[44, 25, 304],⟨areaIndex (0,2,3),true,(12339/31250)⟩⟩, .regular ⟨.polynomial 17,[6, 327, 300],⟨areaIndex (0,2,4),true,(184897/500000)⟩⟩,
   .regular ⟨.polynomial 51,[45, 328, 20],⟨areaIndex (0,3,4),true,(161943/500000)⟩⟩, .regular ⟨.polynomial 18,[329, 7, 291],⟨areaIndex (0,4,7),true,(81657/250000)⟩⟩,
   .regular ⟨.polynomial 19,[330, 7, 20],⟨areaIndex (0,4,9),true,(42959/125000)⟩⟩, .regular ⟨.polynomial 41,[318, 31, 20],⟨areaIndex (1,3,4),true,(98979/250000)⟩⟩,
   .regular ⟨.polynomial 52,[319, 13, 20],⟨areaIndex (1,3,5),true,(43283/100000)⟩⟩, .regular ⟨.polynomial 20,[320, 16, 20],⟨areaIndex (1,3,8),true,(177833/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(177833/500000)⟩, ⟨areaIndex (1,3,5),true,(43283/100000)⟩, ⟨areaIndex (1,3,4),true,(98979/250000)⟩,
   ⟨areaIndex (0,4,9),true,(42959/125000)⟩, ⟨areaIndex (0,4,7),true,(81657/250000)⟩, ⟨areaIndex (0,3,4),true,(161943/500000)⟩,
   ⟨areaIndex (0,2,4),true,(184897/500000)⟩, ⟨areaIndex (0,2,3),true,(12339/31250)⟩, ⟨areaIndex (0,1,9),true,(189113/500000)⟩,
   ⟨areaIndex (0,1,4),true,(11711/31250)⟩, ⟨areaIndex (0,1,3),true,(212187/500000)⟩, ⟨areaIndex (0,8,9),true,(144077/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 53,[34, 315, 49],⟨areaIndex (1,4,9),true,(46241/125000)⟩⟩, .regular ⟨.polynomial 22,[313, 309, 24],⟨areaIndex (2,3,4),true,(358137/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[314, 29, 23],⟨areaIndex (2,3,8),true,(81987/250000)⟩⟩, .regular ⟨.polynomial 54,[29, 304, 300],⟨areaIndex (3,4,5),true,(29417/100000)⟩⟩,
   .regular ⟨.polynomial 59,[14, 335, 353, 55, 33],⟨areaIndex (0,3,5),true,(119749/1000000)⟩⟩, .regular ⟨.polynomial 43,[354, 16, 13, 336, 34],⟨areaIndex (0,5,9),true,(28581/250000)⟩⟩,
   .regular ⟨.polynomial 55,[358, 8, 15, 334, 46],⟨areaIndex (1,2,4),true,(105619/1000000)⟩⟩, .regular ⟨.polynomial 45,[17, 309, 12, 326, 44],⟨areaIndex (0,3,9),true,(110779/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[9, 310, 327, 4, 45],⟨areaIndex (3,5,9),true,(107631/1000000)⟩⟩, .regular ⟨.polynomial 47,[14, 326, 343, 11, 47],⟨areaIndex (3,4,8),true,(54791/500000)⟩⟩,
   .regular ⟨.polynomial 56,[344, 9, 13, 327, 48],⟨areaIndex (4,8,9),true,(108637/1000000)⟩⟩, .regular ⟨.polynomial 29,[6, 318, 312, 17, 342, 9, 46],⟨areaIndex (0,3,8),true,(125577/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(125577/1000000)⟩, ⟨areaIndex (4,8,9),true,(108637/1000000)⟩, ⟨areaIndex (3,4,8),true,(54791/500000)⟩,
   ⟨areaIndex (3,5,9),true,(107631/1000000)⟩, ⟨areaIndex (0,3,9),true,(110779/1000000)⟩, ⟨areaIndex (1,2,4),true,(105619/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(28581/250000)⟩, ⟨areaIndex (0,3,5),true,(119749/1000000)⟩, ⟨areaIndex (3,4,5),true,(29417/100000)⟩,
   ⟨areaIndex (2,3,8),true,(81987/250000)⟩, ⟨areaIndex (2,3,4),true,(358137/1000000)⟩, ⟨areaIndex (1,4,9),true,(46241/125000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 61,[22, 320, 17, 338, 21, 324, 49],⟨areaIndex (0,2,7),true,(8313/50000)⟩⟩, .regular ⟨.polynomial 62,[9, 339, 57, 325, 14, 321, 50],⟨areaIndex (2,5,7),true,(40561/250000)⟩⟩,
   .regular ⟨.polynomial 57,[24, 311, 16, 345, 23, 315, 53],⟨areaIndex (1,5,8),true,(190141/1000000)⟩⟩, .regular ⟨.polynomial 63,[22, 312, 13, 346, 21, 316, 54],⟨areaIndex (2,5,8),true,(178643/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[318, 1, 15, 317, 335, 313, 53],⟨areaIndex (5,8,9),true,(48343/500000)⟩⟩, .regular ⟨.polynomial 65,[19, 346, 22, 332, 26, 317, 57],⟨areaIndex (4,7,9),true,(150007/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[62, 347, 354, 333, 367, 0, 56],⟨areaIndex (5,7,9),true,(93153/1000000)⟩⟩, .regular ⟨.polynomial 34,[6, 52, 331],⟨areaIndex (0,2,3),true,(49801/125000)⟩⟩,
   .regular ⟨.polynomial 35,[7, 349, 39],⟨areaIndex (0,2,9),true,(393599/1000000)⟩⟩, .regular ⟨.polynomial 36,[9, 355, 11],⟨areaIndex (0,3,4),true,(328159/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[356, 33, 11],⟨areaIndex (0,4,9),true,(172857/500000)⟩⟩, .regular ⟨.polynomial 7,[340, 8, 320],⟨areaIndex (1,4,5),true,(376141/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(376141/1000000)⟩, ⟨areaIndex (0,4,9),true,(172857/500000)⟩, ⟨areaIndex (0,3,4),true,(328159/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(393599/1000000)⟩, ⟨areaIndex (0,2,3),true,(49801/125000)⟩, ⟨areaIndex (5,7,9),true,(93153/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(150007/1000000)⟩, ⟨areaIndex (5,8,9),true,(48343/500000)⟩, ⟨areaIndex (2,5,8),true,(178643/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(190141/1000000)⟩, ⟨areaIndex (2,5,7),true,(40561/250000)⟩, ⟨areaIndex (0,2,7),true,(8313/50000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 49,[58, 339, 6],⟨areaIndex (1,4,9),true,(186893/500000)⟩⟩, .regular ⟨.polynomial 67,[40, 340, 6],⟨areaIndex (1,5,9),true,(377433/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[333, 10, 323],⟨areaIndex (2,4,5),true,(364643/1000000)⟩⟩, .regular ⟨.polynomial 38,[335, 46, 9],⟨areaIndex (2,4,9),true,(188673/500000)⟩⟩,
   .regular ⟨.polynomial 68,[14, 47, 9],⟨areaIndex (2,5,9),true,(48717/125000)⟩⟩, .regular ⟨.polynomial 50,[19, 330, 326],⟨areaIndex (3,4,5),true,(147791/500000)⟩⟩,
   .regular ⟨.polynomial 9,[8],⟨areaIndex (0,1,3),false,(671841/1000000)⟩⟩, .regular ⟨.polynomial 9,[41],⟨areaIndex (0,3,4),false,(287813/500000)⟩⟩,
   .regular ⟨.polynomial 10,[34],⟨areaIndex (0,1,4),false,(151021/250000)⟩⟩, .regular ⟨.polynomial 10,[42],⟨areaIndex (1,3,4),false,(19539/31250)⟩⟩,
   .regular ⟨.polynomial 11,[7],⟨areaIndex (2,4,9),false,(635357/1000000)⟩⟩, .regular ⟨.polynomial 11,[7],⟨areaIndex (2,4,5),false,(311327/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(311327/500000)⟩, ⟨areaIndex (2,4,9),false,(635357/1000000)⟩, ⟨areaIndex (1,3,4),false,(19539/31250)⟩,
   ⟨areaIndex (0,1,4),false,(151021/250000)⟩, ⟨areaIndex (0,3,4),false,(287813/500000)⟩, ⟨areaIndex (0,1,3),false,(671841/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(147791/500000)⟩, ⟨areaIndex (2,5,9),true,(48717/125000)⟩, ⟨areaIndex (2,4,9),true,(188673/500000)⟩,
   ⟨areaIndex (2,4,5),true,(364643/1000000)⟩, ⟨areaIndex (1,5,9),true,(377433/1000000)⟩, ⟨areaIndex (1,4,9),true,(186893/500000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 69,[7],⟨areaIndex (4,5,9),false,(76283/125000)⟩⟩, .support 39 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [41, 4] ⟨areaIndex (1,4,7),true,(133753/1000000)⟩,
   .support 70 ⟨areaIndex (0,1,3), areaIndex (1,3,8), areaIndex (0,1,8), (1023/1000)⟩ [48, 66] ⟨areaIndex (0,1,8),true,(19209/100000)⟩, .support 40 ⟨areaIndex (0,4,7), areaIndex (0,3,4), areaIndex (0,3,7), (1023/1000)⟩ [43, 7] ⟨areaIndex (0,3,7),true,(142839/1000000)⟩,
   .regular ⟨.polynomial 12,[10],⟨areaIndex (2,3,5),false,(352209/500000)⟩⟩, .regular ⟨.polynomial 13,[14],⟨areaIndex (2,3,4),false,(635357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[11, 363, 2, 58, 11],⟨areaIndex (0,1,7),false,(218001/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[12, 364, 3, 59, 10, 11],⟨areaIndex (0,4,7),false,(512321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[13, 365, 4, 60, 23, 368, 354],⟨areaIndex (2,7,9),true,(13461/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[12, 362, 379, 6, 12],⟨areaIndex (0,1,8),false,(104521/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[13, 363, 380, 7, 33, 372, 354],⟨areaIndex (2,7,8),true,(52139/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[14, 364, 381, 8, 25, 49],⟨areaIndex (3,4,8),true,(6967/62500)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(6967/62500)⟩, ⟨areaIndex (2,7,8),true,(52139/500000)⟩, ⟨areaIndex (0,1,8),false,(104521/250000)⟩,
   ⟨areaIndex (2,7,9),true,(13461/100000)⟩, ⟨areaIndex (0,4,7),false,(512321/1000000)⟩, ⟨areaIndex (0,1,7),false,(218001/500000)⟩,
   ⟨areaIndex (2,3,4),false,(635357/1000000)⟩, ⟨areaIndex (2,3,5),false,(352209/500000)⟩, ⟨areaIndex (0,3,7),true,(142839/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(19209/100000)⟩, ⟨areaIndex (1,4,7),true,(133753/1000000)⟩, ⟨areaIndex (4,5,9),false,(76283/125000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[15, 365, 382, 9, 40, 367, 350],⟨areaIndex (3,8,9),true,(95737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[16, 366, 383, 10, 26, 24],⟨areaIndex (4,8,9),true,(6923/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[341, 5, 379, 37, 28, 48, 352],⟨areaIndex (3,4,7),true,(174141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[342, 6, 380, 38, 46, 364, 42],⟨areaIndex (3,5,7),true,(151299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[343, 7, 381, 39, 40, 49, 3],⟨areaIndex (3,7,8),true,(66321/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[21, 5, 387, 41, 22, 19],⟨areaIndex (1,3,8),false,(138283/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[22, 6, 388, 42, 383, 354, 36],⟨areaIndex (7,8,9),true,(26359/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[11, 351, 67, 389, 407, 48, 381],⟨areaIndex (1,2,8),true,(96463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[12, 352, 68, 390, 48, 358, 356],⟨areaIndex (3,8,9),true,(96227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[23, 6, 19, 378, 381, 367, 29],⟨areaIndex (2,7,9),true,(135293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[4, 5, 75, 379, 407, 53, 389],⟨areaIndex (0,5,7),true,(1987/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[17, 8, 367, 371, 3, 59, 376],⟨areaIndex (1,7,8),true,(33099/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(33099/250000)⟩, ⟨areaIndex (0,5,7),true,(1987/20000)⟩, ⟨areaIndex (2,7,9),true,(135293/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(96227/1000000)⟩, ⟨areaIndex (1,2,8),true,(96463/1000000)⟩, ⟨areaIndex (7,8,9),true,(26359/250000)⟩,
   ⟨areaIndex (1,3,8),false,(138283/250000)⟩, ⟨areaIndex (3,7,8),true,(66321/500000)⟩, ⟨areaIndex (3,5,7),true,(151299/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(174141/1000000)⟩, ⟨areaIndex (4,8,9),true,(6923/62500)⟩, ⟨areaIndex (3,8,9),true,(95737/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[25, 42, 2, 368, 412, 69, 68],⟨areaIndex (0,1,7),true,(97373/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[26, 43, 3, 369, 388, 37, 35],⟨areaIndex (1,5,7),true,(7797/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[27, 44, 4, 370, 26, 25],⟨areaIndex (4,5,7),false,(488253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[351, 360, 364, 15, 43, 69, 407],⟨areaIndex (0,2,8),true,(46427/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[352, 361, 365, 16, 24, 68, 5],⟨areaIndex (0,7,8),true,(71233/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[353, 362, 366, 17, 57, 42, 59],⟨areaIndex (0,8,9),true,(29773/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,3, true⟩,[29, 49, 16, 363, 24, 25, 376],⟨areaIndex (2,3,8),false,(142989/250000)⟩⟩, .regular ⟨.polynomial 14,[6, 27, 388],⟨areaIndex (0,1,3),true,(86117/200000)⟩⟩,
   .regular ⟨.polynomial 15,[29, 402, 385],⟨areaIndex (0,1,4),true,(37809/100000)⟩⟩, .regular ⟨.polynomial 16,[8, 398, 384],⟨areaIndex (0,1,9),true,(190373/500000)⟩⟩,
   .regular ⟨.polynomial 60,[57, 30, 382],⟨areaIndex (0,2,3),true,(402099/1000000)⟩⟩, .regular ⟨.polynomial 17,[7, 405, 378],⟨areaIndex (0,2,4),true,(92927/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(92927/250000)⟩, ⟨areaIndex (0,2,3),true,(402099/1000000)⟩, ⟨areaIndex (0,1,9),true,(190373/500000)⟩,
   ⟨areaIndex (0,1,4),true,(37809/100000)⟩, ⟨areaIndex (0,1,3),true,(86117/200000)⟩, ⟨areaIndex (2,3,8),false,(142989/250000)⟩,
   ⟨areaIndex (0,8,9),true,(29773/200000)⟩, ⟨areaIndex (0,7,8),true,(71233/500000)⟩, ⟨areaIndex (0,2,8),true,(46427/250000)⟩,
   ⟨areaIndex (4,5,7),false,(488253/1000000)⟩, ⟨areaIndex (1,5,7),true,(7797/40000)⟩, ⟨areaIndex (0,1,7),true,(97373/500000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 51,[60, 406, 24],⟨areaIndex (0,3,4),true,(330049/1000000)⟩⟩, .regular ⟨.polynomial 18,[407, 8, 369],⟨areaIndex (0,4,7),true,(164233/500000)⟩⟩,
   .regular ⟨.polynomial 19,[408, 8, 24],⟨areaIndex (0,4,9),true,(352633/1000000)⟩⟩, .regular ⟨.polynomial 41,[396, 37, 24],⟨areaIndex (1,3,4),true,(200447/500000)⟩⟩,
   .regular ⟨.polynomial 52,[397, 14, 24],⟨areaIndex (1,3,5),true,(54903/125000)⟩⟩, .regular ⟨.polynomial 20,[398, 17, 24],⟨areaIndex (1,3,8),true,(179019/500000)⟩⟩,
   .regular ⟨.polynomial 53,[40, 393, 60],⟨areaIndex (1,4,9),true,(9419/25000)⟩⟩, .regular ⟨.polynomial 22,[391, 387, 28],⟨areaIndex (2,3,4),true,(360141/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[392, 33, 27],⟨areaIndex (2,3,8),true,(1031/3125)⟩⟩, .regular ⟨.polynomial 71,[34, 23, 26],⟨areaIndex (2,8,9),true,(345007/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[34, 383, 379],⟨areaIndex (3,4,5),true,(4648/15625)⟩⟩, .regular ⟨.polynomial 59,[15, 414, 432, 71, 37],⟨areaIndex (0,3,5),true,(61857/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(61857/500000)⟩, ⟨areaIndex (3,4,5),true,(4648/15625)⟩, ⟨areaIndex (2,8,9),true,(345007/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(1031/3125)⟩, ⟨areaIndex (2,3,4),true,(360141/1000000)⟩, ⟨areaIndex (1,4,9),true,(9419/25000)⟩,
   ⟨areaIndex (1,3,8),true,(179019/500000)⟩, ⟨areaIndex (1,3,5),true,(54903/125000)⟩, ⟨areaIndex (1,3,4),true,(200447/500000)⟩,
   ⟨areaIndex (0,4,9),true,(352633/1000000)⟩, ⟨areaIndex (0,4,7),true,(164233/500000)⟩, ⟨areaIndex (0,3,4),true,(330049/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 43,[433, 18, 14, 415, 38],⟨areaIndex (0,5,9),true,(7363/62500)⟩⟩, .regular ⟨.polynomial 72,[437, 47, 16, 411, 42],⟨areaIndex (1,2,4),true,(109177/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[18, 388, 13, 405, 52],⟨areaIndex (0,3,9),true,(113137/1000000)⟩⟩, .regular ⟨.polynomial 46,[10, 389, 406, 4, 53],⟨areaIndex (3,5,9),true,(13697/125000)⟩⟩,
   .regular ⟨.polynomial 47,[15, 405, 422, 12, 55],⟨areaIndex (3,4,8),true,(11253/100000)⟩⟩, .regular ⟨.polynomial 56,[423, 10, 14, 406, 56],⟨areaIndex (4,8,9),true,(112291/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[33, 416, 8, 411, 400, 30, 23],⟨areaIndex (1,7,9),true,(11659/125000)⟩⟩, .regular ⟨.polynomial 29,[7, 398, 392, 19, 422, 11, 55],⟨areaIndex (0,3,8),true,(127787/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[24, 400, 19, 418, 23, 404, 58],⟨areaIndex (0,2,7),true,(84687/500000)⟩⟩, .regular ⟨.polynomial 62,[10, 419, 69, 405, 16, 401, 59],⟨areaIndex (2,5,7),true,(41381/250000)⟩⟩,
   .regular ⟨.polynomial 57,[26, 391, 18, 425, 25, 395, 62],⟨areaIndex (1,5,8),true,(195421/1000000)⟩⟩, .regular ⟨.polynomial 63,[24, 392, 15, 426, 23, 396, 63],⟨areaIndex (2,5,8),true,(45801/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(45801/250000)⟩, ⟨areaIndex (1,5,8),true,(195421/1000000)⟩, ⟨areaIndex (2,5,7),true,(41381/250000)⟩,
   ⟨areaIndex (0,2,7),true,(84687/500000)⟩, ⟨areaIndex (0,3,8),true,(127787/1000000)⟩, ⟨areaIndex (1,7,9),true,(11659/125000)⟩,
   ⟨areaIndex (4,8,9),true,(112291/1000000)⟩, ⟨areaIndex (3,4,8),true,(11253/100000)⟩, ⟨areaIndex (3,5,9),true,(13697/125000)⟩,
   ⟨areaIndex (0,3,9),true,(113137/1000000)⟩, ⟨areaIndex (1,2,4),true,(109177/1000000)⟩, ⟨areaIndex (0,5,9),true,(7363/62500)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 64,[398, 1, 17, 397, 415, 393, 62],⟨areaIndex (5,8,9),true,(98939/1000000)⟩⟩, .regular ⟨.polynomial 65,[21, 426, 24, 6, 28, 397, 66],⟨areaIndex (4,7,9),true,(38413/250000)⟩⟩,
   .regular ⟨.polynomial 66,[74, 427, 434, 7, 447, 0, 65],⟨areaIndex (5,7,9),true,(47961/500000)⟩⟩, .regular ⟨.polynomial 32,[19, 0, 16, 41, 72, 399, 58],⟨areaIndex (4,7,9),true,(38579/250000)⟩⟩,
   .regular ⟨.polynomial 74,[39, 429, 9],⟨areaIndex (0,1,9),true,(190509/500000)⟩⟩, .regular ⟨.polynomial 34,[8, 61, 413],⟨areaIndex (0,2,3),true,(405213/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[9, 431, 44],⟨areaIndex (0,2,9),true,(397667/1000000)⟩⟩, .regular ⟨.polynomial 36,[11, 437, 14],⟨areaIndex (0,3,4),true,(333317/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[438, 38, 14],⟨areaIndex (0,4,9),true,(88539/250000)⟩⟩, .regular ⟨.polynomial 7,[422, 10, 402],⟨areaIndex (1,4,5),true,(381421/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[68, 15, 6],⟨areaIndex (1,4,9),true,(381341/1000000)⟩⟩, .regular ⟨.polynomial 8,[414, 11, 404],⟨areaIndex (2,4,5),true,(92301/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(92301/250000)⟩, ⟨areaIndex (1,4,9),true,(381341/1000000)⟩, ⟨areaIndex (1,4,5),true,(381421/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(88539/250000)⟩, ⟨areaIndex (0,3,4),true,(333317/1000000)⟩, ⟨areaIndex (0,2,9),true,(397667/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(405213/1000000)⟩, ⟨areaIndex (0,1,9),true,(190509/500000)⟩, ⟨areaIndex (4,7,9),true,(38579/250000)⟩,
   ⟨areaIndex (5,7,9),true,(47961/500000)⟩, ⟨areaIndex (4,7,9),true,(38413/250000)⟩, ⟨areaIndex (5,8,9),true,(98939/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 38,[416, 50, 8],⟨areaIndex (2,4,9),true,(382609/1000000)⟩⟩, .regular ⟨.polynomial 68,[15, 51, 10],⟨areaIndex (2,5,9),true,(396739/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[21, 411, 407],⟨areaIndex (3,4,5),true,(29853/100000)⟩⟩, .regular ⟨.polynomial 9,[7],⟨areaIndex (0,1,3),false,(666683/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[44],⟨areaIndex (0,3,4),false,(113883/200000)⟩⟩, .regular ⟨.polynomial 10,[37],⟨areaIndex (0,1,4),false,(299553/500000)⟩⟩,
   .regular ⟨.polynomial 10,[45],⟨areaIndex (1,3,4),false,(62191/100000)⟩⟩, .regular ⟨.polynomial 11,[7],⟨areaIndex (2,4,9),false,(157699/250000)⟩⟩,
   .regular ⟨.polynomial 11,[7],⟨areaIndex (2,4,5),false,(617391/1000000)⟩⟩, .regular ⟨.polynomial 69,[7],⟨areaIndex (4,5,9),false,(603261/1000000)⟩⟩,
   .support 39 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [44, 4] ⟨areaIndex (1,4,7),true,(17013/125000)⟩, .support 70 ⟨areaIndex (0,1,3), areaIndex (1,3,8), areaIndex (0,1,8), (1023/1000)⟩ [51, 65] ⟨areaIndex (0,1,8),true,(197769/1000000)⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(197769/1000000)⟩, ⟨areaIndex (1,4,7),true,(17013/125000)⟩, ⟨areaIndex (4,5,9),false,(603261/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(617391/1000000)⟩, ⟨areaIndex (2,4,9),false,(157699/250000)⟩, ⟨areaIndex (1,3,4),false,(62191/100000)⟩,
   ⟨areaIndex (0,1,4),false,(299553/500000)⟩, ⟨areaIndex (0,3,4),false,(113883/200000)⟩, ⟨areaIndex (0,1,3),false,(666683/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(29853/100000)⟩, ⟨areaIndex (2,5,9),true,(396739/1000000)⟩, ⟨areaIndex (2,4,9),true,(382609/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.support 40 ⟨areaIndex (0,4,7), areaIndex (0,3,4), areaIndex (0,3,7), (1023/1000)⟩ [46, 7] ⟨areaIndex (0,3,7),true,(145637/1000000)⟩, .support 75 ⟨areaIndex (1,4,5), areaIndex (4,5,7), areaIndex (1,5,7), (1023/1000)⟩ [15, 58] ⟨areaIndex (1,5,7),true,(99689/500000)⟩,
   .regular ⟨.polynomial 12,[11],⟨areaIndex (2,3,5),false,(70147/100000)⟩⟩, .regular ⟨.polynomial 13,[15],⟨areaIndex (2,3,4),false,(157699/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[12, 445, 3, 63, 12],⟨areaIndex (0,1,7),false,(214023/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[13, 446, 4, 64, 11, 12],⟨areaIndex (0,4,7),false,(25343/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[14, 447, 5, 65, 23, 450, 436],⟨areaIndex (2,7,9),true,(271/2000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[13, 444, 461, 7, 13],⟨areaIndex (0,1,8),false,(206553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[14, 445, 462, 8, 35, 454, 436],⟨areaIndex (2,7,8),true,(20971/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[15, 446, 463, 9, 25, 53],⟨areaIndex (3,4,8),true,(28493/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[16, 447, 464, 10, 25, 23],⟨areaIndex (4,8,9),true,(28543/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[422, 4, 460, 38, 27, 51, 433],⟨areaIndex (3,4,7),true,(175719/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(175719/1000000)⟩, ⟨areaIndex (4,8,9),true,(28543/250000)⟩, ⟨areaIndex (3,4,8),true,(28493/250000)⟩,
   ⟨areaIndex (2,7,8),true,(20971/200000)⟩, ⟨areaIndex (0,1,8),false,(206553/500000)⟩, ⟨areaIndex (2,7,9),true,(271/2000)⟩,
   ⟨areaIndex (0,4,7),false,(25343/50000)⟩, ⟨areaIndex (0,1,7),false,(214023/500000)⟩, ⟨areaIndex (2,3,4),false,(157699/250000)⟩,
   ⟨areaIndex (2,3,5),false,(70147/100000)⟩, ⟨areaIndex (1,5,7),true,(99689/500000)⟩, ⟨areaIndex (0,3,7),true,(145637/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[423, 5, 461, 39, 48, 445, 44],⟨areaIndex (3,5,7),true,(76697/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[424, 6, 462, 40, 41, 52, 76],⟨areaIndex (3,7,8),true,(26741/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[21, 4, 468, 42, 22, 19],⟨areaIndex (1,3,8),false,(547749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[22, 5, 469, 43, 464, 435, 35],⟨areaIndex (7,8,9),true,(2669/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[10, 432, 71, 470, 488, 50, 462],⟨areaIndex (1,2,8),true,(48773/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[11, 433, 72, 471, 50, 439, 437],⟨areaIndex (3,8,9),true,(48347/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[23, 6, 19, 459, 462, 448, 29],⟨areaIndex (2,7,9),true,(136307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[4, 5, 79, 460, 488, 55, 470],⟨areaIndex (0,5,7),true,(100423/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[16, 8, 448, 452, 3, 62, 457],⟨areaIndex (1,7,8),true,(133341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[25, 41, 2, 449, 493, 72, 40],⟨areaIndex (0,1,7),true,(197067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[26, 42, 3, 450, 25, 24],⟨areaIndex (4,5,7),false,(240949/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[431, 440, 444, 13, 41, 71, 487],⟨areaIndex (0,2,8),true,(23387/125000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(23387/125000)⟩, ⟨areaIndex (4,5,7),false,(240949/500000)⟩, ⟨areaIndex (0,1,7),true,(197067/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(133341/1000000)⟩, ⟨areaIndex (0,5,7),true,(100423/1000000)⟩, ⟨areaIndex (2,7,9),true,(136307/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(48347/500000)⟩, ⟨areaIndex (1,2,8),true,(48773/500000)⟩, ⟨areaIndex (7,8,9),true,(2669/25000)⟩,
   ⟨areaIndex (1,3,8),false,(547749/1000000)⟩, ⟨areaIndex (3,7,8),true,(26741/200000)⟩, ⟨areaIndex (3,5,7),true,(76697/500000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[432, 441, 445, 14, 23, 70, 4],⟨areaIndex (0,7,8),true,(28787/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[433, 442, 446, 15, 58, 40, 60],⟨areaIndex (0,8,9),true,(152427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,3, true⟩,[28, 49, 15, 443, 22, 23, 456],⟨areaIndex (2,3,8),false,(283701/500000)⟩⟩, .regular ⟨.polynomial 14,[5, 26, 468],⟨areaIndex (0,1,3),true,(54463/125000)⟩⟩,
   .regular ⟨.polynomial 15,[28, 482, 465],⟨areaIndex (0,1,4),true,(383769/1000000)⟩⟩, .regular ⟨.polynomial 16,[7, 478, 58],⟨areaIndex (0,1,9),true,(383339/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[57, 29, 462],⟨areaIndex (0,2,3),true,(408011/1000000)⟩⟩, .regular ⟨.polynomial 17,[7, 485, 458],⟨areaIndex (0,2,4),true,(46637/125000)⟩⟩,
   .regular ⟨.polynomial 51,[60, 486, 22],⟨areaIndex (0,3,4),true,(334759/1000000)⟩⟩, .regular ⟨.polynomial 18,[487, 8, 449],⟨areaIndex (0,4,7),true,(65987/200000)⟩⟩,
   .regular ⟨.polynomial 19,[488, 8, 23],⟨areaIndex (0,4,9),true,(359599/1000000)⟩⟩, .regular ⟨.polynomial 41,[476, 36, 23],⟨areaIndex (1,3,4),true,(404823/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(404823/1000000)⟩, ⟨areaIndex (0,4,9),true,(359599/1000000)⟩, ⟨areaIndex (0,4,7),true,(65987/200000)⟩,
   ⟨areaIndex (0,3,4),true,(334759/1000000)⟩, ⟨areaIndex (0,2,4),true,(46637/125000)⟩, ⟨areaIndex (0,2,3),true,(408011/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(383339/1000000)⟩, ⟨areaIndex (0,1,4),true,(383769/1000000)⟩, ⟨areaIndex (0,1,3),true,(54463/125000)⟩,
   ⟨areaIndex (2,3,8),false,(283701/500000)⟩, ⟨areaIndex (0,8,9),true,(152427/1000000)⟩, ⟨areaIndex (0,7,8),true,(28787/200000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 52,[477, 34, 23],⟨areaIndex (1,3,5),true,(111443/250000)⟩⟩, .regular ⟨.polynomial 20,[478, 16, 23],⟨areaIndex (1,3,8),true,(180023/500000)⟩⟩,
   .regular ⟨.polynomial 53,[39, 67, 58],⟨areaIndex (1,4,9),true,(95923/250000)⟩⟩, .regular ⟨.polynomial 22,[471, 467, 27],⟨areaIndex (2,3,4),true,(361719/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[472, 31, 26],⟨areaIndex (2,3,8),true,(8289/25000)⟩⟩, .regular ⟨.polynomial 71,[32, 22, 25],⟨areaIndex (2,8,9),true,(173961/500000)⟩⟩,
   .regular ⟨.polynomial 54,[32, 463, 459],⟨areaIndex (3,4,5),true,(74993/250000)⟩⟩, .regular ⟨.polynomial 59,[15, 494, 512, 71, 35],⟨areaIndex (0,3,5),true,(25371/200000)⟩⟩,
   .regular ⟨.polynomial 43,[513, 18, 14, 495, 36],⟨areaIndex (0,5,9),true,(120613/1000000)⟩⟩, .regular ⟨.polynomial 72,[517, 46, 16, 491, 40],⟨areaIndex (1,2,4),true,(2259/20000)⟩⟩,
   .regular ⟨.polynomial 45,[18, 468, 13, 485, 51],⟨areaIndex (0,3,9),true,(57607/500000)⟩⟩, .regular ⟨.polynomial 46,[10, 469, 486, 4, 52],⟨areaIndex (3,5,9),true,(55759/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(55759/500000)⟩, ⟨areaIndex (0,3,9),true,(57607/500000)⟩, ⟨areaIndex (1,2,4),true,(2259/20000)⟩,
   ⟨areaIndex (0,5,9),true,(120613/1000000)⟩, ⟨areaIndex (0,3,5),true,(25371/200000)⟩, ⟨areaIndex (3,4,5),true,(74993/250000)⟩,
   ⟨areaIndex (2,8,9),true,(173961/500000)⟩, ⟨areaIndex (2,3,8),true,(8289/25000)⟩, ⟨areaIndex (2,3,4),true,(361719/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(95923/250000)⟩, ⟨areaIndex (1,3,8),true,(180023/500000)⟩, ⟨areaIndex (1,3,5),true,(111443/250000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 47,[15, 485, 502, 12, 54],⟨areaIndex (3,4,8),true,(57403/500000)⟩⟩, .regular ⟨.polynomial 56,[503, 10, 14, 486, 55],⟨areaIndex (4,8,9),true,(57691/500000)⟩⟩,
   .regular ⟨.polynomial 73,[32, 496, 8, 491, 480, 29, 23],⟨areaIndex (1,7,9),true,(9473/100000)⟩⟩, .regular ⟨.polynomial 29,[7, 478, 472, 19, 502, 11, 54],⟨areaIndex (0,3,8),true,(32449/250000)⟩⟩,
   .regular ⟨.polynomial 61,[24, 480, 19, 498, 23, 484, 57],⟨areaIndex (0,2,7),true,(172603/1000000)⟩⟩, .regular ⟨.polynomial 62,[10, 499, 67, 485, 16, 481, 58],⟨areaIndex (2,5,7),true,(33711/200000)⟩⟩,
   .regular ⟨.polynomial 57,[26, 471, 18, 505, 25, 475, 61],⟨areaIndex (1,5,8),true,(99979/500000)⟩⟩, .regular ⟨.polynomial 63,[24, 472, 15, 506, 23, 476, 62],⟨areaIndex (2,5,8),true,(46663/250000)⟩⟩,
   .regular ⟨.polynomial 64,[478, 1, 17, 477, 495, 473, 61],⟨areaIndex (5,8,9),true,(20237/200000)⟩⟩, .regular ⟨.polynomial 65,[21, 506, 24, 6, 28, 477, 65],⟨areaIndex (4,7,9),true,(39393/250000)⟩⟩,
   .regular ⟨.polynomial 66,[72, 507, 514, 7, 527, 0, 64],⟨areaIndex (5,7,9),true,(98373/1000000)⟩⟩, .regular ⟨.polynomial 32,[19, 0, 16, 40, 71, 479, 56],⟨areaIndex (4,7,9),true,(39491/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(39491/250000)⟩, ⟨areaIndex (5,7,9),true,(98373/1000000)⟩, ⟨areaIndex (4,7,9),true,(39393/250000)⟩,
   ⟨areaIndex (5,8,9),true,(20237/200000)⟩, ⟨areaIndex (2,5,8),true,(46663/250000)⟩, ⟨areaIndex (1,5,8),true,(99979/500000)⟩,
   ⟨areaIndex (2,5,7),true,(33711/200000)⟩, ⟨areaIndex (0,2,7),true,(172603/1000000)⟩, ⟨areaIndex (0,3,8),true,(32449/250000)⟩,
   ⟨areaIndex (1,7,9),true,(9473/100000)⟩, ⟨areaIndex (4,8,9),true,(57691/500000)⟩, ⟨areaIndex (3,4,8),true,(57403/500000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 74,[38, 509, 9],⟨areaIndex (0,1,9),true,(384797/1000000)⟩⟩, .regular ⟨.polynomial 35,[8, 510, 42],⟨areaIndex (0,2,9),true,(40191/100000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 516, 13],⟨areaIndex (0,3,4),true,(168801/500000)⟩⟩, .regular ⟨.polynomial 58,[517, 37, 13],⟨areaIndex (0,4,9),true,(360809/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[501, 9, 481],⟨areaIndex (1,4,5),true,(192979/500000)⟩⟩, .regular ⟨.polynomial 49,[66, 14, 5],⟨areaIndex (1,4,9),true,(194399/500000)⟩⟩,
   .regular ⟨.polynomial 8,[493, 10, 483],⟨areaIndex (2,4,5),true,(93163/250000)⟩⟩, .regular ⟨.polynomial 38,[495, 48, 7],⟨areaIndex (2,4,9),true,(387271/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[14, 49, 9],⟨areaIndex (2,5,9),true,(80647/200000)⟩⟩, .regular ⟨.polynomial 50,[20, 490, 486],⟨areaIndex (3,4,5),true,(150403/500000)⟩⟩,
   .regular ⟨.polynomial 9,[7],⟨areaIndex (0,1,3),false,(331199/500000)⟩⟩, .regular ⟨.polynomial 9,[43],⟨areaIndex (0,3,4),false,(70537/125000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(70537/125000)⟩, ⟨areaIndex (0,1,3),false,(331199/500000)⟩, ⟨areaIndex (3,4,5),true,(150403/500000)⟩,
   ⟨areaIndex (2,5,9),true,(80647/200000)⟩, ⟨areaIndex (2,4,9),true,(387271/1000000)⟩, ⟨areaIndex (2,4,5),true,(93163/250000)⟩,
   ⟨areaIndex (1,4,9),true,(194399/500000)⟩, ⟨areaIndex (1,4,5),true,(192979/500000)⟩, ⟨areaIndex (0,4,9),true,(360809/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(168801/500000)⟩, ⟨areaIndex (0,2,9),true,(40191/100000)⟩, ⟨areaIndex (0,1,9),true,(384797/1000000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 10,[36],⟨areaIndex (0,1,4),false,(595177/1000000)⟩⟩, .regular ⟨.polynomial 10,[44],⟨areaIndex (1,3,4),false,(616231/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[7],⟨areaIndex (2,4,9),false,(156837/250000)⟩⟩, .regular ⟨.polynomial 11,[7],⟨areaIndex (2,4,5),false,(612729/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[7],⟨areaIndex (4,5,9),false,(119353/200000)⟩⟩, .support 39 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [43, 4] ⟨areaIndex (1,4,7),true,(6899/50000)⟩,
   .support 70 ⟨areaIndex (0,1,3), areaIndex (1,3,8), areaIndex (0,1,8), (1023/1000)⟩ [50, 63] ⟨areaIndex (0,1,8),true,(202413/1000000)⟩, .support 40 ⟨areaIndex (0,4,7), areaIndex (0,3,4), areaIndex (0,3,7), (1023/1000)⟩ [45, 7] ⟨areaIndex (0,3,7),true,(147939/1000000)⟩,
   .support 75 ⟨areaIndex (1,4,5), areaIndex (4,5,7), areaIndex (1,5,7), (1023/1000)⟩ [15, 57] ⟨areaIndex (1,5,7),true,(204147/1000000)⟩, .regular ⟨.polynomial 12,[11],⟨areaIndex (2,3,5),false,(349597/500000)⟩⟩,
   .regular ⟨.polynomial 13,[15],⟨areaIndex (2,3,4),false,(156837/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[12, 524, 3, 61, 12],⟨areaIndex (0,1,7),false,(421459/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,1,7),false,(421459/1000000)⟩, ⟨areaIndex (2,3,4),false,(156837/250000)⟩, ⟨areaIndex (2,3,5),false,(349597/500000)⟩,
   ⟨areaIndex (1,5,7),true,(204147/1000000)⟩, ⟨areaIndex (0,3,7),true,(147939/1000000)⟩, ⟨areaIndex (0,1,8),true,(202413/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(6899/50000)⟩, ⟨areaIndex (4,5,9),false,(119353/200000)⟩, ⟨areaIndex (2,4,5),false,(612729/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(156837/250000)⟩, ⟨areaIndex (1,3,4),false,(616231/1000000)⟩, ⟨areaIndex (0,1,4),false,(595177/1000000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[13, 525, 4, 62, 11, 12],⟨areaIndex (0,4,7),false,(125607/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[14, 526, 5, 63, 23, 529, 515],⟨areaIndex (2,7,9),true,(13637/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[13, 523, 540, 7, 13],⟨areaIndex (0,1,8),false,(409177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[14, 524, 541, 8, 34, 533, 515],⟨areaIndex (2,7,8),true,(52719/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[15, 525, 542, 9, 25, 52],⟨areaIndex (3,4,8),true,(14501/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[16, 526, 543, 10, 25, 23],⟨areaIndex (4,8,9),true,(11713/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[501, 4, 539, 37, 27, 50, 512],⟨areaIndex (3,4,7),true,(177073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[502, 5, 540, 38, 47, 524, 43],⟨areaIndex (3,5,7),true,(155329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[503, 6, 541, 39, 40, 51, 74],⟨areaIndex (3,7,8),true,(134671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[21, 4, 547, 41, 22, 19],⟨areaIndex (1,3,8),false,(135653/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[9, 510, 69, 548, 566, 48, 540],⟨areaIndex (1,2,8),true,(19743/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[10, 511, 70, 549, 48, 517, 515],⟨areaIndex (3,8,9),true,(97111/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(97111/1000000)⟩, ⟨areaIndex (1,2,8),true,(19743/200000)⟩, ⟨areaIndex (1,3,8),false,(135653/250000)⟩,
   ⟨areaIndex (3,7,8),true,(134671/1000000)⟩, ⟨areaIndex (3,5,7),true,(155329/1000000)⟩, ⟨areaIndex (3,4,7),true,(177073/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(11713/100000)⟩, ⟨areaIndex (3,4,8),true,(14501/125000)⟩, ⟨areaIndex (2,7,8),true,(52719/500000)⟩,
   ⟨areaIndex (0,1,8),false,(409177/1000000)⟩, ⟨areaIndex (2,7,9),true,(13637/100000)⟩, ⟨areaIndex (0,4,7),false,(125607/250000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[22, 5, 18, 537, 540, 526, 28],⟨areaIndex (2,7,9),true,(13741/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[3, 4, 76, 538, 566, 53, 548],⟨areaIndex (0,5,7),true,(101319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[15, 7, 526, 530, 3, 60, 535],⟨areaIndex (1,7,8),true,(671/5000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[24, 39, 2, 527, 571, 70, 38],⟨areaIndex (0,1,7),true,(24993/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[25, 40, 3, 528, 24, 23],⟨areaIndex (4,5,7),false,(95231/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[509, 518, 522, 12, 21, 67, 3],⟨areaIndex (0,7,8),true,(72573/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[510, 519, 523, 13, 55, 38, 57],⟨areaIndex (0,8,9),true,(77697/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[26, 46, 13, 520, 71, 567, 41],⟨areaIndex (0,2,8),true,(23579/125000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 24, 545],⟨areaIndex (0,1,3),true,(440883/1000000)⟩⟩, .regular ⟨.polynomial 15,[26, 559, 542],⟨areaIndex (0,1,4),true,(388413/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[53, 26, 538],⟨areaIndex (0,2,3),true,(206771/500000)⟩⟩, .regular ⟨.polynomial 17,[3, 561, 534],⟨areaIndex (0,2,4),true,(46829/125000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(46829/125000)⟩, ⟨areaIndex (0,2,3),true,(206771/500000)⟩, ⟨areaIndex (0,1,4),true,(388413/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(440883/1000000)⟩, ⟨areaIndex (0,2,8),true,(23579/125000)⟩, ⟨areaIndex (0,8,9),true,(77697/500000)⟩,
   ⟨areaIndex (0,7,8),true,(72573/500000)⟩, ⟨areaIndex (4,5,7),false,(95231/200000)⟩, ⟨areaIndex (0,1,7),true,(24993/125000)⟩,
   ⟨areaIndex (1,7,8),true,(671/5000)⟩, ⟨areaIndex (0,5,7),true,(101319/1000000)⟩, ⟨areaIndex (2,7,9),true,(13741/100000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 51,[56, 562, 19],⟨areaIndex (0,3,4),true,(84701/250000)⟩⟩, .regular ⟨.polynomial 18,[563, 7, 525],⟨areaIndex (0,4,7),true,(165573/500000)⟩⟩,
   .regular ⟨.polynomial 19,[564, 7, 20],⟨areaIndex (0,4,9),true,(91381/250000)⟩⟩, .regular ⟨.polynomial 41,[552, 33, 20],⟨areaIndex (1,3,4),true,(408053/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[553, 31, 20],⟨areaIndex (1,3,5),true,(113119/250000)⟩⟩, .regular ⟨.polynomial 20,[554, 14, 20],⟨areaIndex (1,3,8),true,(361871/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[36, 63, 54],⟨areaIndex (1,4,9),true,(195337/500000)⟩⟩, .regular ⟨.polynomial 22,[547, 543, 24],⟨areaIndex (2,3,4),true,(363073/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[548, 28, 23],⟨areaIndex (2,3,8),true,(333109/1000000)⟩⟩, .regular ⟨.polynomial 76,[63, 20, 58],⟨areaIndex (2,5,9),true,(202169/500000)⟩⟩,
   .regular ⟨.polynomial 54,[29, 539, 535],⟨areaIndex (3,4,5),true,(37751/125000)⟩⟩, .regular ⟨.polynomial 59,[14, 570, 588, 67, 32],⟨areaIndex (0,3,5),true,(129707/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(129707/1000000)⟩, ⟨areaIndex (3,4,5),true,(37751/125000)⟩, ⟨areaIndex (2,5,9),true,(202169/500000)⟩,
   ⟨areaIndex (2,3,8),true,(333109/1000000)⟩, ⟨areaIndex (2,3,4),true,(363073/1000000)⟩, ⟨areaIndex (1,4,9),true,(195337/500000)⟩,
   ⟨areaIndex (1,3,8),true,(361871/1000000)⟩, ⟨areaIndex (1,3,5),true,(113119/250000)⟩, ⟨areaIndex (1,3,4),true,(408053/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(91381/250000)⟩, ⟨areaIndex (0,4,7),true,(165573/500000)⟩, ⟨areaIndex (0,3,4),true,(84701/250000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 72,[592, 42, 14, 566, 36],⟨areaIndex (1,2,4),true,(58077/500000)⟩⟩, .regular ⟨.polynomial 46,[8, 543, 560, 2, 47],⟨areaIndex (3,5,9),true,(14233/125000)⟩⟩,
   .regular ⟨.polynomial 47,[13, 559, 576, 10, 49],⟨areaIndex (3,4,8),true,(1167/10000)⟩⟩, .regular ⟨.polynomial 56,[577, 8, 12, 560, 50],⟨areaIndex (4,8,9),true,(1477/12500)⟩⟩,
   .regular ⟨.polynomial 77,[2, 570, 6, 565, 554, 43, 42],⟨areaIndex (1,7,9),true,(96079/1000000)⟩⟩, .regular ⟨.polynomial 29,[5, 552, 546, 17, 576, 9, 49],⟨areaIndex (0,3,8),true,(26331/200000)⟩⟩,
   .regular ⟨.polynomial 61,[21, 554, 17, 572, 20, 558, 52],⟨areaIndex (0,2,7),true,(88143/500000)⟩⟩, .regular ⟨.polynomial 62,[8, 573, 62, 559, 14, 555, 53],⟨areaIndex (2,5,7),true,(10757/62500)⟩⟩,
   .regular ⟨.polynomial 57,[23, 545, 16, 579, 22, 549, 56],⟨areaIndex (1,5,8),true,(203923/1000000)⟩⟩, .regular ⟨.polynomial 63,[22, 546, 13, 580, 21, 550, 57],⟨areaIndex (2,5,8),true,(189733/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[552, 1, 15, 551, 569, 547, 56],⟨areaIndex (5,8,9),true,(10377/100000)⟩⟩, .regular ⟨.polynomial 65,[19, 580, 22, 6, 25, 551, 60],⟨areaIndex (4,7,9),true,(32193/200000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(32193/200000)⟩, ⟨areaIndex (5,8,9),true,(10377/100000)⟩, ⟨areaIndex (2,5,8),true,(189733/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(203923/1000000)⟩, ⟨areaIndex (2,5,7),true,(10757/62500)⟩, ⟨areaIndex (0,2,7),true,(88143/500000)⟩,
   ⟨areaIndex (0,3,8),true,(26331/200000)⟩, ⟨areaIndex (1,7,9),true,(96079/1000000)⟩, ⟨areaIndex (4,8,9),true,(1477/12500)⟩,
   ⟨areaIndex (3,4,8),true,(1167/10000)⟩, ⟨areaIndex (3,5,9),true,(14233/125000)⟩, ⟨areaIndex (1,2,4),true,(58077/500000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 66,[67, 581, 588, 7, 601, 0, 59],⟨areaIndex (5,7,9),true,(12559/125000)⟩⟩, .regular ⟨.polynomial 32,[17, 0, 14, 36, 66, 553, 51],⟨areaIndex (4,7,9),true,(161091/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[34, 583, 9],⟨areaIndex (0,1,9),true,(389023/1000000)⟩⟩, .regular ⟨.polynomial 35,[8, 584, 38],⟨areaIndex (0,2,9),true,(50837/125000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 590, 13],⟨areaIndex (0,3,4),true,(68271/200000)⟩⟩, .regular ⟨.polynomial 58,[591, 34, 13],⟨areaIndex (0,4,9),true,(183277/500000)⟩⟩,
   .regular ⟨.polynomial 7,[575, 9, 555],⟨areaIndex (1,4,5),true,(389923/1000000)⟩⟩, .regular ⟨.polynomial 49,[61, 14, 5],⟨areaIndex (1,4,9),true,(7903/20000)⟩⟩,
   .regular ⟨.polynomial 78,[572, 12, 48],⟨areaIndex (2,3,5),true,(420441/1000000)⟩⟩, .regular ⟨.polynomial 8,[568, 11, 558],⟨areaIndex (2,4,5),true,(375733/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[570, 45, 8],⟨areaIndex (2,4,9),true,(391501/1000000)⟩⟩, .regular ⟨.polynomial 68,[15, 46, 10],⟨areaIndex (2,5,9),true,(204997/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(204997/500000)⟩, ⟨areaIndex (2,4,9),true,(391501/1000000)⟩, ⟨areaIndex (2,4,5),true,(375733/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(420441/1000000)⟩, ⟨areaIndex (1,4,9),true,(7903/20000)⟩, ⟨areaIndex (1,4,5),true,(389923/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(183277/500000)⟩, ⟨areaIndex (0,3,4),true,(68271/200000)⟩, ⟨areaIndex (0,2,9),true,(50837/125000)⟩,
   ⟨areaIndex (0,1,9),true,(389023/1000000)⟩, ⟨areaIndex (4,7,9),true,(161091/1000000)⟩, ⟨areaIndex (5,7,9),true,(12559/125000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 50,[21, 565, 561],⟨areaIndex (3,4,5),true,(3027/10000)⟩⟩, .regular ⟨.polynomial 9,[8],⟨areaIndex (0,1,3),false,(131729/200000)⟩⟩,
   .regular ⟨.polynomial 9,[41],⟨areaIndex (0,3,4),false,(559117/1000000)⟩⟩, .regular ⟨.polynomial 10,[35],⟨areaIndex (0,1,4),false,(591947/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[42],⟨areaIndex (1,3,4),false,(611587/1000000)⟩⟩, .regular ⟨.polynomial 11,[7],⟨areaIndex (2,4,9),false,(624267/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[7],⟨areaIndex (2,4,5),false,(608499/1000000)⟩⟩, .regular ⟨.polynomial 69,[7],⟨areaIndex (4,5,9),false,(295003/500000)⟩⟩,
   .support 39 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [42, 4] ⟨areaIndex (1,4,7),true,(34883/250000)⟩, .support 70 ⟨areaIndex (0,1,3), areaIndex (1,3,8), areaIndex (0,1,8), (1023/1000)⟩ [48, 59] ⟨areaIndex (0,1,8),true,(207033/1000000)⟩,
   .support 40 ⟨areaIndex (0,4,7), areaIndex (0,3,4), areaIndex (0,3,7), (1023/1000)⟩ [44, 7] ⟨areaIndex (0,3,7),true,(150159/1000000)⟩, .support 75 ⟨areaIndex (1,4,5), areaIndex (4,5,7), areaIndex (1,5,7), (1023/1000)⟩ [16, 54] ⟨areaIndex (1,5,7),true,(208433/1000000)⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(208433/1000000)⟩, ⟨areaIndex (0,3,7),true,(150159/1000000)⟩, ⟨areaIndex (0,1,8),true,(207033/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(34883/250000)⟩, ⟨areaIndex (4,5,9),false,(295003/500000)⟩, ⟨areaIndex (2,4,5),false,(608499/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(624267/1000000)⟩, ⟨areaIndex (1,3,4),false,(611587/1000000)⟩, ⟨areaIndex (0,1,4),false,(591947/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(559117/1000000)⟩, ⟨areaIndex (0,1,3),false,(131729/200000)⟩, ⟨areaIndex (3,4,5),true,(3027/10000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 12,[11],⟨areaIndex (2,3,5),false,(6973/10000)⟩⟩, .regular ⟨.polynomial 12,[16],⟨areaIndex (3,4,5),false,(579559/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[16],⟨areaIndex (2,3,4),false,(624267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[13, 600, 4, 59, 11, 12],⟨areaIndex (0,4,7),false,(498399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[12, 597, 614, 6, 12],⟨areaIndex (0,1,8),false,(405947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[13, 598, 615, 7, 24, 49],⟨areaIndex (3,4,8),true,(58869/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[14, 599, 616, 8, 24, 22],⟨areaIndex (4,8,9),true,(11967/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[574, 66, 612, 36, 26, 47, 585],⟨areaIndex (3,4,7),true,(44591/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[575, 67, 613, 37, 44, 23, 42],⟨areaIndex (3,5,7),true,(158083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[576, 68, 614, 38, 39, 48, 69],⟨areaIndex (3,7,8),true,(5423/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[19, 4, 620, 40, 20, 17],⟨areaIndex (1,3,8),false,(53801/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[7, 583, 65, 621, 639, 46, 613],⟨areaIndex (1,2,8),true,(99743/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(99743/1000000)⟩, ⟨areaIndex (1,3,8),false,(53801/100000)⟩, ⟨areaIndex (3,7,8),true,(5423/40000)⟩,
   ⟨areaIndex (3,5,7),true,(158083/1000000)⟩, ⟨areaIndex (3,4,7),true,(44591/250000)⟩, ⟨areaIndex (4,8,9),true,(11967/100000)⟩,
   ⟨areaIndex (3,4,8),true,(58869/500000)⟩, ⟨areaIndex (0,1,8),false,(405947/1000000)⟩, ⟨areaIndex (0,4,7),false,(498399/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(624267/1000000)⟩, ⟨areaIndex (3,4,5),false,(579559/1000000)⟩, ⟨areaIndex (2,3,5),false,(6973/10000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[19, 4, 15, 609, 20, 21],⟨areaIndex (0,4,7),false,(123611/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[20, 5, 16, 610, 613, 599, 26],⟨areaIndex (2,7,9),true,(138391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[3, 4, 71, 611, 639, 50, 621],⟨areaIndex (0,5,7),true,(25539/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[12, 7, 599, 603, 3, 57, 608],⟨areaIndex (1,7,8),true,(134981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[22, 38, 2, 600, 644, 66, 37],⟨areaIndex (0,1,7),true,(50647/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[15, 590, 594, 11, 18, 63, 2],⟨areaIndex (0,7,8),true,(36651/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[22, 43, 11, 591, 66, 638, 38],⟨areaIndex (0,2,8),true,(191979/1000000)⟩⟩, .regular ⟨.polynomial 14,[2, 20, 616],⟨areaIndex (0,1,3),true,(445747/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[22, 630, 613],⟨areaIndex (0,1,4),true,(393033/1000000)⟩⟩, .regular ⟨.polynomial 60,[50, 22, 609],⟨areaIndex (0,2,3),true,(83889/200000)⟩⟩,
   .regular ⟨.polynomial 17,[3, 632, 605],⟨areaIndex (0,2,4),true,(377979/1000000)⟩⟩, .regular ⟨.polynomial 51,[53, 633, 17],⟨areaIndex (0,3,4),true,(342393/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(342393/1000000)⟩, ⟨areaIndex (0,2,4),true,(377979/1000000)⟩, ⟨areaIndex (0,2,3),true,(83889/200000)⟩,
   ⟨areaIndex (0,1,4),true,(393033/1000000)⟩, ⟨areaIndex (0,1,3),true,(445747/1000000)⟩, ⟨areaIndex (0,2,8),true,(191979/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(36651/250000)⟩, ⟨areaIndex (0,1,7),true,(50647/250000)⟩, ⟨areaIndex (1,7,8),true,(134981/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(25539/250000)⟩, ⟨areaIndex (2,7,9),true,(138391/1000000)⟩, ⟨areaIndex (0,4,7),false,(123611/250000)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 18,[634, 6, 596],⟨areaIndex (0,4,7),true,(83151/250000)⟩⟩, .regular ⟨.polynomial 41,[622, 28, 17],⟨areaIndex (1,3,4),true,(25681/62500)⟩⟩,
   .regular ⟨.polynomial 52,[623, 26, 17],⟨areaIndex (1,3,5),true,(114879/250000)⟩⟩, .regular ⟨.polynomial 20,[624, 11, 17],⟨areaIndex (1,3,8),true,(90889/250000)⟩⟩,
   .regular ⟨.polynomial 22,[616, 612, 20],⟨areaIndex (2,3,4),true,(91091/250000)⟩⟩, .regular ⟨.polynomial 76,[57, 15, 52],⟨areaIndex (2,5,9),true,(16439/40000)⟩⟩,
   .regular ⟨.polynomial 54,[24, 607, 603],⟨areaIndex (3,4,5),true,(151869/500000)⟩⟩, .regular ⟨.polynomial 59,[11, 638, 656, 61, 26],⟨areaIndex (0,3,5),true,(132279/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[5, 610, 627, 1, 39],⟨areaIndex (3,5,9),true,(116063/1000000)⟩⟩, .regular ⟨.polynomial 47,[9, 626, 643, 7, 41],⟨areaIndex (3,4,8),true,(29587/250000)⟩⟩,
   .regular ⟨.polynomial 77,[1, 636, 4, 631, 620, 34, 33],⟨areaIndex (1,7,9),true,(9809/100000)⟩⟩, .regular ⟨.polynomial 29,[3, 618, 612, 12, 642, 6, 40],⟨areaIndex (0,3,8),true,(16709/125000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(16709/125000)⟩, ⟨areaIndex (1,7,9),true,(9809/100000)⟩, ⟨areaIndex (3,4,8),true,(29587/250000)⟩,
   ⟨areaIndex (3,5,9),true,(116063/1000000)⟩, ⟨areaIndex (0,3,5),true,(132279/1000000)⟩, ⟨areaIndex (3,4,5),true,(151869/500000)⟩,
   ⟨areaIndex (2,5,9),true,(16439/40000)⟩, ⟨areaIndex (2,3,4),true,(91091/250000)⟩, ⟨areaIndex (1,3,8),true,(90889/250000)⟩,
   ⟨areaIndex (1,3,5),true,(114879/250000)⟩, ⟨areaIndex (1,3,4),true,(25681/62500)⟩, ⟨areaIndex (0,4,7),true,(83151/250000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 61,[16, 620, 12, 638, 15, 624, 43],⟨areaIndex (0,2,7),true,(179613/1000000)⟩⟩, .regular ⟨.polynomial 63,[15, 610, 8, 644, 14, 614, 46],⟨areaIndex (2,5,8),true,(48311/250000)⟩⟩,
   .regular ⟨.polynomial 65,[12, 643, 14, 3, 17, 614, 48],⟨areaIndex (4,7,9),true,(32901/200000)⟩⟩, .regular ⟨.polynomial 74,[22, 644, 4],⟨areaIndex (0,1,9),true,(196839/500000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 650, 6],⟨areaIndex (0,3,4),true,(17251/50000)⟩⟩, .regular ⟨.polynomial 8,[624, 3, 614],⟨areaIndex (2,4,5),true,(94811/250000)⟩⟩,
   .regular ⟨.polynomial 38,[626, 28, 3],⟨areaIndex (2,4,9),true,(49487/125000)⟩⟩, .regular ⟨.polynomial 9,[2],⟨areaIndex (0,1,3),false,(32749/50000)⟩⟩,
   .regular ⟨.polynomial 9,[24],⟨areaIndex (0,3,4),false,(554253/1000000)⟩⟩, .regular ⟨.polynomial 10,[19],⟨areaIndex (0,1,4),false,(36819/62500)⟩⟩,
   .regular ⟨.polynomial 10,[25],⟨areaIndex (1,3,4),false,(606967/1000000)⟩⟩, .regular ⟨.polynomial 11,[5],⟨areaIndex (2,4,9),false,(155189/250000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(155189/250000)⟩, ⟨areaIndex (1,3,4),false,(606967/1000000)⟩, ⟨areaIndex (0,1,4),false,(36819/62500)⟩,
   ⟨areaIndex (0,3,4),false,(554253/1000000)⟩, ⟨areaIndex (0,1,3),false,(32749/50000)⟩, ⟨areaIndex (2,4,9),true,(49487/125000)⟩,
   ⟨areaIndex (2,4,5),true,(94811/250000)⟩, ⟨areaIndex (0,3,4),true,(17251/50000)⟩, ⟨areaIndex (0,1,9),true,(196839/500000)⟩,
   ⟨areaIndex (4,7,9),true,(32901/200000)⟩, ⟨areaIndex (2,5,8),true,(48311/250000)⟩, ⟨areaIndex (0,2,7),true,(179613/1000000)⟩] ++ state49

theorem steps50_checked : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.support 79 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [27, 35] ⟨areaIndex (0,1,7),true,(203069/1000000)⟩, .support 39 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [24, 3] ⟨areaIndex (1,4,7),true,(14107/100000)⟩,
   .support 70 ⟨areaIndex (0,1,3), areaIndex (1,3,8), areaIndex (0,1,8), (1023/1000)⟩ [30, 39] ⟨areaIndex (0,1,8),true,(105661/500000)⟩, .support 40 ⟨areaIndex (0,4,7), areaIndex (0,3,4), areaIndex (0,3,7), (1023/1000)⟩ [26, 6] ⟨areaIndex (0,3,7),true,(152401/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[8, 649, 0, 3, 31, 5],⟨areaIndex (1,4,7),false,(323749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,3, true⟩,[7, 646, 663, 2, 33, 8],⟨areaIndex (0,3,8),false,(38611/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[8, 647, 664, 3, 13, 28],⟨areaIndex (3,4,8),true,(59667/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[622, 41, 660, 18, 14, 26, 633],⟨areaIndex (3,4,7),true,(179619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[11, 1, 666, 20, 12, 9],⟨areaIndex (1,3,8),false,(1067/2000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[10, 1, 7, 654, 11, 12],⟨areaIndex (0,4,7),false,(490741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 2, 8, 655, 658, 644, 15],⟨areaIndex (2,7,9),true,(139409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,3,4, true⟩,[12, 3, 9, 656, 12],⟨areaIndex (3,4,7),false,(372897/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(372897/1000000)⟩, ⟨areaIndex (2,7,9),true,(139409/1000000)⟩, ⟨areaIndex (0,4,7),false,(490741/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(1067/2000)⟩, ⟨areaIndex (3,4,7),true,(179619/1000000)⟩, ⟨areaIndex (3,4,8),true,(59667/500000)⟩,
   ⟨areaIndex (0,3,8),false,(38611/125000)⟩, ⟨areaIndex (1,4,7),false,(323749/1000000)⟩, ⟨areaIndex (0,3,7),true,(152401/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(105661/500000)⟩, ⟨areaIndex (1,4,7),true,(14107/100000)⟩, ⟨areaIndex (0,1,7),true,(203069/1000000)⟩] ++ state50

theorem steps51_checked : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[12, 21, 1, 644, 688, 39, 20],⟨areaIndex (0,1,7),true,(205427/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(205427/1000000)⟩] ++ state51

theorem steps52_checked : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(445747/1000000)⟩, ⟨areaIndex (0,1,3),false,(32749/50000)⟩, ⟨areaIndex (0,1,4),false,(36819/62500)⟩,
   ⟨areaIndex (0,1,7),true,(205427/1000000)⟩, ⟨areaIndex (0,1,8),true,(105661/500000)⟩, ⟨areaIndex (0,3,4),true,(17251/50000)⟩,
   ⟨areaIndex (0,3,4),false,(554253/1000000)⟩, ⟨areaIndex (0,3,7),true,(152401/1000000)⟩, ⟨areaIndex (0,3,8),false,(38611/125000)⟩,
   ⟨areaIndex (0,4,7),true,(83151/250000)⟩, ⟨areaIndex (0,4,7),false,(490741/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(25681/62500)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(90889/250000)⟩,
   ⟨areaIndex (1,3,8),false,(1067/2000)⟩, ⟨areaIndex (1,4,7),false,(323749/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),false,(372897/1000000)⟩, ⟨areaIndex (3,4,8),true,(59667/500000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  have hb7 := replayFast_sound hs hx hr hb6 steps6_checked
  have hb8 := replayFast_sound hs hx hr hb7 steps7_checked
  have hb9 := replayFast_sound hs hx hr hb8 steps8_checked
  have hb10 := replayFast_sound hs hx hr hb9 steps9_checked
  have hb11 := replayFast_sound hs hx hr hb10 steps10_checked
  have hb12 := replayFast_sound hs hx hr hb11 steps11_checked
  have hb13 := replayFast_sound hs hx hr hb12 steps12_checked
  have hb14 := replayFast_sound hs hx hr hb13 steps13_checked
  have hb15 := replayFast_sound hs hx hr hb14 steps14_checked
  have hb16 := replayFast_sound hs hx hr hb15 steps15_checked
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  have hb19 := replayFast_sound hs hx hr hb18 steps18_checked
  have hb20 := replayFast_sound hs hx hr hb19 steps19_checked
  have hb21 := replayFast_sound hs hx hr hb20 steps20_checked
  have hb22 := replayFast_sound hs hx hr hb21 steps21_checked
  have hb23 := replayFast_sound hs hx hr hb22 steps22_checked
  have hb24 := replayFast_sound hs hx hr hb23 steps23_checked
  have hb25 := replayFast_sound hs hx hr hb24 steps24_checked
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hb29 := replayFast_sound hs hx hr hb28 steps28_checked
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hb37 := replayFast_sound hs hx hr hb36 steps36_checked
  have hb38 := replayFast_sound hs hx hr hb37 steps37_checked
  have hb39 := replayFast_sound hs hx hr hb38 steps38_checked
  have hb40 := replayFast_sound hs hx hr hb39 steps39_checked
  have hb41 := replayFast_sound hs hx hr hb40 steps40_checked
  have hb42 := replayFast_sound hs hx hr hb41 steps41_checked
  have hb43 := replayFast_sound hs hx hr hb42 steps42_checked
  have hb44 := replayFast_sound hs hx hr hb43 steps43_checked
  have hb45 := replayFast_sound hs hx hr hb44 steps44_checked
  have hb46 := replayFast_sound hs hx hr hb45 steps45_checked
  have hb47 := replayFast_sound hs hx hr hb46 steps46_checked
  have hb48 := replayFast_sound hs hx hr hb47 steps47_checked
  have hb49 := replayFast_sound hs hx hr hb48 steps48_checked
  have hb50 := replayFast_sound hs hx hr hb49 steps49_checked
  have hb51 := replayFast_sound hs hx hr hb50 steps50_checked
  have hb52 := replayFast_sound hs hx hr hb51 steps51_checked
  have hb53 := replayFast_sound hs hx hr hb52 steps52_checked
  have hsub : exported.all (state52.contains) = true := by decide +kernel
  intro e he
  exact hb53 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmpmppStage1
