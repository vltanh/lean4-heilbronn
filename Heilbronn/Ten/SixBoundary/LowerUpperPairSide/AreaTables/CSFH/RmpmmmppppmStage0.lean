module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmppppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppppmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(721/1000)), ((21139/200000),(201211/500000)), ((206651/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((282637/1000000),(33041/40000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((52711/125000),(881851/1000000)), ((119863/1000000),(129503/200000)), ((21133/200000),(172367/250000)), ((264237/1000000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(186547/250000))]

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
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(34209932751/50000000000)⟩, ⟨areaIndex (2,3,5),false,(480781457/500000000)⟩, ⟨areaIndex (2,3,4),false,(141042231/200000000)⟩,
   ⟨areaIndex (1,5,9),false,(48658667033/50000000000)⟩, ⟨areaIndex (1,4,9),false,(436548100527/500000000000)⟩, ⟨areaIndex (1,4,5),false,(33041/40000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(393533677269/500000000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(442486661/500000000)⟩, ⟨areaIndex (0,1,9),false,(91392025667/125000000000)⟩,
   ⟨areaIndex (0,1,4),false,(707839763/1000000000)⟩, ⟨areaIndex (0,1,3),false,(198962623/250000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(282637/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(63818507/200000000)⟩, ⟨areaIndex (0,2,3),true,(80202401449/250000000000)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (34209932751/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (480781457/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (141042231/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (48658667033/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (436548100527/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (33041/40000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (393533677269/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (442486661/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (91392025667/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (707839763/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (198962623/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (282637/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (63818507/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (80202401449/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 9 0 2 4 7

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 2 4 0 1 7 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 4 8 1 2 3 5

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (0,1,7,9)

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .affine (2,4,5,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def terms12 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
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

def terms17 : SignedPoly := [((-1),[(1,3,9),(0,1,9)]), ((1156/625),[(1,3,9)]), ((-1156/625),[(0,3,9)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 9) (b := 3)
        (c := 4) (d := 0) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms18 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation19 : Relation := .fan (0,1,4) 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (0,1,9) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (1,4,5) 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (2,3,4) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (2,4,5) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 2 7 0 1 3 4

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 7 9 0 1 3 4

def clause26 : Clause := [(relation26.index facts true).getD []]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   clause12_holds S hbox hs,
   clause13_holds S hbox hs,
   clause14_holds S hbox hs,
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   clause27_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 27, 23],⟨areaIndex (3,5,7),false,(775563/1000000)⟩⟩, .regular ⟨.polynomial 1,[53, 37, 51, 40, 14],⟨areaIndex (1,2,5),true,(1616/15625)⟩⟩,
   .regular ⟨.polynomial 2,[52, 36, 50, 38, 5],⟨areaIndex (0,1,3),true,(100207/500000)⟩⟩, .regular ⟨.polynomial 3,[55, 32, 49, 42, 13],⟨areaIndex (1,2,4),true,(129917/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[32, 29, 31, 30, 6],⟨areaIndex (2,5,7),true,(64397/500000)⟩⟩, .regular ⟨.polynomial 5,[2, 24, 50, 39, 12],⟨areaIndex (0,3,9),true,(6129/50000)⟩⟩,
   .regular ⟨.polynomial 6,[34, 20, 1, 24, 5],⟨areaIndex (2,5,8),true,(98663/1000000)⟩⟩, .regular ⟨.polynomial 7,[53, 37, 32, 55, 50, 44, 11],⟨areaIndex (0,2,7),true,(3737/40000)⟩⟩,
   .regular ⟨.polynomial 8,[38, 54, 48, 4, 56, 33, 8],⟨areaIndex (0,1,7),true,(19791/200000)⟩⟩, .regular ⟨.polynomial 9,[48, 25, 37, 41, 7, 29, 15],⟨areaIndex (2,4,8),true,(101101/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[1, 50, 40],⟨areaIndex (0,1,9),true,(56991/200000)⟩⟩, .regular ⟨.polynomial 11,[1, 4, 27],⟨areaIndex (2,4,5),true,(73191/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(73191/250000)⟩, ⟨areaIndex (0,1,9),true,(56991/200000)⟩, ⟨areaIndex (2,4,8),true,(101101/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(19791/200000)⟩, ⟨areaIndex (0,2,7),true,(3737/40000)⟩, ⟨areaIndex (2,5,8),true,(98663/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(6129/50000)⟩, ⟨areaIndex (2,5,7),true,(64397/500000)⟩, ⟨areaIndex (1,2,4),true,(129917/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(100207/500000)⟩, ⟨areaIndex (1,2,5),true,(1616/15625)⟩, ⟨areaIndex (3,5,7),false,(775563/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[57],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩, .regular ⟨.polynomial 13,[64],⟨areaIndex (1,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 14,[38],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 15,[54],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 16,[37],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 16,[45],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[30, 50, 60, 67, 65, 57, 47],⟨areaIndex (2,3,8),true,(284493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[31, 51, 61, 68, 13, 53, 38],⟨areaIndex (3,8,9),true,(30331/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[29, 42, 60, 12, 65, 49, 39],⟨areaIndex (3,4,7),true,(2857/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[30, 43, 61, 13, 65, 2, 1],⟨areaIndex (3,7,8),true,(61237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[30, 49, 57, 60, 54, 12, 42],⟨areaIndex (4,7,8),true,(18817/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[28, 39, 54, 55, 62, 52, 51],⟨areaIndex (2,3,8),true,(325723/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(325723/1000000)⟩, ⟨areaIndex (4,7,8),true,(18817/200000)⟩, ⟨areaIndex (3,7,8),true,(61237/500000)⟩,
   ⟨areaIndex (3,4,7),true,(2857/20000)⟩, ⟨areaIndex (3,8,9),true,(30331/250000)⟩, ⟨areaIndex (2,3,8),true,(284493/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (1,3,4),false,(721/1000)⟩, ⟨areaIndex (0,1,3),false,(721/1000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[29, 40, 55, 56, 62, 49, 19],⟨areaIndex (2,7,8),true,(97029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[27, 4, 50, 52, 9, 61, 58],⟨areaIndex (1,5,7),true,(322131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[28, 5, 51, 53, 54, 14],⟨areaIndex (2,5,7),true,(130129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[29, 6, 52, 54, 10, 48],⟨areaIndex (3,5,7),false,(327757/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[30, 7, 53, 55, 13, 10],⟨areaIndex (4,5,7),false,(57119/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[29, 44, 51, 54, 81, 80, 18],⟨areaIndex (0,1,7),true,(144373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 44, 8, 48, 66, 4],⟨areaIndex (1,5,8),true,(26337/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 45, 9, 49, 59, 4],⟨areaIndex (2,5,8),true,(116921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 46, 9, 48, 83, 82, 2],⟨areaIndex (0,1,8),true,(2057/15625)⟩⟩, .support 17 ⟨areaIndex (1,3,9), areaIndex (0,1,9), areaIndex (0,3,9), (1156/625)⟩ [67, 44] ⟨areaIndex (0,3,9),true,(21089/125000)⟩,
   .regular ⟨.polynomial 18,[9, 48],⟨areaIndex (2,3,5),true,(696879/1000000)⟩⟩, .regular ⟨.polynomial 19,[2, 77, 67],⟨areaIndex (0,1,4),true,(19853/62500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(19853/62500)⟩, ⟨areaIndex (2,3,5),true,(696879/1000000)⟩, ⟨areaIndex (0,3,9),true,(21089/125000)⟩,
   ⟨areaIndex (0,1,8),true,(2057/15625)⟩, ⟨areaIndex (2,5,8),true,(116921/1000000)⟩, ⟨areaIndex (1,5,8),true,(26337/200000)⟩,
   ⟨areaIndex (0,1,7),true,(144373/1000000)⟩, ⟨areaIndex (4,5,7),false,(57119/100000)⟩, ⟨areaIndex (3,5,7),false,(327757/500000)⟩,
   ⟨areaIndex (2,5,7),true,(130129/1000000)⟩, ⟨areaIndex (1,5,7),true,(322131/1000000)⟩, ⟨areaIndex (2,7,8),true,(97029/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 20,[6, 76, 66],⟨areaIndex (0,1,9),true,(330373/1000000)⟩⟩, .regular ⟨.polynomial 21,[69, 6, 53],⟨areaIndex (1,4,5),true,(63537/200000)⟩⟩,
   .regular ⟨.polynomial 22,[65, 63, 17],⟨areaIndex (2,3,4),true,(6577/20000)⟩⟩, .regular ⟨.polynomial 23,[29, 7, 55],⟨areaIndex (2,4,5),true,(155511/500000)⟩⟩,
   .regular ⟨.polynomial 2,[90, 74, 3, 76, 43],⟨areaIndex (0,1,3),true,(232407/1000000)⟩⟩, .regular ⟨.polynomial 4,[6, 66, 68, 1, 43],⟨areaIndex (2,5,7),true,(132917/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[81, 63, 78, 3, 25],⟨areaIndex (1,3,4),true,(124173/500000)⟩⟩, .regular ⟨.polynomial 6,[8, 57, 1, 61, 15],⟨areaIndex (2,5,8),true,(4709/40000)⟩⟩,
   .regular ⟨.polynomial 25,[3, 69, 89, 82, 8, 71, 30],⟨areaIndex (0,2,7),true,(106937/1000000)⟩⟩, .regular ⟨.polynomial 9,[84, 61, 10, 77, 29, 65, 51],⟨areaIndex (2,4,8),true,(58931/500000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 86, 91, 76, 10, 63, 33],⟨areaIndex (4,7,9),true,(108993/1000000)⟩⟩, .regular ⟨.polynomial 11,[1, 3, 63],⟨areaIndex (2,4,5),true,(328587/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(328587/1000000)⟩, ⟨areaIndex (4,7,9),true,(108993/1000000)⟩, ⟨areaIndex (2,4,8),true,(58931/500000)⟩,
   ⟨areaIndex (0,2,7),true,(106937/1000000)⟩, ⟨areaIndex (2,5,8),true,(4709/40000)⟩, ⟨areaIndex (1,3,4),true,(124173/500000)⟩,
   ⟨areaIndex (2,5,7),true,(132917/1000000)⟩, ⟨areaIndex (0,1,3),true,(232407/1000000)⟩, ⟨areaIndex (2,4,5),true,(155511/500000)⟩,
   ⟨areaIndex (2,3,4),true,(6577/20000)⟩, ⟨areaIndex (1,4,5),true,(63537/200000)⟩, ⟨areaIndex (0,1,9),true,(330373/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 13,[12],⟨areaIndex (1,3,4),false,(42647/62500)⟩⟩, .regular ⟨.polynomial 14,[1],⟨areaIndex (2,4,9),false,(671413/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[15],⟨areaIndex (3,4,5),false,(303121/1000000)⟩⟩, .regular ⟨.polynomial 27,[12],⟨areaIndex (2,4,5),false,(13423/20000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (2,3,4),false,(671413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[65, 85, 95, 20, 19, 87, 72],⟨areaIndex (3,8,9),true,(25477/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[63, 76, 94, 9, 99, 15, 73],⟨areaIndex (3,4,7),true,(14953/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[64, 77, 95, 10, 99, 31, 1],⟨areaIndex (3,7,8),true,(32371/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[64, 83, 91, 94, 88, 10, 76],⟨areaIndex (4,7,8),true,(96331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[62, 73, 26, 89, 96, 18, 22],⟨areaIndex (2,3,8),true,(166997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[63, 74, 27, 90, 96, 83, 16],⟨areaIndex (2,7,8),true,(48747/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[6, 4, 84, 86, 43, 95, 21],⟨areaIndex (1,5,7),true,(16483/50000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(16483/50000)⟩, ⟨areaIndex (2,7,8),true,(48747/500000)⟩, ⟨areaIndex (2,3,8),true,(166997/500000)⟩,
   ⟨areaIndex (4,7,8),true,(96331/1000000)⟩, ⟨areaIndex (3,7,8),true,(32371/250000)⟩, ⟨areaIndex (3,4,7),true,(14953/100000)⟩,
   ⟨areaIndex (3,8,9),true,(25477/200000)⟩, ⟨areaIndex (2,3,4),false,(671413/1000000)⟩, ⟨areaIndex (2,4,5),false,(13423/20000)⟩,
   ⟨areaIndex (3,4,5),false,(303121/1000000)⟩, ⟨areaIndex (2,4,9),false,(671413/1000000)⟩, ⟨areaIndex (1,3,4),false,(42647/62500)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 5, 85, 87, 25, 12],⟨areaIndex (2,5,7),true,(142041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 6, 86, 88, 44, 82],⟨areaIndex (3,5,7),false,(128571/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 7, 87, 89, 10, 11],⟨areaIndex (4,5,7),false,(52721/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[13, 16, 85, 88, 115, 27, 26],⟨areaIndex (0,1,7),true,(39249/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 78, 8, 82, 100, 4],⟨areaIndex (1,5,8),true,(16921/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 79, 9, 83, 30, 4],⟨areaIndex (2,5,8),true,(30341/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 80, 9, 82, 30, 116, 2],⟨areaIndex (0,1,8),true,(35979/250000)⟩⟩, .regular ⟨.polynomial 18,[8, 81],⟨areaIndex (2,3,5),true,(10896/15625)⟩⟩,
   .regular ⟨.polynomial 19,[1, 110, 100],⟨areaIndex (0,1,4),true,(82479/250000)⟩⟩, .regular ⟨.polynomial 20,[5, 109, 99],⟨areaIndex (0,1,9),true,(85749/250000)⟩⟩,
   .regular ⟨.polynomial 21,[102, 5, 86],⟨areaIndex (1,4,5),true,(40171/125000)⟩⟩, .regular ⟨.polynomial 22,[98, 96, 16],⟨areaIndex (2,3,4),true,(33553/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(33553/100000)⟩, ⟨areaIndex (1,4,5),true,(40171/125000)⟩, ⟨areaIndex (0,1,9),true,(85749/250000)⟩,
   ⟨areaIndex (0,1,4),true,(82479/250000)⟩, ⟨areaIndex (2,3,5),true,(10896/15625)⟩, ⟨areaIndex (0,1,8),true,(35979/250000)⟩,
   ⟨areaIndex (2,5,8),true,(30341/250000)⟩, ⟨areaIndex (1,5,8),true,(16921/125000)⟩, ⟨areaIndex (0,1,7),true,(39249/250000)⟩,
   ⟨areaIndex (4,5,7),false,(52721/100000)⟩, ⟨areaIndex (3,5,7),false,(128571/200000)⟩, ⟨areaIndex (2,5,7),true,(142041/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 23,[26, 6, 88],⟨areaIndex (2,4,5),true,(166113/500000)⟩⟩, .regular ⟨.polynomial 2,[123, 107, 3, 109, 76],⟨areaIndex (0,1,3),true,(240269/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 99, 101, 1, 21],⟨areaIndex (2,5,7),true,(142609/1000000)⟩⟩, .regular ⟨.polynomial 24,[114, 96, 111, 3, 58],⟨areaIndex (1,3,4),true,(252809/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[8, 90, 1, 94, 14],⟨areaIndex (2,5,8),true,(121513/1000000)⟩⟩, .regular ⟨.polynomial 25,[3, 102, 122, 115, 8, 104, 28],⟨areaIndex (0,2,7),true,(57869/500000)⟩⟩,
   .regular ⟨.polynomial 9,[117, 94, 10, 110, 62, 98, 84],⟨areaIndex (2,4,8),true,(23581/200000)⟩⟩, .regular ⟨.polynomial 26,[3, 119, 124, 109, 10, 96, 66],⟨areaIndex (4,7,9),true,(111151/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[1, 3, 96],⟨areaIndex (2,4,5),true,(166209/500000)⟩⟩, .regular ⟨.polynomial 13,[12],⟨areaIndex (1,3,4),false,(167521/250000)⟩⟩,
   .regular ⟨.polynomial 14,[1],⟨areaIndex (2,4,9),false,(333791/500000)⟩⟩, .regular ⟨.polynomial 16,[15],⟨areaIndex (3,4,5),false,(4729/15625)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(4729/15625)⟩, ⟨areaIndex (2,4,9),false,(333791/500000)⟩, ⟨areaIndex (1,3,4),false,(167521/250000)⟩,
   ⟨areaIndex (2,4,5),true,(166209/500000)⟩, ⟨areaIndex (4,7,9),true,(111151/1000000)⟩, ⟨areaIndex (2,4,8),true,(23581/200000)⟩,
   ⟨areaIndex (0,2,7),true,(57869/500000)⟩, ⟨areaIndex (2,5,8),true,(121513/1000000)⟩, ⟨areaIndex (1,3,4),true,(252809/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(142609/1000000)⟩, ⟨areaIndex (0,1,3),true,(240269/1000000)⟩, ⟨areaIndex (2,4,5),true,(166113/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 27,[12],⟨areaIndex (2,4,5),false,(66447/100000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (2,3,4),false,(333791/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[95, 108, 126, 8, 131, 14, 105],⟨areaIndex (3,4,7),true,(6017/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[96, 109, 127, 9, 131, 29, 33],⟨areaIndex (3,7,8),true,(32757/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[96, 115, 123, 126, 120, 9, 108],⟨areaIndex (4,7,8),true,(96337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[94, 105, 24, 121, 128, 17, 21],⟨areaIndex (2,3,8),true,(83841/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[95, 106, 25, 122, 128, 115, 15],⟨areaIndex (2,7,8),true,(19717/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 4, 116, 118, 75, 127, 20],⟨areaIndex (1,5,7),true,(10327/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 5, 117, 119, 24, 11],⟨areaIndex (2,5,7),true,(71727/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 6, 118, 120, 76, 114],⟨areaIndex (3,5,7),false,(641339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 7, 119, 121, 9, 10],⟨areaIndex (4,5,7),false,(1043/2000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[12, 15, 117, 120, 147, 26, 25],⟨areaIndex (0,1,7),true,(160831/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(160831/1000000)⟩, ⟨areaIndex (4,5,7),false,(1043/2000)⟩, ⟨areaIndex (3,5,7),false,(641339/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(71727/500000)⟩, ⟨areaIndex (1,5,7),true,(10327/31250)⟩, ⟨areaIndex (2,7,8),true,(19717/200000)⟩,
   ⟨areaIndex (2,3,8),true,(83841/250000)⟩, ⟨areaIndex (4,7,8),true,(96337/1000000)⟩, ⟨areaIndex (3,7,8),true,(32757/250000)⟩,
   ⟨areaIndex (3,4,7),true,(6017/40000)⟩, ⟨areaIndex (2,3,4),false,(333791/500000)⟩, ⟨areaIndex (2,4,5),false,(66447/100000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 110, 8, 114, 132, 4],⟨areaIndex (1,5,8),true,(33951/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 111, 9, 115, 29, 4],⟨areaIndex (2,5,8),true,(121923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 112, 9, 114, 29, 148, 2],⟨areaIndex (0,1,8),true,(73673/500000)⟩⟩, .regular ⟨.polynomial 18,[8, 113],⟨areaIndex (2,3,5),true,(139687/200000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 142, 132],⟨areaIndex (0,1,4),true,(166673/500000)⟩⟩, .regular ⟨.polynomial 20,[5, 141, 131],⟨areaIndex (0,1,9),true,(346831/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[134, 5, 118],⟨areaIndex (1,4,5),true,(80451/250000)⟩⟩, .regular ⟨.polynomial 22,[130, 128, 16],⟨areaIndex (2,3,4),true,(13457/40000)⟩⟩,
   .regular ⟨.polynomial 23,[25, 6, 120],⟨areaIndex (2,4,5),true,(83207/250000)⟩⟩, .regular ⟨.polynomial 2,[155, 139, 3, 141, 108],⟨areaIndex (0,1,3),true,(242657/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 131, 133, 1, 20],⟨areaIndex (2,5,7),true,(143663/1000000)⟩⟩, .regular ⟨.polynomial 24,[146, 128, 143, 3, 90],⟨areaIndex (1,3,4),true,(7919/31250)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(7919/31250)⟩, ⟨areaIndex (2,5,7),true,(143663/1000000)⟩, ⟨areaIndex (0,1,3),true,(242657/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(83207/250000)⟩, ⟨areaIndex (2,3,4),true,(13457/40000)⟩, ⟨areaIndex (1,4,5),true,(80451/250000)⟩,
   ⟨areaIndex (0,1,9),true,(346831/1000000)⟩, ⟨areaIndex (0,1,4),true,(166673/500000)⟩, ⟨areaIndex (2,3,5),true,(139687/200000)⟩,
   ⟨areaIndex (0,1,8),true,(73673/500000)⟩, ⟨areaIndex (2,5,8),true,(121923/1000000)⟩, ⟨areaIndex (1,5,8),true,(33951/250000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 6,[8, 122, 1, 126, 14],⟨areaIndex (2,5,8),true,(122111/1000000)⟩⟩, .regular ⟨.polynomial 25,[3, 134, 154, 147, 8, 136, 27],⟨areaIndex (0,2,7),true,(14833/125000)⟩⟩,
   .regular ⟨.polynomial 9,[149, 126, 10, 142, 94, 130, 116],⟨areaIndex (2,4,8),true,(14751/125000)⟩⟩, .regular ⟨.polynomial 26,[3, 151, 156, 141, 10, 128, 98],⟨areaIndex (4,7,9),true,(111671/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[1, 3, 128],⟨areaIndex (2,4,5),true,(333119/1000000)⟩⟩, .regular ⟨.polynomial 13,[12],⟨areaIndex (1,3,4),false,(333327/500000)⟩⟩,
   .regular ⟨.polynomial 14,[1],⟨areaIndex (2,4,9),false,(666881/1000000)⟩⟩, .regular ⟨.polynomial 16,[15],⟨areaIndex (3,4,5),false,(60313/200000)⟩⟩,
   .regular ⟨.polynomial 27,[12],⟨areaIndex (2,4,5),false,(26543/40000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (2,3,4),false,(666881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[127, 140, 158, 8, 163, 14, 137],⟨areaIndex (3,4,7),true,(30109/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[128, 141, 159, 9, 163, 29, 65],⟨areaIndex (3,7,8),true,(131357/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(131357/1000000)⟩, ⟨areaIndex (3,4,7),true,(30109/200000)⟩, ⟨areaIndex (2,3,4),false,(666881/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(26543/40000)⟩, ⟨areaIndex (3,4,5),false,(60313/200000)⟩, ⟨areaIndex (2,4,9),false,(666881/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(333327/500000)⟩, ⟨areaIndex (2,4,5),true,(333119/1000000)⟩, ⟨areaIndex (4,7,9),true,(111671/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(14751/125000)⟩, ⟨areaIndex (0,2,7),true,(14833/125000)⟩, ⟨areaIndex (2,5,8),true,(122111/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[128, 147, 155, 158, 152, 9, 140],⟨areaIndex (4,7,8),true,(96351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[126, 137, 24, 153, 160, 17, 21],⟨areaIndex (2,3,8),true,(20979/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[127, 138, 25, 154, 160, 147, 15],⟨areaIndex (2,7,8),true,(6169/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 4, 148, 150, 107, 159, 20],⟨areaIndex (1,5,7),true,(330579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 5, 149, 151, 24, 11],⟨areaIndex (2,5,7),true,(28771/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 6, 150, 152, 108, 146],⟨areaIndex (3,5,7),false,(32053/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 7, 151, 153, 9, 10],⟨areaIndex (4,5,7),false,(65069/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[12, 15, 149, 152, 179, 26, 25],⟨areaIndex (0,1,7),true,(32383/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 142, 8, 146, 164, 4],⟨areaIndex (1,5,8),true,(3397/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 143, 9, 147, 29, 4],⟨areaIndex (2,5,8),true,(7637/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 144, 9, 146, 29, 180, 2],⟨areaIndex (0,1,8),true,(148251/1000000)⟩⟩, .regular ⟨.polynomial 18,[8, 145],⟨areaIndex (2,3,5),true,(349277/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(349277/500000)⟩, ⟨areaIndex (0,1,8),true,(148251/1000000)⟩, ⟨areaIndex (2,5,8),true,(7637/62500)⟩,
   ⟨areaIndex (1,5,8),true,(3397/25000)⟩, ⟨areaIndex (0,1,7),true,(32383/200000)⟩, ⟨areaIndex (4,5,7),false,(65069/125000)⟩,
   ⟨areaIndex (3,5,7),false,(32053/50000)⟩, ⟨areaIndex (2,5,7),true,(28771/200000)⟩, ⟨areaIndex (1,5,7),true,(330579/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(6169/62500)⟩, ⟨areaIndex (2,3,8),true,(20979/62500)⟩, ⟨areaIndex (4,7,8),true,(96351/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 19,[1, 174, 164],⟨areaIndex (0,1,4),true,(334251/1000000)⟩⟩, .regular ⟨.polynomial 20,[5, 173, 163],⟨areaIndex (0,1,9),true,(69583/200000)⟩⟩,
   .regular ⟨.polynomial 21,[166, 5, 150],⟨areaIndex (1,4,5),true,(8047/25000)⟩⟩, .regular ⟨.polynomial 22,[162, 160, 16],⟨areaIndex (2,3,4),true,(67309/200000)⟩⟩,
   .regular ⟨.polynomial 23,[25, 6, 152],⟨areaIndex (2,4,5),true,(833/2500)⟩⟩, .regular ⟨.polynomial 2,[187, 171, 3, 173, 140],⟨areaIndex (0,1,3),true,(60833/250000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 163, 165, 1, 20],⟨areaIndex (2,5,7),true,(143883/1000000)⟩⟩, .regular ⟨.polynomial 24,[178, 160, 175, 3, 122],⟨areaIndex (1,3,4),true,(15843/62500)⟩⟩,
   .regular ⟨.polynomial 6,[8, 154, 1, 158, 14],⟨areaIndex (2,5,8),true,(61107/500000)⟩⟩, .regular ⟨.polynomial 25,[3, 166, 186, 179, 8, 168, 27],⟨areaIndex (0,2,7),true,(23899/200000)⟩⟩,
   .regular ⟨.polynomial 9,[181, 158, 10, 174, 126, 162, 148],⟨areaIndex (2,4,8),true,(118019/1000000)⟩⟩, .regular ⟨.polynomial 26,[3, 183, 188, 173, 10, 160, 130],⟨areaIndex (4,7,9),true,(55899/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(55899/500000)⟩, ⟨areaIndex (2,4,8),true,(118019/1000000)⟩, ⟨areaIndex (0,2,7),true,(23899/200000)⟩,
   ⟨areaIndex (2,5,8),true,(61107/500000)⟩, ⟨areaIndex (1,3,4),true,(15843/62500)⟩, ⟨areaIndex (2,5,7),true,(143883/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(60833/250000)⟩, ⟨areaIndex (2,4,5),true,(833/2500)⟩, ⟨areaIndex (2,3,4),true,(67309/200000)⟩,
   ⟨areaIndex (1,4,5),true,(8047/25000)⟩, ⟨areaIndex (0,1,9),true,(69583/200000)⟩, ⟨areaIndex (0,1,4),true,(334251/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 11,[1, 3, 160],⟨areaIndex (2,4,5),true,(333233/1000000)⟩⟩, .regular ⟨.polynomial 13,[12],⟨areaIndex (1,3,4),false,(665749/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[1],⟨areaIndex (2,4,9),false,(666767/1000000)⟩⟩, .regular ⟨.polynomial 16,[15],⟨areaIndex (3,4,5),false,(150723/500000)⟩⟩,
   .regular ⟨.polynomial 27,[12],⟨areaIndex (2,4,5),false,(132691/200000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (2,3,4),false,(666767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[159, 172, 190, 8, 195, 14, 169],⟨areaIndex (3,4,7),true,(150561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[160, 173, 191, 9, 195, 29, 97],⟨areaIndex (3,7,8),true,(65719/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[160, 179, 187, 190, 184, 9, 172],⟨areaIndex (4,7,8),true,(3011/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[158, 169, 24, 185, 192, 17, 21],⟨areaIndex (2,3,8),true,(167851/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[159, 170, 25, 186, 192, 179, 15],⟨areaIndex (2,7,8),true,(12341/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 4, 180, 182, 139, 191, 20],⟨areaIndex (1,5,7),true,(330599/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(330599/1000000)⟩, ⟨areaIndex (2,7,8),true,(12341/125000)⟩, ⟨areaIndex (2,3,8),true,(167851/500000)⟩,
   ⟨areaIndex (4,7,8),true,(3011/31250)⟩, ⟨areaIndex (3,7,8),true,(65719/500000)⟩, ⟨areaIndex (3,4,7),true,(150561/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(666767/1000000)⟩, ⟨areaIndex (2,4,5),false,(132691/200000)⟩, ⟨areaIndex (3,4,5),false,(150723/500000)⟩,
   ⟨areaIndex (2,4,9),false,(666767/1000000)⟩, ⟨areaIndex (1,3,4),false,(665749/1000000)⟩, ⟨areaIndex (2,4,5),true,(333233/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 5, 181, 183, 24, 11],⟨areaIndex (2,5,7),true,(17989/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 6, 182, 184, 140, 178],⟨areaIndex (3,5,7),false,(320507/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 7, 183, 185, 9, 10],⟨areaIndex (4,5,7),false,(20817/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[12, 15, 181, 184, 211, 26, 25],⟨areaIndex (0,1,7),true,(40551/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 174, 8, 178, 196, 4],⟨areaIndex (1,5,8),true,(135893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 175, 9, 179, 29, 4],⟨areaIndex (2,5,8),true,(122227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 176, 9, 178, 29, 212, 2],⟨areaIndex (0,1,8),true,(74239/500000)⟩⟩, .regular ⟨.polynomial 18,[8, 177],⟨areaIndex (2,3,5),true,(349289/500000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 206, 196],⟨areaIndex (0,1,4),true,(167239/500000)⟩⟩, .regular ⟨.polynomial 20,[5, 205, 195],⟨areaIndex (0,1,9),true,(87051/250000)⟩⟩,
   .regular ⟨.polynomial 22,[193, 191, 15],⟨areaIndex (2,3,4),true,(336561/1000000)⟩⟩, .regular ⟨.polynomial 23,[24, 5, 183],⟨areaIndex (2,4,5),true,(166623/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(166623/500000)⟩, ⟨areaIndex (2,3,4),true,(336561/1000000)⟩, ⟨areaIndex (0,1,9),true,(87051/250000)⟩,
   ⟨areaIndex (0,1,4),true,(167239/500000)⟩, ⟨areaIndex (2,3,5),true,(349289/500000)⟩, ⟨areaIndex (0,1,8),true,(74239/500000)⟩,
   ⟨areaIndex (2,5,8),true,(122227/1000000)⟩, ⟨areaIndex (1,5,8),true,(135893/1000000)⟩, ⟨areaIndex (0,1,7),true,(40551/250000)⟩,
   ⟨areaIndex (4,5,7),false,(20817/40000)⟩, ⟨areaIndex (3,5,7),false,(320507/500000)⟩, ⟨areaIndex (2,5,7),true,(17989/125000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 2,[218, 202, 2, 204, 171],⟨areaIndex (0,1,3),true,(30439/125000)⟩⟩, .regular ⟨.polynomial 4,[5, 194, 196, 1, 19],⟨areaIndex (2,5,7),true,(143917/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[209, 191, 206, 3, 153],⟨areaIndex (1,3,4),true,(126749/500000)⟩⟩, .regular ⟨.polynomial 6,[7, 185, 1, 189, 13],⟨areaIndex (2,5,8),true,(122231/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[3, 197, 217, 210, 7, 199, 26],⟨areaIndex (0,2,7),true,(59857/500000)⟩⟩, .regular ⟨.polynomial 9,[212, 189, 9, 205, 157, 193, 179],⟨areaIndex (2,4,8),true,(118021/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 214, 219, 204, 9, 191, 161],⟨areaIndex (4,7,9),true,(111829/1000000)⟩⟩, .regular ⟨.polynomial 11,[1, 3, 191],⟨areaIndex (2,4,5),true,(83313/250000)⟩⟩,
   .regular ⟨.polynomial 14,[0],⟨areaIndex (2,4,9),false,(166687/250000)⟩⟩, .regular ⟨.polynomial 16,[13],⟨areaIndex (3,4,5),false,(150711/500000)⟩⟩,
   .regular ⟨.polynomial 27,[11],⟨areaIndex (2,4,5),false,(663439/1000000)⟩⟩, .regular ⟨.polynomial 27,[3],⟨areaIndex (2,3,4),false,(166687/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(166687/250000)⟩, ⟨areaIndex (2,4,5),false,(663439/1000000)⟩, ⟨areaIndex (3,4,5),false,(150711/500000)⟩,
   ⟨areaIndex (2,4,9),false,(166687/250000)⟩, ⟨areaIndex (2,4,5),true,(83313/250000)⟩, ⟨areaIndex (4,7,9),true,(111829/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(118021/1000000)⟩, ⟨areaIndex (0,2,7),true,(59857/500000)⟩, ⟨areaIndex (2,5,8),true,(122231/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(126749/500000)⟩, ⟨areaIndex (2,5,7),true,(143917/1000000)⟩, ⟨areaIndex (0,1,3),true,(30439/125000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[189, 202, 220, 7, 225, 13, 199],⟨areaIndex (3,4,7),true,(150563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[190, 203, 221, 8, 225, 27, 127],⟨areaIndex (3,7,8),true,(65727/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[187, 198, 21, 214, 220, 207, 12],⟨areaIndex (2,7,8),true,(24683/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[3, 2, 208, 210, 19, 7],⟨areaIndex (2,5,7),true,(71961/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[4, 3, 209, 211, 167, 205],⟨areaIndex (3,5,7),false,(320503/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[5, 4, 210, 212, 6, 7],⟨areaIndex (4,5,7),false,(260203/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[9, 11, 208, 211, 238, 21, 20],⟨areaIndex (0,1,7),true,(81139/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 201, 5, 205, 23, 3],⟨areaIndex (2,5,8),true,(122233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[2, 202, 35, 204, 23, 238, 1],⟨areaIndex (0,1,8),true,(74267/500000)⟩⟩, .regular ⟨.polynomial 18,[6, 203],⟨areaIndex (2,3,5),true,(349291/500000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 232, 222],⟨areaIndex (0,1,4),true,(167267/500000)⟩⟩, .regular ⟨.polynomial 20,[4, 231, 221],⟨areaIndex (0,1,9),true,(174139/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(174139/500000)⟩, ⟨areaIndex (0,1,4),true,(167267/500000)⟩, ⟨areaIndex (2,3,5),true,(349291/500000)⟩,
   ⟨areaIndex (0,1,8),true,(74267/500000)⟩, ⟨areaIndex (2,5,8),true,(122233/1000000)⟩, ⟨areaIndex (0,1,7),true,(81139/500000)⟩,
   ⟨areaIndex (4,5,7),false,(260203/500000)⟩, ⟨areaIndex (3,5,7),false,(320503/500000)⟩, ⟨areaIndex (2,5,7),true,(71961/500000)⟩,
   ⟨areaIndex (2,7,8),true,(24683/250000)⟩, ⟨areaIndex (3,7,8),true,(65727/500000)⟩, ⟨areaIndex (3,4,7),true,(150563/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 22,[219, 217, 11],⟨areaIndex (2,3,4),true,(336563/1000000)⟩⟩, .regular ⟨.polynomial 23,[19, 5, 209],⟨areaIndex (2,4,5),true,(166627/500000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 219, 221, 0, 14],⟨areaIndex (2,5,7),true,(143923/1000000)⟩⟩, .regular ⟨.polynomial 24,[234, 216, 231, 2, 178],⟨areaIndex (1,3,4),true,(507/2000)⟩⟩,
   .regular ⟨.polynomial 6,[6, 210, 1, 214, 11],⟨areaIndex (2,5,8),true,(61117/500000)⟩⟩, .regular ⟨.polynomial 9,[236, 213, 7, 229, 181, 217, 203],⟨areaIndex (2,4,8),true,(59011/500000)⟩⟩,
   .regular ⟨.polynomial 26,[2, 238, 243, 228, 7, 215, 185],⟨areaIndex (4,7,9),true,(27959/250000)⟩⟩, .regular ⟨.polynomial 11,[1, 2, 215],⟨areaIndex (2,4,5),true,(41657/125000)⟩⟩,
   .regular ⟨.polynomial 14,[0],⟨areaIndex (2,4,9),false,(83343/125000)⟩⟩, .regular ⟨.polynomial 16,[11],⟨areaIndex (3,4,5),false,(150709/500000)⟩⟩,
   .regular ⟨.polynomial 27,[9],⟨areaIndex (2,4,5),false,(663437/1000000)⟩⟩, .regular ⟨.polynomial 27,[3],⟨areaIndex (2,3,4),false,(83343/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(83343/125000)⟩, ⟨areaIndex (2,4,5),false,(663437/1000000)⟩, ⟨areaIndex (3,4,5),false,(150709/500000)⟩,
   ⟨areaIndex (2,4,9),false,(83343/125000)⟩, ⟨areaIndex (2,4,5),true,(41657/125000)⟩, ⟨areaIndex (4,7,9),true,(27959/250000)⟩,
   ⟨areaIndex (2,4,8),true,(59011/500000)⟩, ⟨areaIndex (2,5,8),true,(61117/500000)⟩, ⟨areaIndex (1,3,4),true,(507/2000)⟩,
   ⟨areaIndex (2,5,7),true,(143923/1000000)⟩, ⟨areaIndex (2,4,5),true,(166627/500000)⟩, ⟨areaIndex (2,3,4),true,(336563/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[212, 231, 239, 242, 236, 6, 224],⟨areaIndex (4,7,8),true,(96353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[1, 24, 230, 232, 2, 3],⟨areaIndex (4,5,7),false,(520403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[5, 7, 228, 231, 258, 15, 14],⟨areaIndex (0,1,7),true,(162297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[1, 221, 2, 223, 16, 257, 0],⟨areaIndex (0,1,8),true,(148547/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[0, 250, 240],⟨areaIndex (0,1,4),true,(334547/1000000)⟩⟩, .regular ⟨.polynomial 20,[2, 249, 239],⟨areaIndex (0,1,9),true,(348297/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 250, 255, 240, 1, 227, 197],⟨areaIndex (4,7,9),true,(55919/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[10, 0, 233, 236, 263, 2, 1],⟨areaIndex (0,1,7),true,(162301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[6, 226, 7, 228, 3, 262, 0],⟨areaIndex (0,1,8),true,(2971/20000)⟩⟩, .regular ⟨.polynomial 19,[0, 255, 245],⟨areaIndex (0,1,4),true,(6691/20000)⟩⟩,
   .regular ⟨.polynomial 20,[2, 254, 244],⟨areaIndex (0,1,9),true,(348301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[14, 4, 237, 240, 267, 1, 0],⟨areaIndex (0,1,7),true,(81151/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(81151/500000)⟩, ⟨areaIndex (0,1,9),true,(348301/1000000)⟩, ⟨areaIndex (0,1,4),true,(6691/20000)⟩,
   ⟨areaIndex (0,1,8),true,(2971/20000)⟩, ⟨areaIndex (0,1,7),true,(162301/1000000)⟩, ⟨areaIndex (4,7,9),true,(55919/500000)⟩,
   ⟨areaIndex (0,1,9),true,(348297/1000000)⟩, ⟨areaIndex (0,1,4),true,(334547/1000000)⟩, ⟨areaIndex (0,1,8),true,(148547/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(162297/1000000)⟩, ⟨areaIndex (4,5,7),false,(520403/1000000)⟩, ⟨areaIndex (4,7,8),true,(96353/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[10, 230, 11, 232, 2, 266, 0],⟨areaIndex (0,1,8),true,(148551/1000000)⟩⟩, .regular ⟨.polynomial 19,[0, 259, 249],⟨areaIndex (0,1,4),true,(334551/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[2, 258, 248],⟨areaIndex (0,1,9),true,(174151/500000)⟩⟩, .regular ⟨.polynomial 13,[1],⟨areaIndex (1,3,4),false,(665449/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(665449/1000000)⟩, ⟨areaIndex (0,1,9),true,(174151/500000)⟩, ⟨areaIndex (0,1,4),true,(334551/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(148551/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(174151/500000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(21089/125000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),false,(665449/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(336563/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state18.contains) = true := by decide +kernel
  intro e he
  exact hb19 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppppmStage0
