module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmppppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpppppStage0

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
   Bracket.fact (1,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(111887374097/125000000000)⟩, ⟨areaIndex (2,4,5),false,(13248579677/15625000000)⟩, ⟨areaIndex (2,3,5),false,(480781457/500000000)⟩,
   ⟨areaIndex (2,3,4),false,(141042231/200000000)⟩, ⟨areaIndex (1,4,5),false,(33041/40000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,9),false,(72369229727/125000000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,4),false,(371359727937/500000000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,1,4),false,(707839763/1000000000)⟩, ⟨areaIndex (0,1,3),false,(198962623/250000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(282637/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(213370079/1000000000)⟩, ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(80202401449/250000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (111887374097/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (13248579677/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (72369229727/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (371359727937/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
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
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (282637/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (213370079/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (80202401449/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 1 5 2 3 4 7

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 1 7 2 3 5 9

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 8 2 3 4 5

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 3 4 1 2 7 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 4 8 1 2 3 5

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (1,2,3,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (2,3,4,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (2,4,5,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,5,7,9)

def clause13 : Clause := [(relation13.index facts true).getD []]

def terms14 : SignedPoly := [((1),[(4,5,7),(5,7,9)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(4,5,9)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 4) (c := 3) (d := 9) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def relation20 : Relation := .fan (1,4,5) 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (2,3,4) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (2,4,5) 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (3,5,7) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (4,5,7) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 2 5 1 3 7 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def terms29 : SignedPoly := [((1),[(0,1,4),(0,3,4)]), ((-1156/625),[(0,1,4)]), ((1156/625),[(0,1,3)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 3) (e := 4) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation30 : Relation := .six 5 7 0 1 4 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (0,1,4,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def terms32 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33]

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
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   clause32_holds S hbox hs,
   clause33_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 28, 24],⟨areaIndex (3,5,7),false,(775563/1000000)⟩⟩, .regular ⟨.polynomial 1,[55, 36, 52, 41, 12],⟨areaIndex (1,2,5),true,(1616/15625)⟩⟩,
   .regular ⟨.polynomial 2,[31, 27, 30, 28, 5],⟨areaIndex (2,5,7),true,(64397/500000)⟩⟩, .regular ⟨.polynomial 3,[32, 22, 30, 25, 6],⟨areaIndex (3,5,9),true,(20757/200000)⟩⟩,
   .regular ⟨.polynomial 4,[33, 16, 1, 22, 3],⟨areaIndex (2,5,8),true,(98663/1000000)⟩⟩, .regular ⟨.polynomial 5,[26, 3, 30, 40, 33, 39, 8],⟨areaIndex (1,5,7),true,(32589/250000)⟩⟩,
   .regular ⟨.polynomial 6,[35, 37, 2, 45, 33, 0, 6],⟨areaIndex (1,3,7),true,(96433/1000000)⟩⟩, .regular ⟨.polynomial 7,[37, 39, 29, 45, 36, 40, 8],⟨areaIndex (1,3,8),true,(2923/25000)⟩⟩,
   .regular ⟨.polynomial 8,[47, 27, 31, 44, 39, 38, 14],⟨areaIndex (3,4,7),true,(9403/100000)⟩⟩, .regular ⟨.polynomial 9,[49, 23, 38, 42, 7, 29, 14],⟨areaIndex (2,4,8),true,(101101/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[49, 3, 38],⟨areaIndex (1,2,3),true,(282433/1000000)⟩⟩, .regular ⟨.polynomial 11,[39, 36, 2],⟨areaIndex (2,3,4),true,(28003/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(28003/100000)⟩, ⟨areaIndex (1,2,3),true,(282433/1000000)⟩, ⟨areaIndex (2,4,8),true,(101101/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(9403/100000)⟩, ⟨areaIndex (1,3,8),true,(2923/25000)⟩, ⟨areaIndex (1,3,7),true,(96433/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(32589/250000)⟩, ⟨areaIndex (2,5,8),true,(98663/1000000)⟩, ⟨areaIndex (3,5,9),true,(20757/200000)⟩,
   ⟨areaIndex (2,5,7),true,(64397/500000)⟩, ⟨areaIndex (1,2,5),true,(1616/15625)⟩, ⟨areaIndex (3,5,7),false,(775563/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[2, 7, 26],⟨areaIndex (2,4,5),true,(73191/250000)⟩⟩, .regular ⟨.polynomial 13,[10, 13, 36],⟨areaIndex (5,7,9),false,(134661/200000)⟩⟩,
   .support 14 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [29, 0] ⟨areaIndex (4,5,9),true,(95371/1000000)⟩, .regular ⟨.polynomial 15,[4],⟨areaIndex (1,2,5),true,(282433/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[38],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 16,[46],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 17,[6],⟨areaIndex (2,4,5),false,(71997/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[29, 52, 62, 69, 68, 8, 7],⟨areaIndex (2,3,8),true,(285703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[29, 43, 61, 68, 67, 8, 39],⟨areaIndex (3,4,7),true,(35747/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[27, 44, 52, 60, 13, 1, 37],⟨areaIndex (3,7,8),true,(127797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[28, 45, 53, 61, 55, 12, 35],⟨areaIndex (4,7,8),true,(94301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[27, 37, 55, 56, 62, 48, 20],⟨areaIndex (2,7,8),true,(97029/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(97029/1000000)⟩, ⟨areaIndex (4,7,8),true,(94301/1000000)⟩, ⟨areaIndex (3,7,8),true,(127797/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(35747/250000)⟩, ⟨areaIndex (2,3,8),true,(285703/1000000)⟩, ⟨areaIndex (2,4,5),false,(71997/100000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(282433/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(95371/1000000)⟩, ⟨areaIndex (5,7,9),false,(134661/200000)⟩, ⟨areaIndex (2,4,5),true,(73191/250000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[27, 3, 49, 52, 78, 77, 76],⟨areaIndex (0,1,7),true,(15981/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[28, 4, 50, 53, 9, 60, 59],⟨areaIndex (1,5,7),true,(322827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[29, 5, 51, 54, 55, 13],⟨areaIndex (2,5,7),true,(130129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[30, 6, 52, 55, 10, 49],⟨areaIndex (3,5,7),false,(327757/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[31, 7, 53, 56, 9, 10],⟨areaIndex (4,5,7),false,(8913/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[32, 8, 54, 57, 29, 25, 14],⟨areaIndex (5,7,9),false,(632753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 42, 8, 48, 65, 4],⟨areaIndex (1,5,8),true,(16473/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 43, 9, 49, 60, 4],⟨areaIndex (2,5,8),true,(116921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 44, 9, 46, 84, 83, 7],⟨areaIndex (0,1,8),true,(25801/200000)⟩⟩, .regular ⟨.polynomial 18,[9, 45],⟨areaIndex (2,3,5),true,(696879/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 77, 67],⟨areaIndex (0,1,4),true,(63001/200000)⟩⟩, .regular ⟨.polynomial 20,[68, 4, 49],⟨areaIndex (1,4,5),true,(39723/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(39723/125000)⟩, ⟨areaIndex (0,1,4),true,(63001/200000)⟩, ⟨areaIndex (2,3,5),true,(696879/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(25801/200000)⟩, ⟨areaIndex (2,5,8),true,(116921/1000000)⟩, ⟨areaIndex (1,5,8),true,(16473/125000)⟩,
   ⟨areaIndex (5,7,9),false,(632753/1000000)⟩, ⟨areaIndex (4,5,7),false,(8913/15625)⟩, ⟨areaIndex (3,5,7),false,(327757/500000)⟩,
   ⟨areaIndex (2,5,7),true,(130129/1000000)⟩, ⟨areaIndex (1,5,7),true,(322827/1000000)⟩, ⟨areaIndex (0,1,7),true,(15981/125000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 21,[64, 61, 15],⟨areaIndex (2,3,4),true,(82247/250000)⟩⟩, .regular ⟨.polynomial 22,[27, 5, 51],⟨areaIndex (2,4,5),true,(155511/500000)⟩⟩,
   .regular ⟨.polynomial 23,[56, 16, 50],⟨areaIndex (3,5,7),true,(313797/1000000)⟩⟩, .regular ⟨.polynomial 24,[53, 16, 51],⟨areaIndex (4,5,7),true,(280301/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 65, 68, 2, 43],⟨areaIndex (2,5,7),true,(132917/1000000)⟩⟩, .regular ⟨.polynomial 25,[30, 63, 76, 4, 24],⟨areaIndex (1,3,4),true,(24879/100000)⟩⟩,
   .regular ⟨.polynomial 26,[77, 59, 35, 38, 14],⟨areaIndex (1,3,9),true,(101251/1000000)⟩⟩, .regular ⟨.polynomial 3,[9, 62, 70, 65, 46],⟨areaIndex (3,5,9),true,(20833/200000)⟩⟩,
   .regular ⟨.polynomial 27,[95, 10, 90, 28, 49],⟨areaIndex (0,2,5),true,(72517/500000)⟩⟩, .regular ⟨.polynomial 4,[11, 57, 4, 63, 17],⟨areaIndex (2,5,8),true,(4709/40000)⟩⟩,
   .regular ⟨.polynomial 28,[63, 30, 77, 12, 3, 5, 46],⟨areaIndex (1,3,7),true,(7299/62500)⟩⟩, .regular ⟨.polynomial 9,[36, 61, 13, 80, 31, 67, 52],⟨areaIndex (2,4,8),true,(118507/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(118507/1000000)⟩, ⟨areaIndex (1,3,7),true,(7299/62500)⟩, ⟨areaIndex (2,5,8),true,(4709/40000)⟩,
   ⟨areaIndex (0,2,5),true,(72517/500000)⟩, ⟨areaIndex (3,5,9),true,(20833/200000)⟩, ⟨areaIndex (1,3,9),true,(101251/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(24879/100000)⟩, ⟨areaIndex (2,5,7),true,(132917/1000000)⟩, ⟨areaIndex (4,5,7),true,(280301/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(313797/1000000)⟩, ⟨areaIndex (2,4,5),true,(155511/500000)⟩, ⟨areaIndex (2,3,4),true,(82247/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 10,[87, 1, 76],⟨areaIndex (1,2,3),true,(4731/15625)⟩⟩, .regular ⟨.polynomial 12,[1, 3, 63],⟨areaIndex (2,4,5),true,(20577/62500)⟩⟩,
   .support 14 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [10, 20] ⟨areaIndex (4,5,9),true,(106927/1000000)⟩, .regular ⟨.polynomial 15,[2],⟨areaIndex (1,2,5),true,(4731/15625)⟩⟩,
   .regular ⟨.polynomial 16,[18],⟨areaIndex (3,4,5),false,(303121/1000000)⟩⟩, .regular ⟨.polynomial 17,[16],⟨areaIndex (2,4,5),false,(167753/250000)⟩⟩,
   .regular ⟨.polynomial 17,[4],⟨areaIndex (2,3,4),false,(41923/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[62, 83, 8, 94, 88, 7, 75],⟨areaIndex (4,7,8),true,(24323/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[62, 79, 87, 95, 14, 19, 75],⟨areaIndex (3,4,7),true,(155933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[61, 71, 26, 90, 8, 20, 23],⟨areaIndex (2,3,8),true,(175667/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[62, 72, 27, 91, 97, 83, 17],⟨areaIndex (2,7,8),true,(48747/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[63, 73, 28, 92, 12, 2, 20],⟨areaIndex (3,7,8),true,(145211/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(145211/1000000)⟩, ⟨areaIndex (2,7,8),true,(48747/500000)⟩, ⟨areaIndex (2,3,8),true,(175667/500000)⟩,
   ⟨areaIndex (3,4,7),true,(155933/1000000)⟩, ⟨areaIndex (4,7,8),true,(24323/250000)⟩, ⟨areaIndex (2,3,4),false,(41923/62500)⟩,
   ⟨areaIndex (2,4,5),false,(167753/250000)⟩, ⟨areaIndex (3,4,5),false,(303121/1000000)⟩, ⟨areaIndex (1,2,5),true,(4731/15625)⟩,
   ⟨areaIndex (4,5,9),true,(106927/1000000)⟩, ⟨areaIndex (2,4,5),true,(20577/62500)⟩, ⟨areaIndex (1,2,3),true,(4731/15625)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[64, 74, 29, 93, 17, 79, 16],⟨areaIndex (3,8,9),true,(19037/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 4, 86, 89, 115, 114, 26],⟨areaIndex (0,1,7),true,(134629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[7, 5, 87, 90, 17, 108, 106],⟨areaIndex (0,5,7),true,(32721/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 6, 88, 91, 11, 98, 27],⟨areaIndex (1,5,7),true,(10841/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[9, 7, 89, 92, 30, 14],⟨areaIndex (2,5,7),true,(142267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 8, 90, 93, 48, 87],⟨areaIndex (3,5,7),false,(642601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 9, 91, 94, 12, 13],⟨areaIndex (4,5,7),false,(131743/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[12, 10, 92, 95, 67, 23, 16],⟨areaIndex (5,7,9),false,(617627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 80, 8, 86, 19, 16, 107],⟨areaIndex (1,2,8),true,(85383/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 81, 9, 87, 104, 5],⟨areaIndex (1,5,8),true,(68959/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 82, 10, 88, 36, 5],⟨areaIndex (2,5,8),true,(30361/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[4, 83, 15, 85, 36, 122, 9],⟨areaIndex (0,1,8),true,(69763/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(69763/500000)⟩, ⟨areaIndex (2,5,8),true,(30361/250000)⟩, ⟨areaIndex (1,5,8),true,(68959/500000)⟩,
   ⟨areaIndex (1,2,8),true,(85383/500000)⟩, ⟨areaIndex (5,7,9),false,(617627/1000000)⟩, ⟨areaIndex (4,5,7),false,(131743/250000)⟩,
   ⟨areaIndex (3,5,7),false,(642601/1000000)⟩, ⟨areaIndex (2,5,7),true,(142267/1000000)⟩, ⟨areaIndex (1,5,7),true,(10841/31250)⟩,
   ⟨areaIndex (0,5,7),true,(32721/250000)⟩, ⟨areaIndex (0,1,7),true,(134629/1000000)⟩, ⟨areaIndex (3,8,9),true,(19037/200000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.support 29 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [37, 80] ⟨areaIndex (0,1,3),true,(5891/31250)⟩, .regular ⟨.polynomial 18,[14, 85],⟨areaIndex (2,3,5),true,(10896/15625)⟩⟩,
   .regular ⟨.polynomial 19,[2, 117, 107],⟨areaIndex (0,1,4),true,(162763/500000)⟩⟩, .regular ⟨.polynomial 20,[108, 5, 89],⟨areaIndex (1,4,5),true,(161959/500000)⟩⟩,
   .regular ⟨.polynomial 21,[104, 101, 19],⟨areaIndex (2,3,4),true,(341933/1000000)⟩⟩, .regular ⟨.polynomial 22,[29, 6, 91],⟨areaIndex (2,4,5),true,(332951/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[92, 22, 90],⟨areaIndex (4,5,7),true,(70823/250000)⟩⟩, .regular ⟨.polynomial 2,[5, 104, 107, 1, 24],⟨areaIndex (2,5,7),true,(142847/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[31, 102, 115, 3, 63],⟨areaIndex (1,3,4),true,(259527/1000000)⟩⟩, .regular ⟨.polynomial 26,[116, 98, 34, 37, 15],⟨areaIndex (1,3,9),true,(53321/500000)⟩⟩,
   .regular ⟨.polynomial 3,[8, 101, 109, 104, 27],⟨areaIndex (3,5,9),true,(54789/500000)⟩⟩, .regular ⟨.polynomial 27,[134, 9, 129, 31, 88],⟨areaIndex (0,2,5),true,(37703/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(37703/250000)⟩, ⟨areaIndex (3,5,9),true,(54789/500000)⟩, ⟨areaIndex (1,3,9),true,(53321/500000)⟩,
   ⟨areaIndex (1,3,4),true,(259527/1000000)⟩, ⟨areaIndex (2,5,7),true,(142847/1000000)⟩, ⟨areaIndex (4,5,7),true,(70823/250000)⟩,
   ⟨areaIndex (2,4,5),true,(332951/1000000)⟩, ⟨areaIndex (2,3,4),true,(341933/1000000)⟩, ⟨areaIndex (1,4,5),true,(161959/500000)⟩,
   ⟨areaIndex (0,1,4),true,(162763/500000)⟩, ⟨areaIndex (2,3,5),true,(10896/15625)⟩, ⟨areaIndex (0,1,3),true,(5891/31250)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 4,[10, 96, 4, 102, 18],⟨areaIndex (2,5,8),true,(30399/250000)⟩⟩, .regular ⟨.polynomial 7,[8, 15, 107, 16, 11, 118, 31],⟨areaIndex (1,3,8),true,(190597/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[103, 34, 117, 12, 4, 6, 86],⟨areaIndex (1,3,7),true,(120931/1000000)⟩⟩, .regular ⟨.polynomial 9,[38, 101, 13, 120, 35, 107, 92],⟨areaIndex (2,4,8),true,(122373/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 100, 121, 25, 131, 24, 21],⟨areaIndex (0,1,8),true,(14177/100000)⟩⟩, .regular ⟨.polynomial 31,[0, 132, 122],⟨areaIndex (0,1,4),true,(32777/100000)⟩⟩,
   .regular ⟨.polynomial 10,[129, 3, 118],⟨areaIndex (1,2,3),true,(306931/1000000)⟩⟩, .regular ⟨.polynomial 12,[3, 6, 105],⟨areaIndex (2,4,5),true,(336969/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[41],⟨areaIndex (2,5,9),false,(893073/1000000)⟩⟩, .support 14 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [14, 25] ⟨areaIndex (4,5,9),true,(112257/1000000)⟩,
   .regular ⟨.polynomial 15,[3],⟨areaIndex (1,2,5),true,(306931/1000000)⟩⟩, .regular ⟨.polynomial 16,[21],⟨areaIndex (3,4,5),false,(4729/15625)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(4729/15625)⟩, ⟨areaIndex (1,2,5),true,(306931/1000000)⟩, ⟨areaIndex (4,5,9),true,(112257/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(893073/1000000)⟩, ⟨areaIndex (2,4,5),true,(336969/1000000)⟩, ⟨areaIndex (1,2,3),true,(306931/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(32777/100000)⟩, ⟨areaIndex (0,1,8),true,(14177/100000)⟩, ⟨areaIndex (2,4,8),true,(122373/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(120931/1000000)⟩, ⟨areaIndex (1,3,8),true,(190597/1000000)⟩, ⟨areaIndex (2,5,8),true,(30399/250000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 17,[19],⟨areaIndex (2,4,5),false,(658067/1000000)⟩⟩, .regular ⟨.polynomial 17,[5],⟨areaIndex (2,3,4),false,(663031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[105, 126, 11, 137, 131, 10, 118],⟨areaIndex (4,7,8),true,(49059/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[105, 122, 130, 138, 18, 22, 118],⟨areaIndex (3,4,7),true,(159737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[106, 123, 131, 139, 14, 42, 39],⟨areaIndex (3,7,8),true,(151657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[105, 115, 31, 134, 10, 24, 27],⟨areaIndex (2,3,8),true,(35673/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[106, 116, 32, 135, 141, 127, 22],⟨areaIndex (2,7,8),true,(24653/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[107, 117, 33, 136, 21, 122, 20],⟨areaIndex (3,8,9),true,(48201/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 4, 129, 132, 158, 31, 14],⟨areaIndex (0,1,7),true,(69663/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[7, 5, 130, 133, 21, 151, 149],⟨areaIndex (0,5,7),true,(133017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 6, 131, 134, 11, 141, 30],⟨areaIndex (1,5,7),true,(351271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[9, 7, 132, 135, 33, 15],⟨areaIndex (2,5,7),true,(145077/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(145077/1000000)⟩, ⟨areaIndex (1,5,7),true,(351271/1000000)⟩, ⟨areaIndex (0,5,7),true,(133017/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(69663/500000)⟩, ⟨areaIndex (3,8,9),true,(48201/500000)⟩, ⟨areaIndex (2,7,8),true,(24653/250000)⟩,
   ⟨areaIndex (2,3,8),true,(35673/100000)⟩, ⟨areaIndex (3,7,8),true,(151657/1000000)⟩, ⟨areaIndex (3,4,7),true,(159737/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(49059/500000)⟩, ⟨areaIndex (2,3,4),false,(663031/1000000)⟩, ⟨areaIndex (2,4,5),false,(658067/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 8, 133, 136, 91, 130],⟨areaIndex (3,5,7),false,(127903/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 9, 134, 137, 12, 13],⟨areaIndex (4,5,7),false,(64489/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[12, 10, 135, 138, 17, 27, 16],⟨areaIndex (5,7,9),false,(19107/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 123, 10, 129, 20, 16, 150],⟨areaIndex (1,2,8),true,(87421/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 124, 11, 130, 147, 5],⟨areaIndex (1,5,8),true,(139217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 125, 12, 131, 39, 5],⟨areaIndex (2,5,8),true,(122507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[4, 126, 15, 128, 24, 165, 9],⟨areaIndex (0,1,8),true,(143671/1000000)⟩⟩, .regular ⟨.polynomial 18,[12, 127],⟨areaIndex (2,3,5),true,(349231/500000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 159, 149],⟨areaIndex (0,1,4),true,(329671/1000000)⟩⟩, .regular ⟨.polynomial 20,[150, 4, 131],⟨areaIndex (1,4,5),true,(325217/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[146, 143, 18],⟨areaIndex (2,3,4),true,(345737/1000000)⟩⟩, .regular ⟨.polynomial 22,[31, 5, 133],⟨areaIndex (2,4,5),true,(8447/25000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(8447/25000)⟩, ⟨areaIndex (2,3,4),true,(345737/1000000)⟩, ⟨areaIndex (1,4,5),true,(325217/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(329671/1000000)⟩, ⟨areaIndex (2,3,5),true,(349231/500000)⟩, ⟨areaIndex (0,1,8),true,(143671/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(122507/1000000)⟩, ⟨areaIndex (1,5,8),true,(139217/1000000)⟩, ⟨areaIndex (1,2,8),true,(87421/500000)⟩,
   ⟨areaIndex (5,7,9),false,(19107/31250)⟩, ⟨areaIndex (4,5,7),false,(64489/125000)⟩, ⟨areaIndex (3,5,7),false,(127903/200000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 24,[134, 21, 132],⟨areaIndex (4,5,7),true,(142059/500000)⟩⟩, .regular ⟨.polynomial 2,[5, 146, 149, 1, 23],⟨areaIndex (2,5,7),true,(72681/500000)⟩⟩,
   .regular ⟨.polynomial 25,[31, 144, 157, 3, 105],⟨areaIndex (1,3,4),true,(131247/500000)⟩⟩, .regular ⟨.polynomial 26,[158, 140, 36, 40, 14],⟨areaIndex (1,3,9),true,(13607/125000)⟩⟩,
   .regular ⟨.polynomial 3,[8, 143, 151, 146, 26],⟨areaIndex (3,5,9),true,(55507/500000)⟩⟩, .regular ⟨.polynomial 27,[176, 9, 171, 30, 130],⟨areaIndex (0,2,5),true,(30417/200000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 138, 4, 144, 17],⟨areaIndex (2,5,8),true,(122711/1000000)⟩⟩, .regular ⟨.polynomial 7,[8, 14, 149, 15, 11, 160, 30],⟨areaIndex (1,3,8),true,(2457/12500)⟩⟩,
   .regular ⟨.polynomial 28,[145, 33, 159, 12, 4, 6, 35],⟨areaIndex (1,3,7),true,(61207/500000)⟩⟩, .regular ⟨.polynomial 9,[38, 143, 13, 162, 34, 149, 134],⟨areaIndex (2,4,8),true,(123257/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 142, 163, 24, 173, 23, 20],⟨areaIndex (0,1,8),true,(73363/500000)⟩⟩, .regular ⟨.polynomial 31,[0, 174, 164],⟨areaIndex (0,1,4),true,(166363/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(166363/500000)⟩, ⟨areaIndex (0,1,8),true,(73363/500000)⟩, ⟨areaIndex (2,4,8),true,(123257/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(61207/500000)⟩, ⟨areaIndex (1,3,8),true,(2457/12500)⟩, ⟨areaIndex (2,5,8),true,(122711/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(30417/200000)⟩, ⟨areaIndex (3,5,9),true,(55507/500000)⟩, ⟨areaIndex (1,3,9),true,(13607/125000)⟩,
   ⟨areaIndex (1,3,4),true,(131247/500000)⟩, ⟨areaIndex (2,5,7),true,(72681/500000)⟩, ⟨areaIndex (4,5,7),true,(142059/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 10,[171, 3, 160],⟨areaIndex (1,2,3),true,(154207/500000)⟩⟩, .regular ⟨.polynomial 12,[3, 6, 147],⟨areaIndex (2,4,5),true,(42371/125000)⟩⟩,
   .regular ⟨.polynomial 32,[40],⟨areaIndex (2,5,9),false,(887743/1000000)⟩⟩, .support 14 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [14, 24] ⟨areaIndex (4,5,9),true,(114307/1000000)⟩,
   .regular ⟨.polynomial 15,[3],⟨areaIndex (1,2,5),true,(154207/500000)⟩⟩, .regular ⟨.polynomial 16,[21],⟨areaIndex (3,4,5),false,(150769/500000)⟩⟩,
   .regular ⟨.polynomial 17,[19],⟨areaIndex (2,4,5),false,(654263/1000000)⟩⟩, .regular ⟨.polynomial 17,[5],⟨areaIndex (2,3,4),false,(82629/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[147, 168, 11, 179, 173, 10, 160],⟨areaIndex (4,7,8),true,(98337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[147, 164, 172, 180, 18, 22, 160],⟨areaIndex (3,4,7),true,(20103/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[148, 165, 173, 181, 14, 40, 38],⟨areaIndex (3,7,8),true,(38577/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[147, 157, 30, 176, 10, 24, 27],⟨areaIndex (2,3,8),true,(179309/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(179309/500000)⟩, ⟨areaIndex (3,7,8),true,(38577/250000)⟩, ⟨areaIndex (3,4,7),true,(20103/125000)⟩,
   ⟨areaIndex (4,7,8),true,(98337/1000000)⟩, ⟨areaIndex (2,3,4),false,(82629/125000)⟩, ⟨areaIndex (2,4,5),false,(654263/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(150769/500000)⟩, ⟨areaIndex (1,2,5),true,(154207/500000)⟩, ⟨areaIndex (4,5,9),true,(114307/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(887743/1000000)⟩, ⟨areaIndex (2,4,5),true,(42371/125000)⟩, ⟨areaIndex (1,2,3),true,(154207/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[148, 158, 31, 177, 183, 169, 22],⟨areaIndex (2,7,8),true,(19779/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[149, 159, 32, 178, 21, 164, 20],⟨areaIndex (3,8,9),true,(96813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[6, 4, 171, 174, 20, 192, 190],⟨areaIndex (0,5,7),true,(133543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 5, 172, 175, 10, 182, 29],⟨areaIndex (1,5,7),true,(352653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 6, 173, 176, 32, 14],⟨areaIndex (2,5,7),true,(29191/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 7, 174, 177, 132, 171],⟨areaIndex (3,5,7),false,(319353/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 8, 175, 178, 11, 12],⟨areaIndex (4,5,7),false,(512591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[11, 9, 176, 179, 16, 26, 15],⟨areaIndex (5,7,9),false,(151563/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 164, 9, 170, 19, 15, 191],⟨areaIndex (1,2,8),true,(22051/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 165, 10, 171, 188, 5],⟨areaIndex (1,5,8),true,(27919/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 166, 11, 172, 38, 5],⟨areaIndex (2,5,8),true,(15369/125000)⟩⟩, .regular ⟨.polynomial 18,[10, 167],⟨areaIndex (2,3,5),true,(139749/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(139749/200000)⟩, ⟨areaIndex (2,5,8),true,(15369/125000)⟩, ⟨areaIndex (1,5,8),true,(27919/200000)⟩,
   ⟨areaIndex (1,2,8),true,(22051/125000)⟩, ⟨areaIndex (5,7,9),false,(151563/250000)⟩, ⟨areaIndex (4,5,7),false,(512591/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(319353/500000)⟩, ⟨areaIndex (2,5,7),true,(29191/200000)⟩, ⟨areaIndex (1,5,7),true,(352653/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(133543/1000000)⟩, ⟨areaIndex (3,8,9),true,(96813/1000000)⟩, ⟨areaIndex (2,7,8),true,(19779/200000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 20,[189, 2, 170],⟨areaIndex (1,4,5),true,(65119/200000)⟩⟩, .regular ⟨.polynomial 21,[185, 182, 15],⟨areaIndex (2,3,4),true,(43353/125000)⟩⟩,
   .regular ⟨.polynomial 22,[28, 3, 172],⟨areaIndex (2,4,5),true,(339209/1000000)⟩⟩, .regular ⟨.polynomial 24,[173, 18, 171],⟨areaIndex (4,5,7),true,(284337/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 185, 188, 1, 20],⟨areaIndex (2,5,7),true,(36507/250000)⟩⟩, .regular ⟨.polynomial 25,[28, 183, 196, 3, 144],⟨areaIndex (1,3,4),true,(65843/250000)⟩⟩,
   .regular ⟨.polynomial 26,[197, 179, 33, 37, 12],⟨areaIndex (1,3,9),true,(109523/1000000)⟩⟩, .regular ⟨.polynomial 3,[7, 182, 190, 185, 23],⟨areaIndex (3,5,9),true,(111389/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[215, 8, 210, 27, 169],⟨areaIndex (0,2,5),true,(15253/100000)⟩⟩, .regular ⟨.polynomial 4,[9, 177, 4, 183, 15],⟨areaIndex (2,5,8),true,(30751/250000)⟩⟩,
   .regular ⟨.polynomial 7,[8, 12, 188, 13, 10, 199, 27],⟨areaIndex (1,3,8),true,(198397/1000000)⟩⟩, .regular ⟨.polynomial 28,[184, 30, 198, 11, 4, 6, 32],⟨areaIndex (1,3,7),true,(4941/40000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(4941/40000)⟩, ⟨areaIndex (1,3,8),true,(198397/1000000)⟩, ⟨areaIndex (2,5,8),true,(30751/250000)⟩,
   ⟨areaIndex (0,2,5),true,(15253/100000)⟩, ⟨areaIndex (3,5,9),true,(111389/1000000)⟩, ⟨areaIndex (1,3,9),true,(109523/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(65843/250000)⟩, ⟨areaIndex (2,5,7),true,(36507/250000)⟩, ⟨areaIndex (4,5,7),true,(284337/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(339209/1000000)⟩, ⟨areaIndex (2,3,4),true,(43353/125000)⟩, ⟨areaIndex (1,4,5),true,(65119/200000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 9,[35, 182, 12, 201, 31, 188, 173],⟨areaIndex (2,4,8),true,(61781/500000)⟩⟩, .regular ⟨.polynomial 30,[37, 181, 202, 22, 212, 21, 18],⟨areaIndex (0,1,8),true,(74289/500000)⟩⟩,
   .regular ⟨.polynomial 31,[0, 213, 203],⟨areaIndex (0,1,4),true,(167289/500000)⟩⟩, .regular ⟨.polynomial 10,[210, 3, 199],⟨areaIndex (1,2,3),true,(12381/40000)⟩⟩,
   .regular ⟨.polynomial 12,[3, 6, 186],⟨areaIndex (2,4,5),true,(169783/500000)⟩⟩, .regular ⟨.polynomial 32,[37],⟨areaIndex (2,5,9),false,(885693/1000000)⟩⟩,
   .support 14 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [14, 22] ⟨areaIndex (4,5,9),true,(14479/125000)⟩, .regular ⟨.polynomial 15,[3],⟨areaIndex (1,2,5),true,(12381/40000)⟩⟩,
   .regular ⟨.polynomial 16,[20],⟨areaIndex (3,4,5),false,(60251/200000)⟩⟩, .regular ⟨.polynomial 17,[19],⟨areaIndex (2,4,5),false,(81647/125000)⟩⟩,
   .regular ⟨.polynomial 17,[5],⟨areaIndex (2,3,4),false,(330217/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[186, 207, 11, 218, 212, 10, 199],⟨areaIndex (4,7,8),true,(98439/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(98439/1000000)⟩, ⟨areaIndex (2,3,4),false,(330217/500000)⟩, ⟨areaIndex (2,4,5),false,(81647/125000)⟩,
   ⟨areaIndex (3,4,5),false,(60251/200000)⟩, ⟨areaIndex (1,2,5),true,(12381/40000)⟩, ⟨areaIndex (4,5,9),true,(14479/125000)⟩,
   ⟨areaIndex (2,5,9),false,(885693/1000000)⟩, ⟨areaIndex (2,4,5),true,(169783/500000)⟩, ⟨areaIndex (1,2,3),true,(12381/40000)⟩,
   ⟨areaIndex (0,1,4),true,(167289/500000)⟩, ⟨areaIndex (0,1,8),true,(74289/500000)⟩, ⟨areaIndex (2,4,8),true,(61781/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[186, 203, 211, 219, 18, 22, 199],⟨areaIndex (3,4,7),true,(8057/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[187, 204, 212, 220, 14, 37, 35],⟨areaIndex (3,7,8),true,(31037/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[186, 196, 28, 215, 10, 24, 26],⟨areaIndex (2,3,8),true,(359649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[187, 197, 29, 216, 222, 208, 22],⟨areaIndex (2,7,8),true,(9897/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[188, 198, 30, 217, 21, 203, 20],⟨areaIndex (3,8,9),true,(9693/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[6, 4, 210, 213, 20, 231, 229],⟨areaIndex (0,5,7),true,(33429/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 5, 211, 214, 10, 221, 29],⟨areaIndex (1,5,7),true,(70709/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 6, 212, 215, 31, 14],⟨areaIndex (2,5,7),true,(146211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 7, 213, 216, 171, 210],⟨areaIndex (3,5,7),false,(638463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 8, 214, 217, 11, 12],⟨areaIndex (4,5,7),false,(255821/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[11, 9, 215, 218, 16, 26, 15],⟨areaIndex (5,7,9),false,(604257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 203, 9, 209, 19, 15, 230],⟨areaIndex (1,2,8),true,(11073/62500)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(11073/62500)⟩, ⟨areaIndex (5,7,9),false,(604257/1000000)⟩, ⟨areaIndex (4,5,7),false,(255821/500000)⟩,
   ⟨areaIndex (3,5,7),false,(638463/1000000)⟩, ⟨areaIndex (2,5,7),true,(146211/1000000)⟩, ⟨areaIndex (1,5,7),true,(70709/200000)⟩,
   ⟨areaIndex (0,5,7),true,(33429/250000)⟩, ⟨areaIndex (3,8,9),true,(9693/100000)⟩, ⟨areaIndex (2,7,8),true,(9897/100000)⟩,
   ⟨areaIndex (2,3,8),true,(359649/1000000)⟩, ⟨areaIndex (3,7,8),true,(31037/200000)⟩, ⟨areaIndex (3,4,7),true,(8057/50000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 204, 10, 210, 227, 5],⟨areaIndex (1,5,8),true,(69889/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 205, 11, 211, 37, 5],⟨areaIndex (2,5,8),true,(61539/500000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 206],⟨areaIndex (2,3,5),true,(34941/50000)⟩⟩, .regular ⟨.polynomial 20,[228, 2, 209],⟨areaIndex (1,4,5),true,(162889/500000)⟩⟩,
   .regular ⟨.polynomial 21,[224, 221, 15],⟨areaIndex (2,3,4),true,(17357/50000)⟩⟩, .regular ⟨.polynomial 22,[28, 3, 211],⟨areaIndex (2,4,5),true,(8491/25000)⟩⟩,
   .regular ⟨.polynomial 24,[212, 18, 210],⟨areaIndex (4,5,7),true,(284439/1000000)⟩⟩, .regular ⟨.polynomial 2,[4, 224, 227, 1, 20],⟨areaIndex (2,5,7),true,(18279/125000)⟩⟩,
   .regular ⟨.polynomial 25,[28, 222, 235, 3, 183],⟨areaIndex (1,3,4),true,(263697/1000000)⟩⟩, .regular ⟨.polynomial 26,[236, 218, 33, 37, 12],⟨areaIndex (1,3,9),true,(10983/100000)⟩⟩,
   .regular ⟨.polynomial 3,[7, 221, 229, 224, 23],⟨areaIndex (3,5,9),true,(111501/1000000)⟩⟩, .regular ⟨.polynomial 27,[254, 8, 249, 27, 208],⟨areaIndex (0,2,5),true,(3057/20000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(3057/20000)⟩, ⟨areaIndex (3,5,9),true,(111501/1000000)⟩, ⟨areaIndex (1,3,9),true,(10983/100000)⟩,
   ⟨areaIndex (1,3,4),true,(263697/1000000)⟩, ⟨areaIndex (2,5,7),true,(18279/125000)⟩, ⟨areaIndex (4,5,7),true,(284439/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(8491/25000)⟩, ⟨areaIndex (2,3,4),true,(17357/50000)⟩, ⟨areaIndex (1,4,5),true,(162889/500000)⟩,
   ⟨areaIndex (2,3,5),true,(34941/50000)⟩, ⟨areaIndex (2,5,8),true,(61539/500000)⟩, ⟨areaIndex (1,5,8),true,(69889/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 4,[9, 216, 4, 222, 15],⟨areaIndex (2,5,8),true,(30773/250000)⟩⟩, .regular ⟨.polynomial 7,[8, 12, 227, 13, 10, 238, 27],⟨areaIndex (1,3,8),true,(199011/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[223, 30, 237, 11, 4, 6, 32],⟨areaIndex (1,3,7),true,(31003/250000)⟩⟩, .regular ⟨.polynomial 9,[35, 221, 12, 240, 31, 227, 212],⟨areaIndex (2,4,8),true,(61889/500000)⟩⟩,
   .regular ⟨.polynomial 30,[37, 220, 241, 22, 251, 21, 18],⟨areaIndex (0,1,8),true,(149383/1000000)⟩⟩, .regular ⟨.polynomial 31,[0, 252, 242],⟨areaIndex (0,1,4),true,(335383/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[249, 3, 238],⟨areaIndex (1,2,3),true,(77503/250000)⟩⟩, .regular ⟨.polynomial 12,[3, 6, 225],⟨areaIndex (2,4,5),true,(33987/100000)⟩⟩,
   .regular ⟨.polynomial 32,[37],⟨areaIndex (2,5,9),false,(110521/125000)⟩⟩, .support 14 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [14, 22] ⟨areaIndex (4,5,9),true,(29107/250000)⟩,
   .regular ⟨.polynomial 15,[3],⟨areaIndex (1,2,5),true,(77503/250000)⟩⟩, .regular ⟨.polynomial 16,[20],⟨areaIndex (3,4,5),false,(15059/50000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(15059/50000)⟩, ⟨areaIndex (1,2,5),true,(77503/250000)⟩, ⟨areaIndex (4,5,9),true,(29107/250000)⟩,
   ⟨areaIndex (2,5,9),false,(110521/125000)⟩, ⟨areaIndex (2,4,5),true,(33987/100000)⟩, ⟨areaIndex (1,2,3),true,(77503/250000)⟩,
   ⟨areaIndex (0,1,4),true,(335383/1000000)⟩, ⟨areaIndex (0,1,8),true,(149383/1000000)⟩, ⟨areaIndex (2,4,8),true,(61889/500000)⟩,
   ⟨areaIndex (1,3,7),true,(31003/250000)⟩, ⟨areaIndex (1,3,8),true,(199011/1000000)⟩, ⟨areaIndex (2,5,8),true,(30773/250000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 17,[19],⟨areaIndex (2,4,5),false,(32643/50000)⟩⟩, .regular ⟨.polynomial 17,[5],⟨areaIndex (2,3,4),false,(66013/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[225, 246, 11, 257, 251, 10, 238],⟨areaIndex (4,7,8),true,(98499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[225, 242, 250, 258, 18, 22, 238],⟨areaIndex (3,4,7),true,(161243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[226, 243, 251, 259, 14, 37, 35],⟨areaIndex (3,7,8),true,(155529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[225, 235, 28, 254, 10, 24, 26],⟨areaIndex (2,3,8),true,(360069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[226, 236, 29, 255, 261, 247, 22],⟨areaIndex (2,7,8),true,(98993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[227, 237, 30, 256, 21, 242, 20],⟨areaIndex (3,8,9),true,(96977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[6, 4, 249, 252, 20, 270, 268],⟨areaIndex (0,5,7),true,(66911/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 5, 250, 253, 10, 260, 29],⟨areaIndex (1,5,7),true,(17697/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 6, 251, 254, 31, 14],⟨areaIndex (2,5,7),true,(36583/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 7, 252, 255, 210, 249],⟨areaIndex (3,5,7),false,(31917/50000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(31917/50000)⟩, ⟨areaIndex (2,5,7),true,(36583/250000)⟩, ⟨areaIndex (1,5,7),true,(17697/50000)⟩,
   ⟨areaIndex (0,5,7),true,(66911/500000)⟩, ⟨areaIndex (3,8,9),true,(96977/1000000)⟩, ⟨areaIndex (2,7,8),true,(98993/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(360069/1000000)⟩, ⟨areaIndex (3,7,8),true,(155529/1000000)⟩, ⟨areaIndex (3,4,7),true,(161243/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(98499/1000000)⟩, ⟨areaIndex (2,3,4),false,(66013/100000)⟩, ⟨areaIndex (2,4,5),false,(32643/50000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 8, 253, 256, 11, 12],⟨areaIndex (4,5,7),false,(25567/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[11, 9, 254, 257, 16, 26, 15],⟨areaIndex (5,7,9),false,(150733/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 242, 9, 248, 19, 15, 269],⟨areaIndex (1,2,8),true,(17749/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 243, 10, 249, 266, 5],⟨areaIndex (1,5,8),true,(69931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 244, 11, 250, 37, 5],⟨areaIndex (2,5,8),true,(12313/100000)⟩⟩, .regular ⟨.polynomial 18,[10, 245],⟨areaIndex (2,3,5),true,(698843/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[267, 2, 248],⟨areaIndex (1,4,5),true,(162931/500000)⟩⟩, .regular ⟨.polynomial 21,[263, 260, 15],⟨areaIndex (2,3,4),true,(347243/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[28, 3, 250],⟨areaIndex (2,4,5),true,(84977/250000)⟩⟩, .regular ⟨.polynomial 24,[251, 18, 249],⟨areaIndex (4,5,7),true,(284499/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 263, 266, 1, 20],⟨areaIndex (2,5,7),true,(7317/50000)⟩⟩, .regular ⟨.polynomial 25,[28, 261, 274, 3, 222],⟨areaIndex (1,3,4),true,(32977/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(32977/125000)⟩, ⟨areaIndex (2,5,7),true,(7317/50000)⟩, ⟨areaIndex (4,5,7),true,(284499/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(84977/250000)⟩, ⟨areaIndex (2,3,4),true,(347243/1000000)⟩, ⟨areaIndex (1,4,5),true,(162931/500000)⟩,
   ⟨areaIndex (2,3,5),true,(698843/1000000)⟩, ⟨areaIndex (2,5,8),true,(12313/100000)⟩, ⟨areaIndex (1,5,8),true,(69931/500000)⟩,
   ⟨areaIndex (1,2,8),true,(17749/100000)⟩, ⟨areaIndex (5,7,9),false,(150733/250000)⟩, ⟨areaIndex (4,5,7),false,(25567/50000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 26,[275, 257, 33, 37, 12],⟨areaIndex (1,3,9),true,(54979/500000)⟩⟩, .regular ⟨.polynomial 3,[7, 260, 268, 263, 23],⟨areaIndex (3,5,9),true,(22311/200000)⟩⟩,
   .regular ⟨.polynomial 27,[293, 8, 288, 27, 247],⟨areaIndex (0,2,5),true,(152989/1000000)⟩⟩, .regular ⟨.polynomial 4,[9, 255, 4, 261, 15],⟨areaIndex (2,5,8),true,(24627/200000)⟩⟩,
   .regular ⟨.polynomial 7,[8, 12, 266, 13, 10, 277, 27],⟨areaIndex (1,3,8),true,(199223/1000000)⟩⟩, .regular ⟨.polynomial 28,[262, 30, 276, 11, 4, 6, 32],⟨areaIndex (1,3,7),true,(62157/500000)⟩⟩,
   .regular ⟨.polynomial 9,[35, 260, 12, 279, 31, 266, 251],⟨areaIndex (2,4,8),true,(3871/31250)⟩⟩, .regular ⟨.polynomial 30,[37, 259, 280, 22, 290, 21, 18],⟨areaIndex (0,1,8),true,(149709/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[0, 291, 281],⟨areaIndex (0,1,4),true,(335709/1000000)⟩⟩, .regular ⟨.polynomial 10,[288, 3, 277],⟨areaIndex (1,2,3),true,(155157/500000)⟩⟩,
   .regular ⟨.polynomial 12,[3, 6, 264],⟨areaIndex (2,4,5),true,(340007/1000000)⟩⟩, .regular ⟨.polynomial 32,[37],⟨areaIndex (2,5,9),false,(220893/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(220893/250000)⟩, ⟨areaIndex (2,4,5),true,(340007/1000000)⟩, ⟨areaIndex (1,2,3),true,(155157/500000)⟩,
   ⟨areaIndex (0,1,4),true,(335709/1000000)⟩, ⟨areaIndex (0,1,8),true,(149709/1000000)⟩, ⟨areaIndex (2,4,8),true,(3871/31250)⟩,
   ⟨areaIndex (1,3,7),true,(62157/500000)⟩, ⟨areaIndex (1,3,8),true,(199223/1000000)⟩, ⟨areaIndex (2,5,8),true,(24627/200000)⟩,
   ⟨areaIndex (0,2,5),true,(152989/1000000)⟩, ⟨areaIndex (3,5,9),true,(22311/200000)⟩, ⟨areaIndex (1,3,9),true,(54979/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.support 14 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [14, 22] ⟨areaIndex (4,5,9),true,(58411/500000)⟩, .regular ⟨.polynomial 15,[3],⟨areaIndex (1,2,5),true,(155157/500000)⟩⟩,
   .regular ⟨.polynomial 16,[20],⟨areaIndex (3,4,5),false,(301157/1000000)⟩⟩, .regular ⟨.polynomial 17,[19],⟨areaIndex (2,4,5),false,(652757/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[5],⟨areaIndex (2,3,4),false,(659993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[264, 285, 11, 296, 290, 10, 277],⟨areaIndex (4,7,8),true,(9853/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[264, 281, 289, 297, 18, 22, 277],⟨areaIndex (3,4,7),true,(161279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[265, 282, 290, 298, 14, 37, 35],⟨areaIndex (3,7,8),true,(77831/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[264, 274, 28, 293, 10, 24, 26],⟨areaIndex (2,3,8),true,(36031/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[265, 275, 29, 294, 300, 286, 22],⟨areaIndex (2,7,8),true,(19801/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[266, 276, 30, 295, 21, 281, 20],⟨areaIndex (3,8,9),true,(48499/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[6, 4, 288, 291, 20, 309, 307],⟨areaIndex (0,5,7),true,(33467/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(33467/250000)⟩, ⟨areaIndex (3,8,9),true,(48499/500000)⟩, ⟨areaIndex (2,7,8),true,(19801/200000)⟩,
   ⟨areaIndex (2,3,8),true,(36031/100000)⟩, ⟨areaIndex (3,7,8),true,(77831/500000)⟩, ⟨areaIndex (3,4,7),true,(161279/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(9853/100000)⟩, ⟨areaIndex (2,3,4),false,(659993/1000000)⟩, ⟨areaIndex (2,4,5),false,(652757/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(301157/1000000)⟩, ⟨areaIndex (1,2,5),true,(155157/500000)⟩, ⟨areaIndex (4,5,9),true,(58411/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 5, 289, 292, 10, 299, 29],⟨areaIndex (1,5,7),true,(177089/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 6, 290, 293, 31, 14],⟨areaIndex (2,5,7),true,(9149/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 7, 291, 294, 249, 288],⟨areaIndex (3,5,7),false,(159571/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 8, 292, 295, 11, 12],⟨areaIndex (4,5,7),false,(511233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[11, 9, 293, 296, 16, 26, 15],⟨areaIndex (5,7,9),false,(301191/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 281, 9, 287, 19, 15, 308],⟨areaIndex (1,2,8),true,(8883/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 282, 10, 288, 305, 5],⟨areaIndex (1,5,8),true,(139909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 283, 11, 289, 37, 5],⟨areaIndex (2,5,8),true,(7697/62500)⟩⟩,
   .regular ⟨.polynomial 18,[10, 284],⟨areaIndex (2,3,5),true,(139771/200000)⟩⟩, .regular ⟨.polynomial 20,[306, 2, 287],⟨areaIndex (1,4,5),true,(325909/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[302, 299, 15],⟨areaIndex (2,3,4),true,(347279/1000000)⟩⟩, .regular ⟨.polynomial 22,[28, 3, 289],⟨areaIndex (2,4,5),true,(42503/125000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(42503/125000)⟩, ⟨areaIndex (2,3,4),true,(347279/1000000)⟩, ⟨areaIndex (1,4,5),true,(325909/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(139771/200000)⟩, ⟨areaIndex (2,5,8),true,(7697/62500)⟩, ⟨areaIndex (1,5,8),true,(139909/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(8883/50000)⟩, ⟨areaIndex (5,7,9),false,(301191/500000)⟩, ⟨areaIndex (4,5,7),false,(511233/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(159571/250000)⟩, ⟨areaIndex (2,5,7),true,(9149/62500)⟩, ⟨areaIndex (1,5,7),true,(177089/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 24,[290, 18, 288],⟨areaIndex (4,5,7),true,(28453/100000)⟩⟩, .regular ⟨.polynomial 2,[4, 302, 305, 1, 20],⟨areaIndex (2,5,7),true,(146389/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[28, 300, 313, 3, 261],⟨areaIndex (1,3,4),true,(263871/1000000)⟩⟩, .regular ⟨.polynomial 26,[314, 296, 33, 37, 12],⟨areaIndex (1,3,9),true,(110031/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[7, 299, 307, 302, 23],⟨areaIndex (3,5,9),true,(5579/50000)⟩⟩, .regular ⟨.polynomial 27,[332, 8, 327, 27, 286],⟨areaIndex (0,2,5),true,(6123/40000)⟩⟩,
   .regular ⟨.polynomial 4,[9, 294, 4, 300, 15],⟨areaIndex (2,5,8),true,(61577/500000)⟩⟩, .regular ⟨.polynomial 7,[8, 12, 305, 13, 10, 316, 27],⟨areaIndex (1,3,8),true,(199313/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[301, 30, 315, 11, 4, 6, 32],⟨areaIndex (1,3,7),true,(124449/1000000)⟩⟩, .regular ⟨.polynomial 9,[35, 299, 12, 318, 31, 305, 290],⟨areaIndex (2,4,8),true,(12393/100000)⟩⟩,
   .regular ⟨.polynomial 30,[37, 298, 319, 22, 329, 21, 18],⟨areaIndex (0,1,8),true,(149851/1000000)⟩⟩, .regular ⟨.polynomial 31,[0, 330, 320],⟨areaIndex (0,1,4),true,(335851/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(335851/1000000)⟩, ⟨areaIndex (0,1,8),true,(149851/1000000)⟩, ⟨areaIndex (2,4,8),true,(12393/100000)⟩,
   ⟨areaIndex (1,3,7),true,(124449/1000000)⟩, ⟨areaIndex (1,3,8),true,(199313/1000000)⟩, ⟨areaIndex (2,5,8),true,(61577/500000)⟩,
   ⟨areaIndex (0,2,5),true,(6123/40000)⟩, ⟨areaIndex (3,5,9),true,(5579/50000)⟩, ⟨areaIndex (1,3,9),true,(110031/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(263871/1000000)⟩, ⟨areaIndex (2,5,7),true,(146389/1000000)⟩, ⟨areaIndex (4,5,7),true,(28453/100000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 10,[327, 3, 316],⟨areaIndex (1,2,3),true,(310449/1000000)⟩⟩, .regular ⟨.polynomial 12,[3, 6, 303],⟨areaIndex (2,4,5),true,(85021/250000)⟩⟩,
   .regular ⟨.polynomial 32,[37],⟨areaIndex (2,5,9),false,(441589/500000)⟩⟩, .support 14 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [14, 22] ⟨areaIndex (4,5,9),true,(116987/1000000)⟩,
   .regular ⟨.polynomial 15,[3],⟨areaIndex (1,2,5),true,(310449/1000000)⟩⟩, .regular ⟨.polynomial 16,[20],⟨areaIndex (3,4,5),false,(60229/200000)⟩⟩,
   .regular ⟨.polynomial 17,[19],⟨areaIndex (2,4,5),false,(652721/1000000)⟩⟩, .regular ⟨.polynomial 17,[5],⟨areaIndex (2,3,4),false,(164979/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[302, 319, 327, 335, 17, 21, 315],⟨areaIndex (3,4,7),true,(161293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[303, 320, 328, 336, 13, 36, 34],⟨areaIndex (3,7,8),true,(15573/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[302, 312, 27, 331, 9, 23, 25],⟨areaIndex (2,3,8),true,(11263/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[303, 313, 28, 332, 338, 324, 21],⟨areaIndex (2,7,8),true,(9901/100000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(9901/100000)⟩, ⟨areaIndex (2,3,8),true,(11263/31250)⟩, ⟨areaIndex (3,7,8),true,(15573/100000)⟩,
   ⟨areaIndex (3,4,7),true,(161293/1000000)⟩, ⟨areaIndex (2,3,4),false,(164979/250000)⟩, ⟨areaIndex (2,4,5),false,(652721/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(60229/200000)⟩, ⟨areaIndex (1,2,5),true,(310449/1000000)⟩, ⟨areaIndex (4,5,9),true,(116987/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(441589/500000)⟩, ⟨areaIndex (2,4,5),true,(85021/250000)⟩, ⟨areaIndex (1,2,3),true,(310449/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[304, 314, 29, 333, 20, 319, 19],⟨areaIndex (3,8,9),true,(97009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[5, 4, 326, 329, 19, 347, 345],⟨areaIndex (0,5,7),true,(26779/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[6, 5, 327, 330, 9, 337, 28],⟨areaIndex (1,5,7),true,(354287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 6, 328, 331, 30, 13],⟨areaIndex (2,5,7),true,(73207/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 7, 329, 332, 287, 326],⟨areaIndex (3,5,7),false,(638253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 8, 330, 333, 10, 11],⟨areaIndex (4,5,7),false,(511189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 318, 8, 324, 17, 13, 345],⟨areaIndex (1,2,8),true,(8887/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 319, 9, 325, 342, 4],⟨areaIndex (1,5,8),true,(34983/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 320, 10, 326, 35, 4],⟨areaIndex (2,5,8),true,(30791/250000)⟩⟩, .regular ⟨.polynomial 18,[9, 321],⟨areaIndex (2,3,5),true,(34943/50000)⟩⟩,
   .regular ⟨.polynomial 20,[343, 2, 324],⟨areaIndex (1,4,5),true,(81483/250000)⟩⟩, .regular ⟨.polynomial 21,[339, 336, 14],⟨areaIndex (2,3,4),true,(347293/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(347293/1000000)⟩, ⟨areaIndex (1,4,5),true,(81483/250000)⟩, ⟨areaIndex (2,3,5),true,(34943/50000)⟩,
   ⟨areaIndex (2,5,8),true,(30791/250000)⟩, ⟨areaIndex (1,5,8),true,(34983/250000)⟩, ⟨areaIndex (1,2,8),true,(8887/50000)⟩,
   ⟨areaIndex (4,5,7),false,(511189/1000000)⟩, ⟨areaIndex (3,5,7),false,(638253/1000000)⟩, ⟨areaIndex (2,5,7),true,(73207/500000)⟩,
   ⟨areaIndex (1,5,7),true,(354287/1000000)⟩, ⟨areaIndex (0,5,7),true,(26779/200000)⟩, ⟨areaIndex (3,8,9),true,(97009/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 22,[26, 3, 326],⟨areaIndex (2,4,5),true,(170047/500000)⟩⟩, .regular ⟨.polynomial 2,[3, 338, 341, 0, 17],⟨areaIndex (2,5,7),true,(9151/62500)⟩⟩,
   .regular ⟨.polynomial 25,[25, 336, 349, 2, 297],⟨areaIndex (1,3,4),true,(131947/500000)⟩⟩, .regular ⟨.polynomial 26,[350, 332, 30, 34, 10],⟨areaIndex (1,3,9),true,(22013/200000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 335, 343, 338, 20],⟨areaIndex (3,5,9),true,(55797/500000)⟩⟩, .regular ⟨.polynomial 27,[368, 7, 363, 24, 322],⟨areaIndex (0,2,5),true,(76557/500000)⟩⟩,
   .regular ⟨.polynomial 4,[8, 330, 4, 336, 13],⟨areaIndex (2,5,8),true,(24633/200000)⟩⟩, .regular ⟨.polynomial 7,[7, 11, 341, 12, 9, 352, 24],⟨areaIndex (1,3,8),true,(199351/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[337, 27, 351, 10, 4, 6, 29],⟨areaIndex (1,3,7),true,(7783/62500)⟩⟩, .regular ⟨.polynomial 9,[32, 335, 11, 354, 28, 341, 326],⟨areaIndex (2,4,8),true,(24791/200000)⟩⟩,
   .regular ⟨.polynomial 30,[34, 334, 355, 20, 365, 19, 16],⟨areaIndex (0,1,8),true,(29983/200000)⟩⟩, .regular ⟨.polynomial 31,[0, 366, 356],⟨areaIndex (0,1,4),true,(67183/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(67183/200000)⟩, ⟨areaIndex (0,1,8),true,(29983/200000)⟩, ⟨areaIndex (2,4,8),true,(24791/200000)⟩,
   ⟨areaIndex (1,3,7),true,(7783/62500)⟩, ⟨areaIndex (1,3,8),true,(199351/1000000)⟩, ⟨areaIndex (2,5,8),true,(24633/200000)⟩,
   ⟨areaIndex (0,2,5),true,(76557/500000)⟩, ⟨areaIndex (3,5,9),true,(55797/500000)⟩, ⟨areaIndex (1,3,9),true,(22013/200000)⟩,
   ⟨areaIndex (1,3,4),true,(131947/500000)⟩, ⟨areaIndex (2,5,7),true,(9151/62500)⟩, ⟨areaIndex (2,4,5),true,(170047/500000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 10,[363, 3, 352],⟨areaIndex (1,2,3),true,(4852/15625)⟩⟩, .regular ⟨.polynomial 12,[3, 6, 339],⟨areaIndex (2,4,5),true,(8503/25000)⟩⟩,
   .regular ⟨.polynomial 32,[34],⟨areaIndex (2,5,9),false,(883013/1000000)⟩⟩, .regular ⟨.polynomial 15,[2],⟨areaIndex (1,2,5),true,(4852/15625)⟩⟩,
   .regular ⟨.polynomial 16,[18],⟨areaIndex (3,4,5),false,(15057/50000)⟩⟩, .regular ⟨.polynomial 17,[17],⟨areaIndex (2,4,5),false,(652707/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[4],⟨areaIndex (2,3,4),false,(16497/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[337, 354, 362, 370, 16, 19, 350],⟨areaIndex (3,4,7),true,(161299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[338, 355, 363, 371, 12, 33, 31],⟨areaIndex (3,7,8),true,(1947/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[337, 347, 25, 366, 372, 358, 19],⟨areaIndex (2,7,8),true,(99013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[3, 2, 359, 362, 16, 380, 378],⟨areaIndex (0,5,7),true,(133907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[4, 3, 360, 363, 7, 370, 24],⟨areaIndex (1,5,7),true,(354349/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(354349/1000000)⟩, ⟨areaIndex (0,5,7),true,(133907/1000000)⟩, ⟨areaIndex (2,7,8),true,(99013/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(1947/12500)⟩, ⟨areaIndex (3,4,7),true,(161299/1000000)⟩, ⟨areaIndex (2,3,4),false,(16497/25000)⟩,
   ⟨areaIndex (2,4,5),false,(652707/1000000)⟩, ⟨areaIndex (3,4,5),false,(15057/50000)⟩, ⟨areaIndex (1,2,5),true,(4852/15625)⟩,
   ⟨areaIndex (2,5,9),false,(883013/1000000)⟩, ⟨areaIndex (2,4,5),true,(8503/25000)⟩, ⟨areaIndex (1,2,3),true,(4852/15625)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 4, 361, 364, 26, 10],⟨areaIndex (2,5,7),true,(36607/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 5, 362, 365, 320, 359],⟨areaIndex (3,5,7),false,(319119/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 6, 363, 366, 8, 9],⟨areaIndex (4,5,7),false,(51117/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 351, 6, 357, 374, 3],⟨areaIndex (1,5,8),true,(17493/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 352, 7, 358, 30, 3],⟨areaIndex (2,5,8),true,(12317/100000)⟩⟩, .regular ⟨.polynomial 18,[7, 353],⟨areaIndex (2,3,5),true,(698863/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[370, 367, 10],⟨areaIndex (2,3,4),true,(347299/1000000)⟩⟩, .regular ⟨.polynomial 22,[21, 2, 357],⟨areaIndex (2,4,5),true,(2721/8000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 369, 372, 0, 13],⟨areaIndex (2,5,7),true,(146429/1000000)⟩⟩, .regular ⟨.polynomial 26,[380, 362, 24, 28, 7],⟨areaIndex (1,3,9),true,(27521/250000)⟩⟩,
   .regular ⟨.polynomial 28,[363, 18, 377, 4, 0, 1, 19],⟨areaIndex (1,3,7),true,(24913/200000)⟩⟩, .regular ⟨.polynomial 30,[23, 359, 380, 12, 390, 11, 8],⟨areaIndex (0,1,8),true,(74973/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(74973/500000)⟩, ⟨areaIndex (1,3,7),true,(24913/200000)⟩, ⟨areaIndex (1,3,9),true,(27521/250000)⟩,
   ⟨areaIndex (2,5,7),true,(146429/1000000)⟩, ⟨areaIndex (2,4,5),true,(2721/8000)⟩, ⟨areaIndex (2,3,4),true,(347299/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(698863/1000000)⟩, ⟨areaIndex (2,5,8),true,(12317/100000)⟩, ⟨areaIndex (1,5,8),true,(17493/125000)⟩,
   ⟨areaIndex (4,5,7),false,(51117/100000)⟩, ⟨areaIndex (3,5,7),false,(319119/500000)⟩, ⟨areaIndex (2,5,7),true,(36607/250000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 31,[0, 391, 381],⟨areaIndex (0,1,4),true,(167973/500000)⟩⟩, .regular ⟨.polynomial 10,[388, 2, 377],⟨areaIndex (1,2,3),true,(62113/200000)⟩⟩,
   .regular ⟨.polynomial 33,[1],⟨areaIndex (1,3,4),false,(332027/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[355, 365, 11, 384, 1, 8, 9],⟨areaIndex (2,3,8),true,(72101/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(72101/200000)⟩, ⟨areaIndex (1,3,4),false,(332027/500000)⟩, ⟨areaIndex (1,2,3),true,(62113/200000)⟩,
   ⟨areaIndex (0,1,4),true,(167973/500000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,4),false,(332027/500000)⟩, ⟨areaIndex (1,3,7),true,(24913/200000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(347299/1000000)⟩, ⟨areaIndex (2,3,8),true,(72101/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state29.contains) = true := by decide +kernel
  intro e he
  exact hb30 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpppppStage0
