module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmpmmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmpmmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(582047/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((79249/250000),(881577/1000000)), ((67227/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((415111/1000000),(907/1000)), ((520297/1000000),(907/1000)), ((21133/200000),(666707/1000000)), ((383103/1000000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(119149/157000))]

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
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (0,3,7) true, Bracket.fact (0,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) true,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,7) false, Bracket.fact (4,7,9) true,
   Bracket.fact (5,8,9) false, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (1,5,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (5,7,9) false, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(830641751881/1000000000000)⟩, ⟨areaIndex (3,4,5),false,(569605039027/1000000000000)⟩, ⟨areaIndex (2,4,9),false,(26287417899/39250000000)⟩,
   ⟨areaIndex (1,4,9),false,(868977828237/1000000000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(98284231301/125000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(430394960973/1000000000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(465941334693/1000000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(187176732467/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(84996271703/250000000000)⟩,
   ⟨areaIndex (0,2,3),true,(14375809/62500000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (830641751881/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (569605039027/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (26287417899/39250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (868977828237/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (98284231301/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (430394960973/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (465941334693/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (187176732467/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (84996271703/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (14375809/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (15115950089/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (4,5,9) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (4,5,9) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,2,5,7,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨8,3,4,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 3 5 2 4 7 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 3 5 4 7 8 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 4 8 0 1 3 5

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 7 8 0 2 3 4

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,4,5,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,3,4,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,4,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,4,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,5,7,8)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (3,4,5,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (3,5,8,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def terms19 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[(1,3,5),(3,5,9)]), ((-1023/1000),[(1,3,5)]), ((-1023/1000),[(1,5,9)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms24 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[(0,2,3),(0,2,8)]), ((-1156/625),[(0,2,3)]), ((1156/625),[(2,3,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 3)
        (c := 4) (d := 8) (e := 0) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,8) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 8) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,4,8) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 8) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation27 : Relation := .fan (1,4,5) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,3,4) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,3,5) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,4,5) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (3,4,5) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨4,1,2,5,9⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨4,2,5,8,9⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨5,3,4,8,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨9,0,1,4,5⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨9,0,2,4,5⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨9,1,2,4,5⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 0 2 1 4 5 9

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 4 7 0 2 5 9

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 4 8 0 2 5 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 5 8 0 2 4 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 5 8 0 4 7 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   clause19_holds S hbox hs,
   clause20_holds S hbox hs,
   clause21_holds S hbox hs,
   clause22_holds S hbox hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 17, 14],⟨areaIndex (5,7,9),false,(322321/500000)⟩⟩, .regular ⟨.polynomial 1,[1, 14, 12],⟨areaIndex (4,5,8),false,(229321/500000)⟩⟩,
   .regular ⟨.polynomial 2,[33, 24, 32, 27, 3],⟨areaIndex (2,3,7),true,(115823/1000000)⟩⟩, .regular ⟨.polynomial 3,[44, 27, 40, 34, 10],⟨areaIndex (2,4,8),true,(153639/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[45, 20, 42, 31, 8],⟨areaIndex (2,4,5),true,(89131/250000)⟩⟩, .regular ⟨.polynomial 5,[0, 19, 33, 21, 7],⟨areaIndex (4,5,7),true,(72937/500000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 17, 22, 18, 5],⟨areaIndex (4,5,8),true,(24233/200000)⟩⟩, .regular ⟨.polynomial 7,[31, 18, 28, 20, 5],⟨areaIndex (3,8,9),true,(113147/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[36, 28, 22, 38, 35, 30, 9],⟨areaIndex (2,7,9),true,(5043/31250)⟩⟩, .regular ⟨.polynomial 9,[24, 29, 22, 31, 23, 30, 10],⟨areaIndex (7,8,9),true,(106289/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[55, 3, 42, 47, 54, 34, 16],⟨areaIndex (1,4,8),true,(24881/250000)⟩⟩, .regular ⟨.polynomial 11,[53, 26, 42, 46, 52, 30, 18],⟨areaIndex (2,7,8),true,(50209/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(50209/500000)⟩, ⟨areaIndex (1,4,8),true,(24881/250000)⟩, ⟨areaIndex (7,8,9),true,(106289/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(5043/31250)⟩, ⟨areaIndex (3,8,9),true,(113147/1000000)⟩, ⟨areaIndex (4,5,8),true,(24233/200000)⟩,
   ⟨areaIndex (4,5,7),true,(72937/500000)⟩, ⟨areaIndex (2,4,5),true,(89131/250000)⟩, ⟨areaIndex (2,4,8),true,(153639/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(115823/1000000)⟩, ⟨areaIndex (4,5,8),false,(229321/500000)⟩, ⟨areaIndex (5,7,9),false,(322321/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[49, 48, 5],⟨areaIndex (0,4,5),true,(61433/200000)⟩⟩, .regular ⟨.polynomial 13,[10, 41, 38],⟨areaIndex (2,3,4),true,(301823/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[10, 40, 7],⟨areaIndex (2,4,5),true,(91951/250000)⟩⟩, .regular ⟨.polynomial 15,[43, 6, 29],⟨areaIndex (2,4,9),true,(21711/62500)⟩⟩,
   .regular ⟨.polynomial 16,[42, 4, 28],⟨areaIndex (2,5,7),true,(143209/500000)⟩⟩, .regular ⟨.polynomial 17,[42, 39, 11],⟨areaIndex (3,4,5),true,(165937/500000)⟩⟩,
   .regular ⟨.polynomial 18,[39, 10, 29],⟨areaIndex (3,5,9),true,(299147/1000000)⟩⟩, .regular ⟨.polynomial 19,[4],⟨areaIndex (2,4,9),false,(158049/250000)⟩⟩,
   .regular ⟨.polynomial 19,[4],⟨areaIndex (2,4,5),false,(40789/62500)⟩⟩, .regular ⟨.polynomial 20,[37],⟨areaIndex (2,5,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 21,[45],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 22,[5],⟨areaIndex (3,5,9),false,(548263/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(548263/1000000)⟩, ⟨areaIndex (4,5,9),false,(787137/1000000)⟩, ⟨areaIndex (2,5,9),false,(153/500)⟩,
   ⟨areaIndex (2,4,5),false,(40789/62500)⟩, ⟨areaIndex (2,4,9),false,(158049/250000)⟩, ⟨areaIndex (3,5,9),true,(299147/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(165937/500000)⟩, ⟨areaIndex (2,5,7),true,(143209/500000)⟩, ⟨areaIndex (2,4,9),true,(21711/62500)⟩,
   ⟨areaIndex (2,4,5),true,(91951/250000)⟩, ⟨areaIndex (2,3,4),true,(301823/1000000)⟩, ⟨areaIndex (0,4,5),true,(61433/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.support 23 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [56, 0] ⟨areaIndex (1,5,9),true,(108113/500000)⟩, .regular ⟨.polynomial 24,[12],⟨areaIndex (0,2,5),true,(61433/200000)⟩⟩,
   .regular ⟨.polynomial 25,[8],⟨areaIndex (2,3,5),false,(334063/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[32, 20, 63, 64, 69, 13, 57],⟨areaIndex (2,3,8),true,(262637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[33, 21, 64, 65, 68, 56, 11],⟨areaIndex (2,7,8),true,(130889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,2, true⟩,[9, 43, 20, 57, 39, 37],⟨areaIndex (0,2,7),false,(362149/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,9, true⟩,[10, 44, 21, 58, 69, 34],⟨areaIndex (0,7,9),false,(607509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[11, 45, 22, 59, 10, 9],⟨areaIndex (2,5,7),false,(505629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, false⟩,[12, 46, 23, 60, 17, 48],⟨areaIndex (4,5,7),true,(78099/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[1, 45, 4, 59, 42, 3],⟨areaIndex (0,2,8),false,(77963/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,9, true⟩,[2, 46, 5, 60, 63, 15, 52],⟨areaIndex (3,8,9),true,(146363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[36, 2, 57, 60, 21, 65],⟨areaIndex (2,3,7),true,(119549/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(119549/1000000)⟩, ⟨areaIndex (3,8,9),true,(146363/1000000)⟩, ⟨areaIndex (0,2,8),false,(77963/125000)⟩,
   ⟨areaIndex (4,5,7),true,(78099/500000)⟩, ⟨areaIndex (2,5,7),false,(505629/1000000)⟩, ⟨areaIndex (0,7,9),false,(607509/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(362149/500000)⟩, ⟨areaIndex (2,7,8),true,(130889/1000000)⟩, ⟨areaIndex (2,3,8),true,(262637/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(334063/500000)⟩, ⟨areaIndex (0,2,5),true,(61433/200000)⟩, ⟨areaIndex (1,5,9),true,(108113/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,1,5, true⟩,[12, 47, 1, 57, 68, 11],⟨areaIndex (1,5,8),true,(115713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[13, 48, 2, 58, 10, 66],⟨areaIndex (2,3,8),false,(425687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[14, 49, 3, 59, 24, 17, 22],⟨areaIndex (2,4,8),false,(160549/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[15, 50, 4, 60, 21, 55],⟨areaIndex (4,5,8),true,(34803/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,9, false⟩,[16, 51, 5, 61, 63, 17],⟨areaIndex (4,8,9),false,(504323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,4,5, false⟩,[0, 31, 55, 56, 1, 57],⟨areaIndex (4,5,7),true,(80033/500000)⟩⟩,
   .support 26 ⟨areaIndex (0,2,3), areaIndex (0,2,8), areaIndex (2,3,8), (1156/625)⟩ [4, 8] ⟨areaIndex (0,2,3),false,(321133/500000)⟩, .regular ⟨.polynomial 27,[32, 6, 3],⟨areaIndex (1,4,5),true,(97313/250000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 72, 69],⟨areaIndex (2,3,4),true,(305549/1000000)⟩⟩, .regular ⟨.polynomial 29,[17, 71, 66],⟨areaIndex (2,3,5),true,(448637/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[42, 72, 6],⟨areaIndex (2,4,5),true,(210327/500000)⟩⟩, .regular ⟨.polynomial 31,[72, 69, 5],⟨areaIndex (3,4,5),true,(173033/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(173033/500000)⟩, ⟨areaIndex (2,4,5),true,(210327/500000)⟩, ⟨areaIndex (2,3,5),true,(448637/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(305549/1000000)⟩, ⟨areaIndex (1,4,5),true,(97313/250000)⟩, ⟨areaIndex (0,2,3),false,(321133/500000)⟩,
   ⟨areaIndex (4,5,7),true,(80033/500000)⟩, ⟨areaIndex (4,8,9),false,(504323/1000000)⟩, ⟨areaIndex (4,5,8),true,(34803/200000)⟩,
   ⟨areaIndex (2,4,8),false,(160549/500000)⟩, ⟨areaIndex (2,3,8),false,(425687/1000000)⟩, ⟨areaIndex (1,5,8),true,(115713/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 32,[94, 2, 22, 82, 5],⟨areaIndex (1,2,5),true,(109439/1000000)⟩⟩, .regular ⟨.polynomial 33,[23, 33, 88, 2, 27],⟨areaIndex (0,2,4),true,(7446/15625)⟩⟩,
   .regular ⟨.polynomial 33,[24, 34, 89, 3, 60],⟨areaIndex (2,5,9),true,(165411/1000000)⟩⟩, .regular ⟨.polynomial 34,[2, 35, 84, 4, 29],⟨areaIndex (1,2,4),true,(126041/500000)⟩⟩,
   .regular ⟨.polynomial 3,[2, 76, 89, 7, 59],⟨areaIndex (2,4,8),true,(51309/250000)⟩⟩, .regular ⟨.polynomial 35,[3, 13, 90, 6, 14],⟨areaIndex (0,4,5),true,(380091/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 70, 0, 38, 33],⟨areaIndex (0,4,9),true,(709069/1000000)⟩⟩, .regular ⟨.polynomial 4,[5, 71, 1, 39, 59],⟨areaIndex (2,4,5),true,(525777/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 72, 12, 40, 35],⟨areaIndex (1,4,9),true,(475253/1000000)⟩⟩, .regular ⟨.polynomial 5,[1, 71, 85, 73, 37],⟨areaIndex (4,5,7),true,(44859/250000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 74, 42, 18, 37],⟨areaIndex (4,8,9),true,(310871/1000000)⟩⟩, .regular ⟨.polynomial 38,[33, 11, 5, 13, 38],⟨areaIndex (0,3,5),true,(53021/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(53021/125000)⟩, ⟨areaIndex (4,8,9),true,(310871/1000000)⟩, ⟨areaIndex (4,5,7),true,(44859/250000)⟩,
   ⟨areaIndex (1,4,9),true,(475253/1000000)⟩, ⟨areaIndex (2,4,5),true,(525777/1000000)⟩, ⟨areaIndex (0,4,9),true,(709069/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(380091/1000000)⟩, ⟨areaIndex (2,4,8),true,(51309/250000)⟩, ⟨areaIndex (1,2,4),true,(126041/500000)⟩,
   ⟨areaIndex (2,5,9),true,(165411/1000000)⟩, ⟨areaIndex (0,2,4),true,(7446/15625)⟩, ⟨areaIndex (1,2,5),true,(109439/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[34, 76, 6, 9, 39],⟨areaIndex (0,5,9),true,(16919/40000)⟩⟩, .regular ⟨.polynomial 40,[1, 72, 0, 82, 37],⟨areaIndex (0,5,8),true,(71849/500000)⟩⟩,
   .regular ⟨.polynomial 41,[14, 73, 83, 78, 38],⟨areaIndex (4,5,8),true,(88211/500000)⟩⟩, .regular ⟨.polynomial 42,[106, 47, 8, 96, 66],⟨areaIndex (0,2,9),true,(113063/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[107, 80, 3, 7, 68],⟨areaIndex (1,5,9),true,(9429/31250)⟩⟩, .regular ⟨.polynomial 44,[1, 81, 4, 49, 43],⟨areaIndex (0,4,9),true,(736591/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[2, 82, 5, 50, 70],⟨areaIndex (2,5,9),true,(256093/1000000)⟩⟩, .regular ⟨.polynomial 44,[71, 45, 3, 83, 51],⟨areaIndex (0,5,9),false,(549423/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[101, 84, 3, 52, 46],⟨areaIndex (1,4,9),true,(553447/1000000)⟩⟩, .regular ⟨.polynomial 45,[72, 47, 102, 85, 53],⟨areaIndex (1,5,9),false,(144919/250000)⟩⟩,
   .regular ⟨.polynomial 46,[26, 6, 86, 116, 1, 44, 0],⟨areaIndex (0,2,4),true,(480529/1000000)⟩⟩, .regular ⟨.polynomial 47,[45, 85, 10, 99, 7, 13, 49],⟨areaIndex (0,4,7),true,(72051/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(72051/250000)⟩, ⟨areaIndex (0,2,4),true,(480529/1000000)⟩, ⟨areaIndex (1,5,9),false,(144919/250000)⟩,
   ⟨areaIndex (1,4,9),true,(553447/1000000)⟩, ⟨areaIndex (0,5,9),false,(549423/1000000)⟩, ⟨areaIndex (2,5,9),true,(256093/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(736591/1000000)⟩, ⟨areaIndex (1,5,9),true,(9429/31250)⟩, ⟨areaIndex (0,2,9),true,(113063/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(88211/500000)⟩, ⟨areaIndex (0,5,8),true,(71849/500000)⟩, ⟨areaIndex (0,5,9),true,(16919/40000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 48,[4, 33, 5, 109, 8, 9, 13],⟨areaIndex (0,2,5),false,(426721/1000000)⟩⟩, .regular ⟨.polynomial 48,[47, 14, 6, 110, 9, 10, 5],⟨areaIndex (2,4,8),true,(253451/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[3, 85, 58, 12, 10, 11, 78],⟨areaIndex (2,5,8),true,(130153/1000000)⟩⟩, .regular ⟨.polynomial 50,[3, 86, 89, 13, 9, 87, 44],⟨areaIndex (4,5,8),true,(178877/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[2, 1, 0],⟨areaIndex (2,4,5),true,(562481/1000000)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (0,4,5),false,(426721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,4, false⟩,[0, 2, 16, 115, 7, 1],⟨areaIndex (2,4,8),true,(16201/50000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(16201/50000)⟩, ⟨areaIndex (0,4,5),false,(426721/1000000)⟩, ⟨areaIndex (2,4,5),true,(562481/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(178877/1000000)⟩, ⟨areaIndex (2,5,8),true,(130153/1000000)⟩, ⟨areaIndex (2,4,8),true,(253451/1000000)⟩,
   ⟨areaIndex (0,2,5),false,(426721/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 0) (u := 40)
    (index := areaIndex (2,4,8)) (low := (16201/50000))
    (high := (160549/500000)) hb7
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmpmmpmStage0
