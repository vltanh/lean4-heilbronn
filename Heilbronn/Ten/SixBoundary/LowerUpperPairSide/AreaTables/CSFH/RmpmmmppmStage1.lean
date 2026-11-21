module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(721/1000)), ((21139/200000),(201211/500000)), ((440777/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(169843/200000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((89521/250000),(881851/1000000)), ((151981/1000000),(683183/1000000)), ((21133/200000),(77469/100000)), ((429139/1000000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(297513/500000))]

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
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(959007739/1000000000)⟩, ⟨areaIndex (2,3,4),false,(431571187/500000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(332736779101/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (959007739/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (431571187/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (332736779101/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .affine (0,4,7,9)

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (2,4,5,8)

def clause8 : Clause := [(relation8.index facts true).getD []]

def terms9 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause9 : Clause := [(terms9.index facts).getD []]

theorem clause9_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause9).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms10 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause10 : Clause := [(terms10.index facts).getD []]

theorem clause10_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause10).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms11 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation12 : Relation := .fan (0,8,9) 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .fan (2,3,4) 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .fan (2,4,5) 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,3,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   clause9_holds S hbox hs,
   clause10_holds S hs,
   clause11_holds S hs,
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 29, 8],⟨areaIndex (0,4,7),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 33, 8],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 25, 21],⟨areaIndex (3,5,7),false,(48313/62500)⟩⟩, .regular ⟨.polynomial 3,[27, 24, 26, 25, 4],⟨areaIndex (2,5,7),true,(26209/250000)⟩⟩,
   .regular ⟨.polynomial 4,[36, 12, 35, 13, 3],⟨areaIndex (4,8,9),true,(105441/1000000)⟩⟩, .regular ⟨.polynomial 5,[29, 11, 1, 18, 2],⟨areaIndex (2,5,8),true,(96107/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[37, 11, 35, 1, 4],⟨areaIndex (4,7,9),true,(26777/250000)⟩⟩, .regular ⟨.polynomial 7,[10, 36, 0],⟨areaIndex (0,4,7),false,(680029/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[28, 2, 18],⟨areaIndex (2,4,5),true,(282107/1000000)⟩⟩, .regular ⟨.polynomial 9,[0],⟨areaIndex (2,4,9),false,(717893/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[26],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 11,[2],⟨areaIndex (2,3,4),false,(717893/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(717893/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,4,9),false,(717893/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(282107/1000000)⟩, ⟨areaIndex (0,4,7),false,(680029/1000000)⟩, ⟨areaIndex (4,7,9),true,(26777/250000)⟩,
   ⟨areaIndex (2,5,8),true,(96107/1000000)⟩, ⟨areaIndex (4,8,9),true,(105441/1000000)⟩, ⟨areaIndex (2,5,7),true,(26209/250000)⟩,
   ⟨areaIndex (3,5,7),false,(48313/62500)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (0,4,7),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[4, 21, 42, 44, 43, 5],⟨areaIndex (4,8,9),true,(54779/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[16, 0, 41, 45, 16],⟨areaIndex (0,8,9),false,(677579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[17, 1, 42, 46, 18, 4],⟨areaIndex (2,8,9),false,(79439/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[1, 20, 44, 45, 49, 30, 29],⟨areaIndex (3,4,7),true,(118529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[2, 21, 45, 46, 47, 3],⟨areaIndex (4,7,9),true,(110291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[19, 28, 43, 44, 52, 50, 45],⟨areaIndex (0,7,8),true,(117573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 2, 39, 41, 57, 56, 55],⟨areaIndex (0,1,7),true,(104781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 3, 40, 42, 43, 10],⟨areaIndex (2,5,7),true,(2529/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 4, 41, 43, 9, 36],⟨areaIndex (3,5,7),false,(659957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[6, 26, 38, 39, 46, 36, 35],⟨areaIndex (3,4,7),true,(60109/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 28, 34, 35, 60, 58, 3],⟨areaIndex (0,1,8),true,(105687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 29, 35, 36, 47, 3],⟨areaIndex (2,5,8),true,(3613/31250)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(3613/31250)⟩, ⟨areaIndex (0,1,8),true,(105687/1000000)⟩, ⟨areaIndex (3,4,7),true,(60109/500000)⟩,
   ⟨areaIndex (3,5,7),false,(659957/1000000)⟩, ⟨areaIndex (2,5,7),true,(2529/20000)⟩, ⟨areaIndex (0,1,7),true,(104781/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(117573/1000000)⟩, ⟨areaIndex (4,7,9),true,(110291/1000000)⟩, ⟨areaIndex (3,4,7),true,(118529/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(79439/125000)⟩, ⟨areaIndex (0,8,9),false,(677579/1000000)⟩, ⟨areaIndex (4,8,9),true,(54779/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 0,[27, 53, 7],⟨areaIndex (0,4,7),false,(338423/500000)⟩⟩, .regular ⟨.polynomial 12,[7, 54, 30],⟨areaIndex (0,8,9),true,(303573/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[49, 47, 4],⟨areaIndex (2,3,4),true,(153109/500000)⟩⟩, .regular ⟨.polynomial 14,[47, 3, 37],⟨areaIndex (2,4,5),true,(18851/62500)⟩⟩,
   .regular ⟨.polynomial 3,[52, 49, 51, 0, 16],⟨areaIndex (2,5,7),true,(128977/1000000)⟩⟩, .regular ⟨.polynomial 4,[61, 12, 60, 38, 4],⟨areaIndex (4,8,9),true,(110511/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[54, 36, 1, 43, 9],⟨areaIndex (2,5,8),true,(28993/250000)⟩⟩, .regular ⟨.polynomial 6,[62, 36, 60, 1, 17],⟨areaIndex (4,7,9),true,(110421/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[35, 61, 0],⟨areaIndex (0,4,7),false,(169179/250000)⟩⟩, .regular ⟨.polynomial 8,[53, 2, 43],⟨areaIndex (2,4,5),true,(75493/250000)⟩⟩,
   .regular ⟨.polynomial 9,[0],⟨areaIndex (2,4,9),false,(174507/250000)⟩⟩, .regular ⟨.polynomial 11,[1],⟨areaIndex (2,3,4),false,(174507/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(174507/250000)⟩, ⟨areaIndex (2,4,9),false,(174507/250000)⟩, ⟨areaIndex (2,4,5),true,(75493/250000)⟩,
   ⟨areaIndex (0,4,7),false,(169179/250000)⟩, ⟨areaIndex (4,7,9),true,(110421/1000000)⟩, ⟨areaIndex (2,5,8),true,(28993/250000)⟩,
   ⟨areaIndex (4,8,9),true,(110511/1000000)⟩, ⟨areaIndex (2,5,7),true,(128977/1000000)⟩, ⟨areaIndex (2,4,5),true,(18851/62500)⟩,
   ⟨areaIndex (2,3,4),true,(153109/500000)⟩, ⟨areaIndex (0,8,9),true,(303573/1000000)⟩, ⟨areaIndex (0,4,7),false,(338423/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[3, 45, 18, 68, 67, 4],⟨areaIndex (4,8,9),true,(2211/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[40, 0, 11, 69, 40],⟨areaIndex (0,8,9),false,(676587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[41, 1, 12, 70, 42, 3],⟨areaIndex (2,8,9),false,(310091/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[1, 44, 68, 21, 70, 2],⟨areaIndex (4,7,9),true,(110589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[42, 51, 66, 67, 17, 73, 14],⟨areaIndex (0,7,8),true,(24499/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[5, 19, 62, 64, 80, 79, 78],⟨areaIndex (0,1,7),true,(105117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 20, 63, 65, 66, 8],⟨areaIndex (2,5,7),true,(26539/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 21, 64, 66, 32, 59],⟨areaIndex (3,5,7),false,(326463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[5, 49, 61, 62, 17, 59, 58],⟨areaIndex (3,4,7),true,(124973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 51, 57, 58, 83, 81, 3],⟨areaIndex (0,1,8),true,(105871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 52, 58, 59, 70, 3],⟨areaIndex (2,5,8),true,(471/4000)⟩⟩, .regular ⟨.polynomial 0,[50, 76, 7],⟨areaIndex (0,4,7),false,(169137/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(169137/250000)⟩, ⟨areaIndex (2,5,8),true,(471/4000)⟩, ⟨areaIndex (0,1,8),true,(105871/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(124973/1000000)⟩, ⟨areaIndex (3,5,7),false,(326463/500000)⟩, ⟨areaIndex (2,5,7),true,(26539/200000)⟩,
   ⟨areaIndex (0,1,7),true,(105117/1000000)⟩, ⟨areaIndex (0,7,8),true,(24499/200000)⟩, ⟨areaIndex (4,7,9),true,(110589/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(310091/500000)⟩, ⟨areaIndex (0,8,9),false,(676587/1000000)⟩, ⟨areaIndex (4,8,9),true,(2211/20000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 12,[7, 77, 53],⟨areaIndex (0,8,9),true,(61699/200000)⟩⟩, .regular ⟨.polynomial 13,[72, 70, 4],⟨areaIndex (2,3,4),true,(310973/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[70, 3, 60],⟨areaIndex (2,4,5),true,(243/800)⟩⟩, .regular ⟨.polynomial 3,[75, 72, 74, 0, 15],⟨areaIndex (2,5,7),true,(33233/250000)⟩⟩,
   .regular ⟨.polynomial 4,[84, 12, 83, 61, 4],⟨areaIndex (4,8,9),true,(553/5000)⟩⟩, .regular ⟨.polynomial 5,[77, 59, 1, 66, 9],⟨areaIndex (2,5,8),true,(14723/125000)⟩⟩,
   .regular ⟨.polynomial 6,[85, 59, 83, 1, 16],⟨areaIndex (4,7,9),true,(22119/200000)⟩⟩, .regular ⟨.polynomial 7,[58, 84, 0],⟨areaIndex (0,4,7),false,(338271/500000)⟩⟩,
   .regular ⟨.polynomial 15,[45, 2, 69],⟨areaIndex (2,3,8),false,(87027/125000)⟩⟩, .regular ⟨.polynomial 8,[77, 3, 67],⟨areaIndex (2,4,5),true,(37973/125000)⟩⟩,
   .regular ⟨.polynomial 9,[0],⟨areaIndex (2,4,9),false,(87027/125000)⟩⟩, .regular ⟨.polynomial 11,[1],⟨areaIndex (2,3,4),false,(87027/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(87027/125000)⟩, ⟨areaIndex (2,4,9),false,(87027/125000)⟩, ⟨areaIndex (2,4,5),true,(37973/125000)⟩,
   ⟨areaIndex (2,3,8),false,(87027/125000)⟩, ⟨areaIndex (0,4,7),false,(338271/500000)⟩, ⟨areaIndex (4,7,9),true,(22119/200000)⟩,
   ⟨areaIndex (2,5,8),true,(14723/125000)⟩, ⟨areaIndex (4,8,9),true,(553/5000)⟩, ⟨areaIndex (2,5,7),true,(33233/250000)⟩,
   ⟨areaIndex (2,4,5),true,(243/800)⟩, ⟨areaIndex (2,3,4),true,(310973/1000000)⟩, ⟨areaIndex (0,8,9),true,(61699/200000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[4, 69, 19, 92, 91, 5],⟨areaIndex (4,8,9),true,(55301/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[64, 0, 12, 93, 64],⟨areaIndex (0,8,9),false,(135307/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[65, 1, 13, 94, 66, 3],⟨areaIndex (2,8,9),false,(618787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[1, 68, 92, 22, 94, 2],⟨areaIndex (4,7,9),true,(27651/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[66, 75, 90, 91, 18, 97, 15],⟨areaIndex (0,7,8),true,(12317/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 20, 86, 88, 89, 7],⟨areaIndex (2,5,7),true,(133283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 21, 87, 89, 55, 82],⟨areaIndex (3,5,7),false,(130453/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[10, 79, 85, 90, 106, 105, 21],⟨areaIndex (0,1,7),true,(26293/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[5, 73, 85, 86, 18, 83, 82],⟨areaIndex (3,4,7),true,(393/3125)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 75, 81, 82, 107, 105, 1],⟨areaIndex (0,1,8),true,(26473/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 76, 82, 83, 94, 4],⟨areaIndex (2,5,8),true,(58977/500000)⟩⟩, .regular ⟨.polynomial 0,[74, 100, 7],⟨areaIndex (0,4,7),false,(676533/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(676533/1000000)⟩, ⟨areaIndex (2,5,8),true,(58977/500000)⟩, ⟨areaIndex (0,1,8),true,(26473/250000)⟩,
   ⟨areaIndex (3,4,7),true,(393/3125)⟩, ⟨areaIndex (0,1,7),true,(26293/250000)⟩, ⟨areaIndex (3,5,7),false,(130453/200000)⟩,
   ⟨areaIndex (2,5,7),true,(133283/1000000)⟩, ⟨areaIndex (0,7,8),true,(12317/100000)⟩, ⟨areaIndex (4,7,9),true,(27651/250000)⟩,
   ⟨areaIndex (2,8,9),false,(618787/1000000)⟩, ⟨areaIndex (0,8,9),false,(135307/200000)⟩, ⟨areaIndex (4,8,9),true,(55301/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 12,[7, 101, 77],⟨areaIndex (0,8,9),true,(30917/100000)⟩⟩, .regular ⟨.polynomial 13,[96, 94, 4],⟨areaIndex (2,3,4),true,(3897/12500)⟩⟩,
   .regular ⟨.polynomial 14,[94, 3, 84],⟨areaIndex (2,4,5),true,(151977/500000)⟩⟩, .regular ⟨.polynomial 3,[99, 96, 98, 0, 15],⟨areaIndex (2,5,7),true,(26661/200000)⟩⟩,
   .regular ⟨.polynomial 4,[108, 12, 107, 85, 4],⟨areaIndex (4,8,9),true,(22121/200000)⟩⟩, .regular ⟨.polynomial 5,[101, 83, 1, 90, 10],⟨areaIndex (2,5,8),true,(117957/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[67, 0, 91],⟨areaIndex (2,3,8),false,(696043/1000000)⟩⟩, .regular ⟨.polynomial 8,[99, 1, 89],⟨areaIndex (2,4,5),true,(303957/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[0],⟨areaIndex (2,4,9),false,(696043/1000000)⟩⟩, .regular ⟨.polynomial 11,[1],⟨areaIndex (2,3,4),false,(696043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[85, 5, 9, 114, 86, 1],⟨areaIndex (2,8,9),false,(309327/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[85, 94, 109, 110, 13, 116, 10],⟨areaIndex (0,7,8),true,(61631/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(61631/500000)⟩, ⟨areaIndex (2,8,9),false,(309327/500000)⟩, ⟨areaIndex (2,3,4),false,(696043/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(696043/1000000)⟩, ⟨areaIndex (2,4,5),true,(303957/1000000)⟩, ⟨areaIndex (2,3,8),false,(696043/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(117957/1000000)⟩, ⟨areaIndex (4,8,9),true,(22121/200000)⟩, ⟨areaIndex (2,5,7),true,(26661/200000)⟩,
   ⟨areaIndex (2,4,5),true,(151977/500000)⟩, ⟨areaIndex (2,3,4),true,(3897/12500)⟩, ⟨areaIndex (0,8,9),true,(30917/100000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[2, 15, 105, 107, 108, 4],⟨areaIndex (2,5,7),true,(133339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[3, 16, 106, 108, 74, 101],⟨areaIndex (3,5,7),false,(326101/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[7, 98, 104, 109, 125, 124, 16],⟨areaIndex (0,1,7),true,(105177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[4, 92, 104, 105, 13, 102, 101],⟨areaIndex (3,4,7),true,(25177/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 94, 100, 101, 126, 124, 1],⟨areaIndex (0,1,8),true,(52947/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 95, 101, 102, 113, 4],⟨areaIndex (2,5,8),true,(117973/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 119, 95],⟨areaIndex (0,8,9),true,(154631/500000)⟩⟩, .regular ⟨.polynomial 13,[114, 112, 3],⟨areaIndex (2,3,4),true,(62377/200000)⟩⟩,
   .regular ⟨.polynomial 14,[112, 2, 102],⟨areaIndex (2,4,5),true,(303973/1000000)⟩⟩, .regular ⟨.polynomial 9,[0],⟨areaIndex (2,4,9),false,(696027/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[1],⟨areaIndex (2,3,4),false,(696027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[98, 18, 4, 127, 99, 1],⟨areaIndex (2,8,9),false,(309321/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(309321/500000)⟩, ⟨areaIndex (2,3,4),false,(696027/1000000)⟩, ⟨areaIndex (2,4,9),false,(696027/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(303973/1000000)⟩, ⟨areaIndex (2,3,4),true,(62377/200000)⟩, ⟨areaIndex (0,8,9),true,(154631/500000)⟩,
   ⟨areaIndex (2,5,8),true,(117973/1000000)⟩, ⟨areaIndex (0,1,8),true,(52947/500000)⟩, ⟨areaIndex (3,4,7),true,(25177/200000)⟩,
   ⟨areaIndex (0,1,7),true,(105177/1000000)⟩, ⟨areaIndex (3,5,7),false,(326101/500000)⟩, ⟨areaIndex (2,5,7),true,(133339/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[98, 107, 122, 123, 7, 129, 5],⟨areaIndex (0,7,8),true,(61637/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[2, 9, 118, 120, 121, 4],⟨areaIndex (2,5,7),true,(4167/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[3, 10, 119, 121, 87, 114],⟨areaIndex (3,5,7),false,(163049/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[3, 104, 116, 117, 7, 114, 113],⟨areaIndex (3,4,7),true,(7869/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 106, 112, 113, 124, 2],⟨areaIndex (2,5,8),true,(4719/40000)⟩⟩, .regular ⟨.polynomial 12,[4, 130, 106],⟨areaIndex (0,8,9),true,(154637/500000)⟩⟩,
   .regular ⟨.polynomial 13,[125, 123, 2],⟨areaIndex (2,3,4),true,(9747/31250)⟩⟩, .regular ⟨.polynomial 14,[123, 2, 113],⟨areaIndex (2,4,5),true,(12159/40000)⟩⟩,
   .regular ⟨.polynomial 9,[0],⟨areaIndex (2,4,9),false,(27841/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[108, 28, 3, 137, 109, 0],⟨areaIndex (2,8,9),false,(7733/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 111, 123, 124, 3, 121, 120],⟨areaIndex (3,4,7),true,(125907/1000000)⟩⟩, .regular ⟨.polynomial 13,[130, 128, 0],⟨areaIndex (2,3,4),true,(311907/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(311907/1000000)⟩, ⟨areaIndex (3,4,7),true,(125907/1000000)⟩, ⟨areaIndex (2,8,9),false,(7733/12500)⟩,
   ⟨areaIndex (2,4,9),false,(27841/40000)⟩, ⟨areaIndex (2,4,5),true,(12159/40000)⟩, ⟨areaIndex (2,3,4),true,(9747/31250)⟩,
   ⟨areaIndex (0,8,9),true,(154637/500000)⟩, ⟨areaIndex (2,5,8),true,(4719/40000)⟩, ⟨areaIndex (3,4,7),true,(7869/62500)⟩,
   ⟨areaIndex (3,5,7),false,(163049/250000)⟩, ⟨areaIndex (2,5,7),true,(4167/31250)⟩, ⟨areaIndex (0,7,8),true,(61637/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[2, 113, 125, 126, 0, 123, 122],⟨areaIndex (3,4,7),true,(31477/250000)⟩⟩, .regular ⟨.polynomial 13,[132, 130, 0],⟨areaIndex (2,3,4),true,(77977/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(77977/250000)⟩, ⟨areaIndex (3,4,7),true,(31477/250000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(77977/250000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state9.contains) = true := by decide +kernel
  intro e he
  exact hb10 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmStage1
