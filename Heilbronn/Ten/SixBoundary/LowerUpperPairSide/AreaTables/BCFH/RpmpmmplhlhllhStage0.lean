module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rpmpmmpLHLHLLH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmplhlhllhStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((2761/20000),(140267/400000)), ((26973/250000),(568129/2000000)), ((33413/50000),(781547/1000000)), ((41839/100000),(1127541/2000000)), ((33413/50000),(781547/1000000)), ((1545591/2000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((39169/100000),(37073/62500)), ((189561/400000),(607317/1000000)), ((845329/2000000),(565759/1000000)), ((723183/1000000),(881007/1000000)), ((914453/1000000),(1)), ((2761/20000),(283431/1000000))]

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
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) true, Bracket.fact (3,5,8) false,
   Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (0,8,9) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(164467969133/400000000000)⟩, ⟨areaIndex (2,5,8),false,(20871535299/40000000000)⟩, ⟨areaIndex (2,4,8),false,(143553/400000)⟩,
   ⟨areaIndex (2,4,5),false,(781547/1000000)⟩, ⟨areaIndex (1,2,4),false,(134731/200000)⟩, ⟨areaIndex (0,4,5),false,(13473088733/20000000000)⟩,
   ⟨areaIndex (0,3,5),false,(17239/20000)⟩, ⟨areaIndex (0,2,8),false,(658758844429/1000000000000)⟩, ⟨areaIndex (0,2,5),false,(13473088733/20000000000)⟩,
   ⟨areaIndex (0,2,4),false,(781547/1000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(29151472567/100000000000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(102501/1000000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(218453/1000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(67617733593/125000000000)⟩,
   ⟨areaIndex (1,3,5),true,(2688485915381/4000000000000)⟩, ⟨areaIndex (1,2,7),true,(145656966351/800000000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(22302315007/125000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(482782489659/1000000000000)⟩,
   ⟨areaIndex (0,2,7),true,(8788238967/40000000000)⟩, ⟨areaIndex (0,2,4),true,(33413/50000)⟩, ⟨areaIndex (0,1,8),true,(121480003861/1000000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(231563503/1250000000)⟩, ⟨areaIndex (0,1,3),true,(2103705541/12500000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (164467969133/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (20871535299/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) true false
      [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (143553/400000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (781547/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (134731/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (13473088733/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (17239/20000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (658758844429/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (13473088733/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (781547/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,5) true true
      [((-1),[4, 5]), ((1),[3, 4]), ((1),[5]), ((-1),[])] (29151472567/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,8) true true
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (102501/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (218453/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (67617733593/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (2688485915381/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,7) true true
      [((-1),[2, 9]), ((1),[1, 9])] (145656966351/800000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (22302315007/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (482782489659/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (8788238967/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (33413/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (121480003861/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (231563503/1250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (2103705541/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,8) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨4,0,1,5,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,0,3,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,2,5,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 1 4 0 2 7 8

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 1 4 2 5 7 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 4 8 0 1 3 5

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (0,2,7,8)

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .affine (2,4,5,8)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (2,5,7,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (3,4,5,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (4,5,7,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .fan (3,4,5) 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,4,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def terms16 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation17 : Relation := .fan (0,4,5) 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨4,3,5,7,8⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 0 2 1 4 5 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   clause16_holds S hs,
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[30, 26, 15],⟨areaIndex (0,2,8),true,(81141/200000)⟩⟩, .regular ⟨.polynomial 1,[20, 16, 19, 18, 2],⟨areaIndex (2,4,7),true,(70981/500000)⟩⟩,
   .regular ⟨.polynomial 2,[36, 14, 30, 25, 7],⟨areaIndex (1,4,8),true,(100253/1000000)⟩⟩, .regular ⟨.polynomial 3,[32, 15, 31, 17, 8],⟨areaIndex (3,4,8),true,(53447/500000)⟩⟩,
   .regular ⟨.polynomial 4,[23, 15, 2, 16, 4],⟨areaIndex (2,4,8),true,(189081/1000000)⟩⟩, .regular ⟨.polynomial 5,[35, 2, 20, 39, 4, 27, 9],⟨areaIndex (0,7,8),true,(114279/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[23, 3, 21, 29, 22, 28, 10],⟨areaIndex (5,7,8),true,(25407/200000)⟩⟩, .regular ⟨.polynomial 7,[42, 19, 31, 35, 40, 3, 13],⟨areaIndex (1,4,8),true,(10221/100000)⟩⟩,
   .regular ⟨.polynomial 8,[38, 2, 23],⟨areaIndex (0,2,8),true,(53373/125000)⟩⟩, .regular ⟨.polynomial 9,[12, 4, 21],⟨areaIndex (2,5,8),false,(249733/500000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 25, 3],⟨areaIndex (2,5,7),false,(279431/1000000)⟩⟩, .regular ⟨.polynomial 10,[28, 26, 4],⟨areaIndex (2,5,8),true,(62607/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(62607/200000)⟩, ⟨areaIndex (2,5,7),false,(279431/1000000)⟩, ⟨areaIndex (2,5,8),false,(249733/500000)⟩,
   ⟨areaIndex (0,2,8),true,(53373/125000)⟩, ⟨areaIndex (1,4,8),true,(10221/100000)⟩, ⟨areaIndex (5,7,8),true,(25407/200000)⟩,
   ⟨areaIndex (0,7,8),true,(114279/1000000)⟩, ⟨areaIndex (2,4,8),true,(189081/1000000)⟩, ⟨areaIndex (3,4,8),true,(53447/500000)⟩,
   ⟨areaIndex (1,4,8),true,(100253/1000000)⟩, ⟨areaIndex (2,4,7),true,(70981/500000)⟩, ⟨areaIndex (0,2,8),true,(81141/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[8, 25, 24],⟨areaIndex (3,4,5),true,(146447/500000)⟩⟩, .regular ⟨.polynomial 12,[25, 24, 6],⟨areaIndex (4,5,7),true,(62607/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,2,4, false⟩,[21, 29, 8, 44, 45, 9],⟨areaIndex (2,4,7),true,(78701/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[20, 27, 42, 43, 24, 23],⟨areaIndex (0,2,8),false,(329379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[21, 28, 43, 44, 45, 3],⟨areaIndex (3,4,8),true,(26771/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[21, 2, 39, 42, 49, 8, 45],⟨areaIndex (0,7,8),true,(145761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[21, 4, 35, 3, 54, 52, 51],⟨areaIndex (0,1,7),true,(103977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[22, 31, 7, 14, 55, 53, 52],⟨areaIndex (0,1,8),true,(129949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[10, 13, 35, 37, 39, 15],⟨areaIndex (2,4,7),true,(41107/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[21, 14, 32, 33, 40, 0],⟨areaIndex (2,4,8),true,(97081/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, false⟩,[22, 15, 33, 34, 25, 11],⟨areaIndex (2,5,8),false,(122801/250000)⟩⟩, .regular ⟨.polynomial 0,[53, 5, 38],⟨areaIndex (0,2,8),true,(229233/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(229233/500000)⟩, ⟨areaIndex (2,5,8),false,(122801/250000)⟩, ⟨areaIndex (2,4,8),true,(97081/500000)⟩,
   ⟨areaIndex (2,4,7),true,(41107/250000)⟩, ⟨areaIndex (0,1,8),true,(129949/1000000)⟩, ⟨areaIndex (0,1,7),true,(103977/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(145761/1000000)⟩, ⟨areaIndex (3,4,8),true,(26771/250000)⟩, ⟨areaIndex (0,2,8),false,(329379/500000)⟩,
   ⟨areaIndex (2,4,7),true,(78701/500000)⟩, ⟨areaIndex (4,5,7),true,(62607/200000)⟩, ⟨areaIndex (3,4,5),true,(146447/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 13,[7, 37, 36],⟨areaIndex (3,4,5),true,(73271/250000)⟩⟩, .regular ⟨.polynomial 1,[44, 40, 3, 42, 2],⟨areaIndex (2,4,7),true,(42039/250000)⟩⟩,
   .regular ⟨.polynomial 3,[55, 38, 54, 1, 31],⟨areaIndex (3,4,8),true,(10711/100000)⟩⟩, .regular ⟨.polynomial 4,[46, 38, 1, 39, 27],⟨areaIndex (2,4,8),true,(39001/200000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 40, 56, 16, 30],⟨areaIndex (0,5,8),true,(7997/40000)⟩⟩, .regular ⟨.polynomial 6,[46, 21, 44, 52, 17, 51, 33],⟨areaIndex (5,7,8),true,(33001/250000)⟩⟩,
   .regular ⟨.polynomial 7,[65, 42, 54, 58, 63, 3, 36],⟨areaIndex (1,4,8),true,(102233/1000000)⟩⟩, .regular ⟨.polynomial 15,[59, 2, 43],⟨areaIndex (0,4,5),true,(15437/40000)⟩⟩,
   .regular ⟨.polynomial 10,[49, 47, 2],⟨areaIndex (2,5,8),true,(79501/250000)⟩⟩, .regular ⟨.polynomial 11,[6, 46, 45],⟨areaIndex (3,4,5),true,(29311/100000)⟩⟩,
   .regular ⟨.polynomial 16,[2],⟨areaIndex (0,2,5),true,(15437/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,2,5, false⟩,[19, 50, 17, 65, 0, 12],⟨areaIndex (2,5,7),false,(258689/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(258689/1000000)⟩, ⟨areaIndex (0,2,5),true,(15437/40000)⟩, ⟨areaIndex (3,4,5),true,(29311/100000)⟩,
   ⟨areaIndex (2,5,8),true,(79501/250000)⟩, ⟨areaIndex (0,4,5),true,(15437/40000)⟩, ⟨areaIndex (1,4,8),true,(102233/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(33001/250000)⟩, ⟨areaIndex (0,5,8),true,(7997/40000)⟩, ⟨areaIndex (2,4,8),true,(39001/200000)⟩,
   ⟨areaIndex (3,4,8),true,(10711/100000)⟩, ⟨areaIndex (2,4,7),true,(42039/250000)⟩, ⟨areaIndex (3,4,5),true,(73271/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[20, 51, 18, 66, 65, 57, 9],⟨areaIndex (3,4,7),true,(184781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[41, 11, 59, 62, 17, 13, 65],⟨areaIndex (0,7,8),true,(38169/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[41, 50, 5, 10, 74, 72, 71],⟨areaIndex (0,1,8),true,(26107/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[42, 51, 6, 11, 4, 7],⟨areaIndex (0,5,8),true,(25369/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[17, 10, 55, 57, 59, 12],⟨areaIndex (2,4,7),true,(33663/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[41, 11, 52, 53, 60, 0],⟨areaIndex (2,4,8),true,(195041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, false⟩,[42, 12, 53, 54, 45, 6],⟨areaIndex (2,5,8),false,(30407/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, false⟩,[43, 13, 54, 55, 9, 6],⟨areaIndex (3,4,8),true,(108091/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[74, 6, 59],⟨areaIndex (0,2,8),true,(465381/1000000)⟩⟩, .regular ⟨.polynomial 17,[73, 5, 57],⟨areaIndex (0,4,5),true,(48619/125000)⟩⟩,
   .regular ⟨.polynomial 13,[2, 59, 58],⟨areaIndex (3,4,5),true,(294091/1000000)⟩⟩, .regular ⟨.polynomial 1,[66, 62, 5, 64, 4],⟨areaIndex (2,4,7),true,(84973/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(84973/500000)⟩, ⟨areaIndex (3,4,5),true,(294091/1000000)⟩, ⟨areaIndex (0,4,5),true,(48619/125000)⟩,
   ⟨areaIndex (0,2,8),true,(465381/1000000)⟩, ⟨areaIndex (3,4,8),true,(108091/1000000)⟩, ⟨areaIndex (2,5,8),false,(30407/62500)⟩,
   ⟨areaIndex (2,4,8),true,(195041/1000000)⟩, ⟨areaIndex (2,4,7),true,(33663/200000)⟩, ⟨areaIndex (0,5,8),true,(25369/125000)⟩,
   ⟨areaIndex (0,1,8),true,(26107/200000)⟩, ⟨areaIndex (0,7,8),true,(38169/250000)⟩, ⟨areaIndex (3,4,7),true,(184781/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 4,[67, 59, 0, 60, 48],⟨areaIndex (2,4,8),true,(19541/100000)⟩⟩, .regular ⟨.polynomial 18,[2, 60, 12, 61, 49],⟨areaIndex (3,4,8),true,(108313/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[15, 62, 4, 17, 53],⟨areaIndex (0,5,8),true,(204183/1000000)⟩⟩, .regular ⟨.polynomial 6,[68, 20, 66, 74, 18, 73, 55],⟨areaIndex (5,7,8),true,(132693/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[87, 64, 76, 80, 85, 2, 58],⟨areaIndex (1,4,8),true,(102363/1000000)⟩⟩, .regular ⟨.polynomial 15,[81, 2, 65],⟨areaIndex (0,4,5),true,(390183/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[71, 69, 2],⟨areaIndex (2,5,8),true,(318693/1000000)⟩⟩, .regular ⟨.polynomial 11,[5, 68, 67],⟨areaIndex (3,4,5),true,(294313/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[2],⟨areaIndex (0,2,5),true,(390183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,2,5, false⟩,[41, 72, 19, 87, 0, 14],⟨areaIndex (2,5,7),false,(24999/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[42, 73, 20, 88, 87, 79, 8],⟨areaIndex (3,4,7),true,(37341/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[63, 11, 81, 84, 20, 14, 87],⟨areaIndex (0,7,8),true,(153877/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(153877/1000000)⟩, ⟨areaIndex (3,4,7),true,(37341/200000)⟩, ⟨areaIndex (2,5,7),false,(24999/100000)⟩,
   ⟨areaIndex (0,2,5),true,(390183/1000000)⟩, ⟨areaIndex (3,4,5),true,(294313/1000000)⟩, ⟨areaIndex (2,5,8),true,(318693/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(390183/1000000)⟩, ⟨areaIndex (1,4,8),true,(102363/1000000)⟩, ⟨areaIndex (5,7,8),true,(132693/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(204183/1000000)⟩, ⟨areaIndex (3,4,8),true,(108313/1000000)⟩, ⟨areaIndex (2,4,8),true,(19541/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[63, 72, 5, 11, 96, 94, 93],⟨areaIndex (0,1,8),true,(130617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[64, 73, 6, 12, 4, 7],⟨areaIndex (0,5,8),true,(41107/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[19, 10, 77, 79, 81, 13],⟨areaIndex (2,4,7),true,(5313/31250)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[63, 11, 74, 75, 82, 0],⟨areaIndex (2,4,8),true,(97713/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, false⟩,[64, 12, 75, 76, 67, 6],⟨areaIndex (2,5,8),false,(96909/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, false⟩,[65, 13, 76, 77, 9, 6],⟨areaIndex (3,4,8),true,(54399/500000)⟩⟩,
   .regular ⟨.polynomial 0,[96, 6, 81],⟨areaIndex (0,2,8),true,(233291/500000)⟩⟩, .regular ⟨.polynomial 17,[95, 5, 79],⟨areaIndex (0,4,5),true,(78307/200000)⟩⟩,
   .regular ⟨.polynomial 13,[2, 81, 80],⟨areaIndex (3,4,5),true,(147399/500000)⟩⟩, .regular ⟨.polynomial 1,[88, 84, 5, 86, 4],⟨areaIndex (2,4,7),true,(170709/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[89, 81, 0, 82, 70],⟨areaIndex (2,4,8),true,(195583/1000000)⟩⟩, .regular ⟨.polynomial 18,[2, 82, 12, 83, 71],⟨areaIndex (3,4,8),true,(27227/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(27227/250000)⟩, ⟨areaIndex (2,4,8),true,(195583/1000000)⟩, ⟨areaIndex (2,4,7),true,(170709/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(147399/500000)⟩, ⟨areaIndex (0,4,5),true,(78307/200000)⟩, ⟨areaIndex (0,2,8),true,(233291/500000)⟩,
   ⟨areaIndex (3,4,8),true,(54399/500000)⟩, ⟨areaIndex (2,5,8),false,(96909/200000)⟩, ⟨areaIndex (2,4,8),true,(97713/500000)⟩,
   ⟨areaIndex (2,4,7),true,(5313/31250)⟩, ⟨areaIndex (0,5,8),true,(41107/200000)⟩, ⟨areaIndex (0,1,8),true,(130617/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 19,[15, 84, 4, 17, 75],⟨areaIndex (0,5,8),true,(103043/500000)⟩⟩, .regular ⟨.polynomial 6,[90, 20, 88, 96, 18, 95, 77],⟨areaIndex (5,7,8),true,(66403/500000)⟩⟩,
   .regular ⟨.polynomial 7,[109, 86, 98, 102, 107, 2, 80],⟨areaIndex (1,4,8),true,(102427/1000000)⟩⟩, .regular ⟨.polynomial 15,[103, 2, 87],⟨areaIndex (0,4,5),true,(196043/500000)⟩⟩,
   .regular ⟨.polynomial 10,[93, 91, 2],⟨areaIndex (2,5,8),true,(159403/500000)⟩⟩, .regular ⟨.polynomial 11,[5, 90, 89],⟨areaIndex (3,4,5),true,(73727/250000)⟩⟩,
   .regular ⟨.polynomial 16,[2],⟨areaIndex (0,2,5),true,(196043/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,2,5, false⟩,[63, 94, 19, 109, 0, 14],⟨areaIndex (2,5,7),false,(61901/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[64, 95, 20, 110, 109, 101, 8],⟨areaIndex (3,4,7),true,(187277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[85, 11, 103, 106, 20, 14, 109],⟨areaIndex (0,7,8),true,(77053/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[85, 94, 5, 11, 118, 116, 115],⟨areaIndex (0,1,8),true,(13063/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[86, 95, 6, 12, 4, 7],⟨areaIndex (0,5,8),true,(103297/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(103297/500000)⟩, ⟨areaIndex (0,1,8),true,(13063/100000)⟩, ⟨areaIndex (0,7,8),true,(77053/500000)⟩,
   ⟨areaIndex (3,4,7),true,(187277/1000000)⟩, ⟨areaIndex (2,5,7),false,(61901/250000)⟩, ⟨areaIndex (0,2,5),true,(196043/500000)⟩,
   ⟨areaIndex (3,4,5),true,(73727/250000)⟩, ⟨areaIndex (2,5,8),true,(159403/500000)⟩, ⟨areaIndex (0,4,5),true,(196043/500000)⟩,
   ⟨areaIndex (1,4,8),true,(102427/1000000)⟩, ⟨areaIndex (5,7,8),true,(66403/500000)⟩, ⟨areaIndex (0,5,8),true,(103043/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[19, 10, 99, 101, 103, 13],⟨areaIndex (2,4,7),true,(8537/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[85, 11, 96, 97, 104, 0],⟨areaIndex (2,4,8),true,(19559/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, false⟩,[86, 12, 97, 98, 89, 6],⟨areaIndex (2,5,8),false,(96801/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, false⟩,[87, 13, 98, 99, 9, 6],⟨areaIndex (3,4,8),true,(54531/500000)⟩⟩,
   .regular ⟨.polynomial 0,[118, 6, 103],⟨areaIndex (0,2,8),true,(466811/1000000)⟩⟩, .regular ⟨.polynomial 17,[117, 5, 101],⟨areaIndex (0,4,5),true,(196297/500000)⟩⟩,
   .regular ⟨.polynomial 13,[2, 103, 102],⟨areaIndex (3,4,5),true,(147531/500000)⟩⟩, .regular ⟨.polynomial 1,[110, 106, 5, 108, 4],⟨areaIndex (2,4,7),true,(170931/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[111, 103, 0, 104, 92],⟨areaIndex (2,4,8),true,(195633/1000000)⟩⟩, .regular ⟨.polynomial 18,[2, 104, 12, 105, 93],⟨areaIndex (3,4,8),true,(109097/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[15, 106, 4, 17, 97],⟨areaIndex (0,5,8),true,(206801/1000000)⟩⟩, .regular ⟨.polynomial 6,[112, 20, 110, 118, 18, 117, 99],⟨areaIndex (5,7,8),true,(13283/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(13283/100000)⟩, ⟨areaIndex (0,5,8),true,(206801/1000000)⟩, ⟨areaIndex (3,4,8),true,(109097/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(195633/1000000)⟩, ⟨areaIndex (2,4,7),true,(170931/1000000)⟩, ⟨areaIndex (3,4,5),true,(147531/500000)⟩,
   ⟨areaIndex (0,4,5),true,(196297/500000)⟩, ⟨areaIndex (0,2,8),true,(466811/1000000)⟩, ⟨areaIndex (3,4,8),true,(54531/500000)⟩,
   ⟨areaIndex (2,5,8),false,(96801/200000)⟩, ⟨areaIndex (2,4,8),true,(19559/100000)⟩, ⟨areaIndex (2,4,7),true,(8537/50000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 7,[131, 108, 120, 124, 129, 2, 102],⟨areaIndex (1,4,8),true,(102447/1000000)⟩⟩, .regular ⟨.polynomial 15,[125, 2, 109],⟨areaIndex (0,4,5),true,(392801/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[115, 113, 2],⟨areaIndex (2,5,8),true,(31883/100000)⟩⟩, .regular ⟨.polynomial 11,[5, 112, 111],⟨areaIndex (3,4,5),true,(295097/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[2],⟨areaIndex (0,2,5),true,(392801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,2,5, false⟩,[85, 116, 19, 131, 0, 14],⟨areaIndex (2,5,7),false,(246997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[86, 117, 20, 132, 131, 123, 8],⟨areaIndex (3,4,7),true,(93717/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[107, 11, 125, 128, 20, 14, 131],⟨areaIndex (0,7,8),true,(154153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[107, 116, 5, 11, 3, 6],⟨areaIndex (0,5,8),true,(206983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[18, 9, 120, 122, 124, 12],⟨areaIndex (2,4,7),true,(8547/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[106, 10, 117, 118, 125, 0],⟨areaIndex (2,4,8),true,(39127/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, false⟩,[107, 11, 118, 119, 110, 5],⟨areaIndex (2,5,8),false,(120967/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(120967/250000)⟩, ⟨areaIndex (2,4,8),true,(39127/200000)⟩, ⟨areaIndex (2,4,7),true,(8547/50000)⟩,
   ⟨areaIndex (0,5,8),true,(206983/1000000)⟩, ⟨areaIndex (0,7,8),true,(154153/1000000)⟩, ⟨areaIndex (3,4,7),true,(93717/500000)⟩,
   ⟨areaIndex (2,5,7),false,(246997/1000000)⟩, ⟨areaIndex (0,2,5),true,(392801/1000000)⟩, ⟨areaIndex (3,4,5),true,(295097/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(31883/100000)⟩, ⟨areaIndex (0,4,5),true,(392801/1000000)⟩, ⟨areaIndex (1,4,8),true,(102447/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,4, false⟩,[108, 12, 119, 120, 8, 5],⟨areaIndex (3,4,8),true,(5457/50000)⟩⟩, .regular ⟨.polynomial 17,[137, 4, 121],⟨areaIndex (0,4,5),true,(392983/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[1, 123, 122],⟨areaIndex (3,4,5),true,(14757/50000)⟩⟩, .regular ⟨.polynomial 1,[130, 126, 4, 128, 3],⟨areaIndex (2,4,7),true,(42747/250000)⟩⟩,
   .regular ⟨.polynomial 4,[131, 123, 0, 124, 112],⟨areaIndex (2,4,8),true,(97823/500000)⟩⟩, .regular ⟨.polynomial 18,[2, 124, 10, 125, 113],⟨areaIndex (3,4,8),true,(2183/20000)⟩⟩,
   .regular ⟨.polynomial 19,[13, 126, 4, 15, 117],⟨areaIndex (0,5,8),true,(207057/1000000)⟩⟩, .regular ⟨.polynomial 6,[132, 18, 130, 138, 16, 137, 119],⟨areaIndex (5,7,8),true,(132837/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[151, 128, 140, 144, 149, 2, 122],⟨areaIndex (1,4,8),true,(102453/1000000)⟩⟩, .regular ⟨.polynomial 15,[145, 2, 129],⟨areaIndex (0,4,5),true,(393057/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[135, 133, 2],⟨areaIndex (2,5,8),true,(318837/1000000)⟩⟩, .regular ⟨.polynomial 11,[5, 132, 131],⟨areaIndex (3,4,5),true,(5903/20000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(5903/20000)⟩, ⟨areaIndex (2,5,8),true,(318837/1000000)⟩, ⟨areaIndex (0,4,5),true,(393057/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(102453/1000000)⟩, ⟨areaIndex (5,7,8),true,(132837/1000000)⟩, ⟨areaIndex (0,5,8),true,(207057/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(2183/20000)⟩, ⟨areaIndex (2,4,8),true,(97823/500000)⟩, ⟨areaIndex (2,4,7),true,(42747/250000)⟩,
   ⟨areaIndex (3,4,5),true,(14757/50000)⟩, ⟨areaIndex (0,4,5),true,(392983/1000000)⟩, ⟨areaIndex (3,4,8),true,(5457/50000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 16,[2],⟨areaIndex (0,2,5),true,(393057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,2,5, false⟩,[105, 136, 17, 151, 0, 13],⟨areaIndex (2,5,7),false,(246841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[106, 137, 18, 152, 151, 143, 8],⟨areaIndex (3,4,7),true,(93737/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[126, 135, 4, 10, 2, 5],⟨areaIndex (0,5,8),true,(207121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[16, 8, 139, 141, 143, 11],⟨areaIndex (2,4,7),true,(170991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[125, 9, 136, 137, 144, 0],⟨areaIndex (2,4,8),true,(195647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, false⟩,[126, 10, 137, 138, 129, 4],⟨areaIndex (2,5,8),false,(60479/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, false⟩,[127, 11, 138, 139, 7, 4],⟨areaIndex (3,4,8),true,(109161/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[156, 4, 140],⟨areaIndex (0,4,5),true,(393121/1000000)⟩⟩, .regular ⟨.polynomial 13,[1, 142, 141],⟨areaIndex (3,4,5),true,(295161/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[149, 145, 4, 147, 3],⟨areaIndex (2,4,7),true,(171003/1000000)⟩⟩, .regular ⟨.polynomial 4,[150, 142, 0, 143, 131],⟨areaIndex (2,4,8),true,(195649/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(195649/1000000)⟩, ⟨areaIndex (2,4,7),true,(171003/1000000)⟩, ⟨areaIndex (3,4,5),true,(295161/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(393121/1000000)⟩, ⟨areaIndex (3,4,8),true,(109161/1000000)⟩, ⟨areaIndex (2,5,8),false,(60479/125000)⟩,
   ⟨areaIndex (2,4,8),true,(195647/1000000)⟩, ⟨areaIndex (2,4,7),true,(170991/1000000)⟩, ⟨areaIndex (0,5,8),true,(207121/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(93737/500000)⟩, ⟨areaIndex (2,5,7),false,(246841/1000000)⟩, ⟨areaIndex (0,2,5),true,(393057/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 18,[2, 143, 9, 144, 132],⟨areaIndex (3,4,8),true,(27291/250000)⟩⟩, .regular ⟨.polynomial 19,[12, 145, 4, 14, 136],⟨areaIndex (0,5,8),true,(207147/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[151, 17, 149, 157, 15, 156, 138],⟨areaIndex (5,7,8),true,(66419/500000)⟩⟩, .regular ⟨.polynomial 7,[170, 147, 159, 163, 168, 2, 141],⟨areaIndex (1,4,8),true,(20491/200000)⟩⟩,
   .regular ⟨.polynomial 15,[164, 2, 148],⟨areaIndex (0,4,5),true,(393147/1000000)⟩⟩, .regular ⟨.polynomial 10,[154, 152, 2],⟨areaIndex (2,5,8),true,(159419/500000)⟩⟩,
   .regular ⟨.polynomial 12,[150, 149, 3],⟨areaIndex (4,5,7),true,(159419/500000)⟩⟩, .regular ⟨.polynomial 16,[2],⟨areaIndex (0,2,5),true,(393147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[143, 152, 2, 8, 0, 3],⟨areaIndex (0,5,8),true,(207169/1000000)⟩⟩, .regular ⟨.polynomial 17,[169, 0, 153],⟨areaIndex (0,4,5),true,(393169/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[2, 154, 0, 4, 145],⟨areaIndex (0,5,8),true,(103589/500000)⟩⟩, .regular ⟨.polynomial 20,[166, 173, 4, 179, 165, 3, 152],⟨areaIndex (1,5,7),true,(23679/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(23679/100000)⟩, ⟨areaIndex (0,5,8),true,(103589/500000)⟩, ⟨areaIndex (0,4,5),true,(393169/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(207169/1000000)⟩, ⟨areaIndex (0,2,5),true,(393147/1000000)⟩, ⟨areaIndex (4,5,7),true,(159419/500000)⟩,
   ⟨areaIndex (2,5,8),true,(159419/500000)⟩, ⟨areaIndex (0,4,5),true,(393147/1000000)⟩, ⟨areaIndex (1,4,8),true,(20491/200000)⟩,
   ⟨areaIndex (5,7,8),true,(66419/500000)⟩, ⟨areaIndex (0,5,8),true,(207147/1000000)⟩, ⟨areaIndex (3,4,8),true,(27291/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 6,[161, 8, 159, 167, 6, 166, 148],⟨areaIndex (5,7,8),true,(132839/1000000)⟩⟩, .regular ⟨.polynomial 12,[157, 156, 0],⟨areaIndex (4,5,7),true,(318839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[151, 158, 3, 174, 127, 168, 2],⟨areaIndex (1,7,8),true,(57183/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(57183/500000)⟩, ⟨areaIndex (4,5,7),true,(318839/1000000)⟩, ⟨areaIndex (5,7,8),true,(132839/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (1,2,4),false,(134731/200000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(57183/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(318839/1000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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
  have hsub : exported.all (state12.contains) = true := by decide +kernel
  intro e he
  exact hb13 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmplhlhllhStage0
