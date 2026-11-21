module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_FH/rpmmmpmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RpmmmpmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((60181/500000),(73251/250000)), ((4229/40000),(121561/250000)), ((497841/1000000),(21957/25000)), ((415979/1000000),(176777/200000)), ((4229/40000),(146799/250000)), ((125759/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((53227/125000),(907/1000)), ((13569/40000),(171233/200000)), ((7949/40000),(7847/12500)), ((8459/15625),(907/1000)), ((71/100),(1)), ((120367/1000000),(544069/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) false, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,3,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(15943827/20000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,5),false,(137020880543/250000000000)⟩,
   ⟨areaIndex (2,3,4),false,(42437222533/50000000000)⟩, ⟨areaIndex (1,4,9),false,(35771/40000)⟩, ⟨areaIndex (1,3,4),false,(35771/40000)⟩,
   ⟨areaIndex (1,2,4),false,(154511/200000)⟩, ⟨areaIndex (1,2,3),false,(27313991047/40000000000)⟩, ⟨areaIndex (0,3,4),false,(33935355707/40000000000)⟩,
   ⟨areaIndex (0,2,4),false,(105405568449/125000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(10664389451/25000000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(115176264023/250000000000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,5,9),true,(932017/6250000)⟩,
   ⟨areaIndex (0,4,9),true,(17727139813/50000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,4),true,(23934340221/62500000000)⟩, ⟨areaIndex (0,2,3),true,(267532262897/1000000000000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(4229/40000)⟩,
   ⟨areaIndex (0,1,3),true,(6064644293/40000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (15943827/20000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (137020880543/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (42437222533/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (35771/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (35771/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (154511/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (27313991047/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (33935355707/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (105405568449/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (10664389451/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (115176264023/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,9) false true
      [((-1),[5, 12]), ((1),[0, 12])] (932017/6250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (17727139813/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (23934340221/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (267532262897/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (4229/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (6064644293/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 0 3 4 5 7 9

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 0 4 3 5 8 9

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 3 5 0 2 4 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 3 5 0 4 7 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 3 5 1 2 4 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 3 5 1 4 7 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 4 7 2 3 5 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 4 9 0 3 5 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 7 9 0 2 3 4

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,3,5,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,4,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (1,2,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,4,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (2,3,4,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,4,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (3,4,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (3,4,7,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (3,5,7,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (4,5,8,9)

def clause23 : Clause := [(relation23.index facts false).getD []]

def terms24 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((879633/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((879633/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[(1,3,4),(3,4,9)]), ((-20164/15625),[(1,3,4)]), ((-20164/15625),[(1,4,9)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 4) (b := 1)
        (c := 2) (d := 9) (e := 3) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (38/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation31 : Relation := .fan (0,3,5) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,4,9) 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (2,3,4) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (2,3,8) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (2,4,5) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (3,4,5) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (3,4,9) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (3,8,9) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨0,1,3,5,9⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 1 4 3 5 8 9

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 3 5 1 4 8 9

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 7 9 1 2 3 4

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (0,2,4,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (1,3,7,8)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (1,4,8,9)

def clause50 : Clause := [(relation50.index facts true).getD []]

def terms51 : SignedPoly := [((1),[(1,3,5),(3,5,9)]), ((-1023/1000),[(1,3,5)]), ((-1023/1000),[(1,5,9)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation52 : Relation := .fan (0,2,4) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (1,4,9) 8

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 0 4 2 3 5 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 3 5 2 4 7 9

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 3 5 0 7 8 9

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 5 8 0 3 4 9

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 5 8 0 2 3 4

def clause59 : Clause := [(relation59.index facts false).getD []]

def terms60 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause60 : Clause := [(terms60.index facts).getD []]

theorem clause60_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause60).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms60 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms60,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   clause24_holds S hbox hs,
   clause25_holds S hbox hs,
   clause26_holds S hbox hs,
   clause27_holds S hbox hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   clause51_holds S hs,
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   clause60_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 43, 24],⟨areaIndex (0,3,8),false,(41399/62500)⟩⟩, .regular ⟨.polynomial 1,[51, 24, 49, 31, 4],⟨areaIndex (0,3,9),true,(163987/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[50, 21, 48, 26, 1],⟨areaIndex (3,4,7),true,(3453/31250)⟩⟩, .regular ⟨.polynomial 3,[41, 31, 38, 37, 9],⟨areaIndex (3,4,8),true,(117129/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[37, 19, 33, 25, 6],⟨areaIndex (2,5,8),true,(119723/1000000)⟩⟩, .regular ⟨.polynomial 5,[21, 3, 17, 52, 19, 51, 13],⟨areaIndex (5,7,9),true,(14387/125000)⟩⟩,
   .regular ⟨.polynomial 6,[27, 48, 23, 51, 26, 49, 14],⟨areaIndex (5,8,9),true,(100033/1000000)⟩⟩, .regular ⟨.polynomial 7,[56, 28, 35, 54, 50, 40, 9],⟨areaIndex (0,2,8),true,(184703/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[52, 29, 21, 55, 51, 30, 10],⟨areaIndex (0,7,8),true,(110463/1000000)⟩⟩, .regular ⟨.polynomial 9,[49, 30, 37, 46, 44, 42, 11],⟨areaIndex (1,2,8),true,(197897/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[46, 31, 23, 47, 45, 32, 12],⟨areaIndex (1,7,8),true,(28259/200000)⟩⟩, .regular ⟨.polynomial 11,[44, 23, 38, 8, 41, 27, 11],⟨areaIndex (2,4,7),true,(47601/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(47601/500000)⟩, ⟨areaIndex (1,7,8),true,(28259/200000)⟩, ⟨areaIndex (1,2,8),true,(197897/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(110463/1000000)⟩, ⟨areaIndex (0,2,8),true,(184703/1000000)⟩, ⟨areaIndex (5,8,9),true,(100033/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(14387/125000)⟩, ⟨areaIndex (2,5,8),true,(119723/1000000)⟩, ⟨areaIndex (3,4,8),true,(117129/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(3453/31250)⟩, ⟨areaIndex (0,3,9),true,(163987/1000000)⟩, ⟨areaIndex (0,3,8),false,(41399/62500)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[59, 24, 34, 54, 58, 26, 13],⟨areaIndex (0,5,7),true,(24457/200000)⟩⟩, .regular ⟨.polynomial 13,[63, 25, 61, 39, 62, 31, 16],⟨areaIndex (0,7,9),true,(147319/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[60, 1, 36],⟨areaIndex (0,3,5),true,(61657/200000)⟩⟩, .regular ⟨.polynomial 15,[58, 6, 28],⟨areaIndex (0,4,7),true,(296463/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 51, 44],⟨areaIndex (1,2,4),true,(383897/1000000)⟩⟩, .regular ⟨.polynomial 17,[52, 6, 30],⟨areaIndex (1,4,7),true,(65459/200000)⟩⟩,
   .regular ⟨.polynomial 18,[50, 6, 15],⟨areaIndex (2,3,4),true,(149349/500000)⟩⟩, .regular ⟨.polynomial 19,[47, 14, 34],⟨areaIndex (2,4,5),true,(305723/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[16, 41, 35],⟨areaIndex (3,4,5),true,(303129/1000000)⟩⟩, .regular ⟨.polynomial 21,[18, 39, 33],⟨areaIndex (3,4,9),true,(18531/62500)⟩⟩,
   .regular ⟨.polynomial 22,[44, 40, 16],⟨areaIndex (3,5,9),true,(37637/125000)⟩⟩, .regular ⟨.polynomial 23,[38, 34, 16],⟨areaIndex (4,5,9),true,(286033/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(286033/1000000)⟩, ⟨areaIndex (3,5,9),true,(37637/125000)⟩, ⟨areaIndex (3,4,9),true,(18531/62500)⟩,
   ⟨areaIndex (3,4,5),true,(303129/1000000)⟩, ⟨areaIndex (2,4,5),true,(305723/1000000)⟩, ⟨areaIndex (2,3,4),true,(149349/500000)⟩,
   ⟨areaIndex (1,4,7),true,(65459/200000)⟩, ⟨areaIndex (1,2,4),true,(383897/1000000)⟩, ⟨areaIndex (0,4,7),true,(296463/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(61657/200000)⟩, ⟨areaIndex (0,7,9),true,(147319/1000000)⟩, ⟨areaIndex (0,5,7),true,(24457/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[72],⟨areaIndex (0,1,3),false,(153/500)⟩⟩, .regular ⟨.polynomial 25,[63],⟨areaIndex (0,1,4),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 26,[2],⟨areaIndex (3,4,9),false,(371/625)⟩⟩, .regular ⟨.polynomial 26,[5],⟨areaIndex (4,5,9),false,(583137/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[7],⟨areaIndex (3,5,9),false,(72063/125000)⟩⟩, .support 28 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [27, 4] ⟨areaIndex (1,3,9),true,(22987/200000)⟩,
   .regular ⟨.polynomial 29,[10],⟨areaIndex (2,3,4),false,(694277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,3, true⟩,[40, 59, 74, 23, 81, 39],⟨areaIndex (0,3,8),false,(126349/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[41, 60, 75, 24, 18, 58, 44],⟨areaIndex (7,8,9),true,(9899/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[41, 30, 17, 79, 87, 71],⟨areaIndex (1,3,7),true,(95823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[2, 53, 25, 80, 82, 30],⟨areaIndex (3,4,7),true,(119407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,3, true⟩,[41, 63, 70, 25, 89, 85, 43],⟨areaIndex (0,3,8),false,(593671/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(593671/1000000)⟩, ⟨areaIndex (3,4,7),true,(119407/1000000)⟩, ⟨areaIndex (1,3,7),true,(95823/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(9899/100000)⟩, ⟨areaIndex (0,3,8),false,(126349/200000)⟩, ⟨areaIndex (2,3,4),false,(694277/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(22987/200000)⟩, ⟨areaIndex (3,5,9),false,(72063/125000)⟩, ⟨areaIndex (4,5,9),false,(583137/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(371/625)⟩, ⟨areaIndex (0,1,4),false,(153/500)⟩, ⟨areaIndex (0,1,3),false,(153/500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[42, 64, 71, 26, 74, 17],⟨areaIndex (3,4,8),true,(239/2000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[42, 2, 19, 3, 89, 22, 82],⟨areaIndex (0,5,7),true,(171791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[40, 53, 59, 1, 71, 18],⟨areaIndex (2,5,8),true,(62129/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[12, 51, 57, 4, 70, 67, 64],⟨areaIndex (2,7,8),true,(6107/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, true⟩,[11, 34, 58, 62, 42, 12],⟨areaIndex (4,5,7),false,(482069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[0, 51, 54, 56, 83, 82, 27],⟨areaIndex (0,8,9),true,(46911/250000)⟩⟩,
   .support 30 ⟨areaIndex (1,3,4), areaIndex (3,4,9), areaIndex (1,4,9), (20164/15625)⟩ [80, 15] ⟨areaIndex (1,4,9),true,(14991/40000)⟩, .regular ⟨.polynomial 31,[89, 5, 65],⟨areaIndex (0,3,5),true,(357791/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[87, 2, 55],⟨areaIndex (0,4,9),true,(93411/250000)⟩⟩, .regular ⟨.polynomial 33,[77, 33, 10],⟨areaIndex (2,3,4),true,(307609/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[78, 6, 65],⟨areaIndex (2,3,8),true,(15407/50000)⟩⟩, .regular ⟨.polynomial 35,[75, 8, 62],⟨areaIndex (2,4,5),true,(155129/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(155129/500000)⟩, ⟨areaIndex (2,3,8),true,(15407/50000)⟩, ⟨areaIndex (2,3,4),true,(307609/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(93411/250000)⟩, ⟨areaIndex (0,3,5),true,(357791/1000000)⟩, ⟨areaIndex (1,4,9),true,(14991/40000)⟩,
   ⟨areaIndex (0,8,9),true,(46911/250000)⟩, ⟨areaIndex (4,5,7),false,(482069/1000000)⟩, ⟨areaIndex (2,7,8),true,(6107/50000)⟩,
   ⟨areaIndex (2,5,8),true,(62129/500000)⟩, ⟨areaIndex (0,5,7),true,(171791/1000000)⟩, ⟨areaIndex (3,4,8),true,(239/2000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 36,[11, 69, 63],⟨areaIndex (3,4,5),true,(611/2000)⟩⟩, .regular ⟨.polynomial 37,[14, 67, 61],⟨areaIndex (3,4,9),true,(305407/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[69, 68, 17],⟨areaIndex (3,8,9),true,(28499/100000)⟩⟩, .regular ⟨.polynomial 39,[106, 7, 103, 101, 26],⟨areaIndex (0,2,5),true,(190049/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[104, 50, 103, 8, 27],⟨areaIndex (0,5,9),true,(158579/1000000)⟩⟩, .regular ⟨.polynomial 41,[36, 23, 92, 91, 57],⟨areaIndex (1,2,3),true,(15189/125000)⟩⟩,
   .regular ⟨.polynomial 42,[108, 19, 100, 92, 62],⟨areaIndex (1,3,7),true,(19483/200000)⟩⟩, .regular ⟨.polynomial 1,[105, 5, 103, 85, 24],⟨areaIndex (0,3,9),true,(26331/125000)⟩⟩,
   .regular ⟨.polynomial 2,[104, 75, 102, 19, 20],⟨areaIndex (3,4,7),true,(31859/250000)⟩⟩, .regular ⟨.polynomial 43,[110, 8, 102, 95, 65],⟨areaIndex (1,4,5),true,(114147/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[96, 86, 93, 12, 64],⟨areaIndex (3,4,8),true,(120573/1000000)⟩⟩, .regular ⟨.polynomial 4,[92, 74, 11, 80, 61],⟨areaIndex (2,5,8),true,(125027/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(125027/1000000)⟩, ⟨areaIndex (3,4,8),true,(120573/1000000)⟩, ⟨areaIndex (1,4,5),true,(114147/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(31859/250000)⟩, ⟨areaIndex (0,3,9),true,(26331/125000)⟩, ⟨areaIndex (1,3,7),true,(19483/200000)⟩,
   ⟨areaIndex (1,2,3),true,(15189/125000)⟩, ⟨areaIndex (0,5,9),true,(158579/1000000)⟩, ⟨areaIndex (0,2,5),true,(190049/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(28499/100000)⟩, ⟨areaIndex (3,4,9),true,(305407/1000000)⟩, ⟨areaIndex (3,4,5),true,(611/2000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 44,[90, 36, 87, 10, 31],⟨areaIndex (2,4,9),true,(95409/1000000)⟩⟩, .regular ⟨.polynomial 5,[77, 5, 73, 17, 37, 107, 69],⟨areaIndex (5,7,9),true,(139849/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[83, 19, 11, 4, 39, 97, 67],⟨areaIndex (5,8,9),true,(106663/1000000)⟩⟩, .regular ⟨.polynomial 7,[112, 84, 91, 19, 106, 96, 65],⟨areaIndex (0,2,8),true,(24759/125000)⟩⟩,
   .regular ⟨.polynomial 8,[48, 85, 77, 20, 107, 86, 66],⟨areaIndex (0,7,8),true,(25359/200000)⟩⟩, .regular ⟨.polynomial 9,[48, 86, 93, 102, 100, 98, 67],⟨areaIndex (1,2,8),true,(13481/62500)⟩⟩,
   .regular ⟨.polynomial 10,[48, 87, 79, 103, 101, 88, 68],⟨areaIndex (1,7,8),true,(149489/1000000)⟩⟩, .regular ⟨.polynomial 46,[102, 44, 78, 104, 24, 88, 69],⟨areaIndex (1,8,9),true,(24107/125000)⟩⟩,
   .regular ⟨.polynomial 11,[101, 80, 95, 11, 98, 84, 39],⟨areaIndex (2,4,7),true,(134379/1000000)⟩⟩, .regular ⟨.polynomial 13,[119, 81, 117, 95, 118, 87, 38],⟨areaIndex (0,7,9),true,(2814/15625)⟩⟩,
   .regular ⟨.polynomial 47,[16, 82, 108, 96, 53, 88, 39],⟨areaIndex (1,7,9),true,(160663/1000000)⟩⟩, .regular ⟨.polynomial 48,[7, 114, 99],⟨areaIndex (0,2,4),true,(48009/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(48009/125000)⟩, ⟨areaIndex (1,7,9),true,(160663/1000000)⟩, ⟨areaIndex (0,7,9),true,(2814/15625)⟩,
   ⟨areaIndex (2,4,7),true,(134379/1000000)⟩, ⟨areaIndex (1,8,9),true,(24107/125000)⟩, ⟨areaIndex (1,7,8),true,(149489/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(13481/62500)⟩, ⟨areaIndex (0,7,8),true,(25359/200000)⟩, ⟨areaIndex (0,2,8),true,(24759/125000)⟩,
   ⟨areaIndex (5,8,9),true,(106663/1000000)⟩, ⟨areaIndex (5,7,9),true,(139849/1000000)⟩, ⟨areaIndex (2,4,9),true,(95409/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 15,[115, 7, 85],⟨areaIndex (0,4,7),true,(62559/200000)⟩⟩, .regular ⟨.polynomial 16,[7, 108, 101],⟨areaIndex (1,2,4),true,(12553/31250)⟩⟩,
   .regular ⟨.polynomial 49,[19, 7, 93],⟨areaIndex (1,3,8),true,(5311/15625)⟩⟩, .regular ⟨.polynomial 17,[110, 8, 88],⟨areaIndex (1,4,7),true,(335489/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[111, 8, 87],⟨areaIndex (1,4,9),true,(47357/125000)⟩⟩, .regular ⟨.polynomial 18,[109, 8, 20],⟨areaIndex (2,3,4),true,(70963/200000)⟩⟩,
   .regular ⟨.polynomial 19,[106, 18, 93],⟨areaIndex (2,4,5),true,(311027/1000000)⟩⟩, .regular ⟨.polynomial 20,[20, 100, 94],⟨areaIndex (3,4,5),true,(306573/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[23, 98, 92],⟨areaIndex (3,4,9),true,(78359/250000)⟩⟩, .regular ⟨.polynomial 22,[103, 99, 19],⟨areaIndex (3,5,9),true,(325849/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[97, 93, 19],⟨areaIndex (4,5,9),true,(292663/1000000)⟩⟩, .regular ⟨.polynomial 26,[0],⟨areaIndex (3,4,9),false,(58697/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(58697/100000)⟩, ⟨areaIndex (4,5,9),true,(292663/1000000)⟩, ⟨areaIndex (3,5,9),true,(325849/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(78359/250000)⟩, ⟨areaIndex (3,4,5),true,(306573/1000000)⟩, ⟨areaIndex (2,4,5),true,(311027/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(70963/200000)⟩, ⟨areaIndex (1,4,9),true,(47357/125000)⟩, ⟨areaIndex (1,4,7),true,(335489/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(5311/15625)⟩, ⟨areaIndex (1,2,4),true,(12553/31250)⟩, ⟨areaIndex (0,4,7),true,(62559/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 26,[3],⟨areaIndex (4,5,9),false,(566197/1000000)⟩⟩, .regular ⟨.polynomial 27,[5],⟨areaIndex (3,5,9),false,(28653/50000)⟩⟩,
   .support 51 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [123, 0] ⟨areaIndex (1,5,9),true,(202629/1000000)⟩, .regular ⟨.polynomial 29,[8],⟨areaIndex (2,3,4),false,(688973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[97, 116, 131, 24, 18, 114, 100],⟨areaIndex (7,8,9),true,(20521/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[97, 32, 16, 135, 143, 127],⟨areaIndex (1,3,7),true,(1977/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[54, 109, 25, 136, 138, 31],⟨areaIndex (3,4,7),true,(31901/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[97, 119, 126, 25, 129, 13],⟨areaIndex (3,4,8),true,(7891/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[97, 1, 16, 2, 144, 48, 137],⟨areaIndex (0,5,7),true,(12021/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[98, 2, 17, 3, 132, 123, 32],⟨areaIndex (2,7,9),true,(46633/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[99, 2, 129, 19, 133, 124, 33],⟨areaIndex (2,8,9),true,(18783/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[97, 110, 116, 3, 145, 23, 43],⟨areaIndex (0,2,8),true,(118059/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(118059/500000)⟩, ⟨areaIndex (2,8,9),true,(18783/200000)⟩, ⟨areaIndex (2,7,9),true,(46633/500000)⟩,
   ⟨areaIndex (0,5,7),true,(12021/62500)⟩, ⟨areaIndex (3,4,8),true,(7891/62500)⟩, ⟨areaIndex (3,4,7),true,(31901/250000)⟩,
   ⟨areaIndex (1,3,7),true,(1977/20000)⟩, ⟨areaIndex (7,8,9),true,(20521/200000)⟩, ⟨areaIndex (2,3,4),false,(688973/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(202629/1000000)⟩, ⟨areaIndex (3,5,9),false,(28653/50000)⟩, ⟨areaIndex (4,5,9),false,(566197/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[12, 108, 114, 5, 49, 124, 1],⟨areaIndex (2,7,8),true,(25457/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, true⟩,[11, 35, 115, 119, 99, 12],⟨areaIndex (4,5,7),false,(469891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[0, 108, 111, 113, 53, 45, 28],⟨areaIndex (0,8,9),true,(102701/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,9, false⟩,[1, 109, 112, 114, 22, 12, 28],⟨areaIndex (1,8,9),true,(212153/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[4, 143, 128],⟨areaIndex (0,2,4),true,(211059/500000)⟩⟩, .regular ⟨.polynomial 31,[147, 8, 123],⟨areaIndex (0,3,5),true,(11823/31250)⟩⟩,
   .regular ⟨.polynomial 32,[145, 3, 113],⟨areaIndex (0,4,9),true,(195701/500000)⟩⟩, .regular ⟨.polynomial 53,[138, 3, 114],⟨areaIndex (1,4,9),true,(398153/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[136, 35, 13],⟨areaIndex (2,3,4),true,(354983/1000000)⟩⟩, .regular ⟨.polynomial 34,[137, 8, 124],⟨areaIndex (2,3,8),true,(62657/200000)⟩⟩,
   .regular ⟨.polynomial 36,[14, 127, 121],⟨areaIndex (3,4,5),true,(4879/15625)⟩⟩, .regular ⟨.polynomial 37,[16, 125, 119],⟨areaIndex (3,4,9),true,(78401/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(78401/250000)⟩, ⟨areaIndex (3,4,5),true,(4879/15625)⟩, ⟨areaIndex (2,3,8),true,(62657/200000)⟩,
   ⟨areaIndex (2,3,4),true,(354983/1000000)⟩, ⟨areaIndex (1,4,9),true,(398153/1000000)⟩, ⟨areaIndex (0,4,9),true,(195701/500000)⟩,
   ⟨areaIndex (0,3,5),true,(11823/31250)⟩, ⟨areaIndex (0,2,4),true,(211059/500000)⟩, ⟨areaIndex (1,8,9),true,(212153/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(102701/500000)⟩, ⟨areaIndex (4,5,7),false,(469891/1000000)⟩, ⟨areaIndex (2,7,8),true,(25457/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 38,[127, 126, 19],⟨areaIndex (3,8,9),true,(57721/200000)⟩⟩, .regular ⟨.polynomial 39,[164, 7, 161, 159, 84],⟨areaIndex (0,2,5),true,(196293/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[162, 54, 161, 8, 85],⟨areaIndex (0,5,9),true,(44751/250000)⟩⟩, .regular ⟨.polynomial 54,[37, 141, 150, 6, 118],⟨areaIndex (2,4,9),true,(20611/200000)⟩⟩,
   .regular ⟨.polynomial 42,[166, 21, 158, 150, 120],⟨areaIndex (1,3,7),true,(309/3125)⟩⟩, .regular ⟨.polynomial 1,[163, 5, 161, 143, 25],⟨areaIndex (0,3,9),true,(53863/250000)⟩⟩,
   .regular ⟨.polynomial 2,[162, 133, 160, 22, 78],⟨areaIndex (3,4,7),true,(25699/200000)⟩⟩, .regular ⟨.polynomial 43,[168, 8, 160, 153, 123],⟨areaIndex (1,4,5),true,(114989/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[154, 144, 151, 11, 122],⟨areaIndex (3,4,8),true,(31569/250000)⟩⟩, .regular ⟨.polynomial 5,[133, 3, 129, 15, 34, 163, 125],⟨areaIndex (5,7,9),true,(18051/125000)⟩⟩,
   .regular ⟨.polynomial 55,[151, 161, 139, 17, 12, 163, 126],⟨areaIndex (2,5,8),true,(7961/62500)⟩⟩, .regular ⟨.polynomial 45,[140, 15, 10, 3, 37, 154, 124],⟨areaIndex (5,8,9),true,(56201/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(56201/500000)⟩, ⟨areaIndex (2,5,8),true,(7961/62500)⟩, ⟨areaIndex (5,7,9),true,(18051/125000)⟩,
   ⟨areaIndex (3,4,8),true,(31569/250000)⟩, ⟨areaIndex (1,4,5),true,(114989/1000000)⟩, ⟨areaIndex (3,4,7),true,(25699/200000)⟩,
   ⟨areaIndex (0,3,9),true,(53863/250000)⟩, ⟨areaIndex (1,3,7),true,(309/3125)⟩, ⟨areaIndex (2,4,9),true,(20611/200000)⟩,
   ⟨areaIndex (0,5,9),true,(44751/250000)⟩, ⟨areaIndex (0,2,5),true,(196293/1000000)⟩, ⟨areaIndex (3,8,9),true,(57721/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 8,[47, 141, 133, 18, 163, 142, 122],⟨areaIndex (0,7,8),true,(133053/1000000)⟩⟩, .regular ⟨.polynomial 9,[47, 142, 149, 158, 156, 154, 123],⟨areaIndex (1,2,8),true,(54679/250000)⟩⟩,
   .regular ⟨.polynomial 10,[46, 143, 135, 159, 157, 144, 124],⟨areaIndex (1,7,8),true,(943/6250)⟩⟩, .regular ⟨.polynomial 56,[135, 156, 29, 16, 11, 145, 37],⟨areaIndex (2,4,7),true,(136771/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[174, 136, 172, 30, 23, 142, 36],⟨areaIndex (0,7,9),true,(187037/1000000)⟩⟩, .regular ⟨.polynomial 15,[168, 4, 138],⟨areaIndex (0,4,7),true,(319053/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 161, 154],⟨areaIndex (1,2,4),true,(101179/250000)⟩⟩, .regular ⟨.polynomial 49,[14, 4, 146],⟨areaIndex (1,3,8),true,(8569/25000)⟩⟩,
   .regular ⟨.polynomial 17,[163, 5, 141],⟨areaIndex (1,4,7),true,(4211/12500)⟩⟩, .regular ⟨.polynomial 18,[161, 5, 14],⟨areaIndex (2,3,4),true,(179133/500000)⟩⟩,
   .regular ⟨.polynomial 19,[158, 11, 145],⟨areaIndex (2,4,5),true,(9793/31250)⟩⟩, .regular ⟨.polynomial 20,[14, 152, 146],⟨areaIndex (3,4,5),true,(78069/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(78069/250000)⟩, ⟨areaIndex (2,4,5),true,(9793/31250)⟩, ⟨areaIndex (2,3,4),true,(179133/500000)⟩,
   ⟨areaIndex (1,4,7),true,(4211/12500)⟩, ⟨areaIndex (1,3,8),true,(8569/25000)⟩, ⟨areaIndex (1,2,4),true,(101179/250000)⟩,
   ⟨areaIndex (0,4,7),true,(319053/1000000)⟩, ⟨areaIndex (0,7,9),true,(187037/1000000)⟩, ⟨areaIndex (2,4,7),true,(136771/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(943/6250)⟩, ⟨areaIndex (1,2,8),true,(54679/250000)⟩, ⟨areaIndex (0,7,8),true,(133053/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 21,[17, 150, 144],⟨areaIndex (3,4,9),true,(62899/200000)⟩⟩, .regular ⟨.polynomial 23,[148, 144, 13],⟨areaIndex (4,5,9),true,(149201/500000)⟩⟩,
   .regular ⟨.polynomial 26,[0],⟨areaIndex (3,4,9),false,(581231/1000000)⟩⟩, .regular ⟨.polynomial 26,[2],⟨areaIndex (4,5,9),false,(282569/500000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (3,5,9),false,(567357/1000000)⟩⟩, .regular ⟨.polynomial 29,[6],⟨areaIndex (2,3,4),false,(21457/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[147, 166, 181, 42, 13, 44, 150],⟨areaIndex (7,8,9),true,(517/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[147, 24, 13, 185, 193, 177],⟨areaIndex (1,3,7),true,(99039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[104, 159, 19, 186, 188, 23],⟨areaIndex (3,4,7),true,(64249/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[147, 169, 176, 19, 179, 11],⟨areaIndex (3,4,8),true,(126671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[147, 1, 13, 2, 194, 40, 187],⟨areaIndex (0,5,7),true,(25061/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[148, 2, 14, 3, 182, 173, 31],⟨areaIndex (2,7,9),true,(94113/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(94113/1000000)⟩, ⟨areaIndex (0,5,7),true,(25061/125000)⟩, ⟨areaIndex (3,4,8),true,(126671/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(64249/500000)⟩, ⟨areaIndex (1,3,7),true,(99039/1000000)⟩, ⟨areaIndex (7,8,9),true,(517/5000)⟩,
   ⟨areaIndex (2,3,4),false,(21457/31250)⟩, ⟨areaIndex (3,5,9),false,(567357/1000000)⟩, ⟨areaIndex (4,5,9),false,(282569/500000)⟩,
   ⟨areaIndex (3,4,9),false,(581231/1000000)⟩, ⟨areaIndex (4,5,9),true,(149201/500000)⟩, ⟨areaIndex (3,4,9),true,(62899/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[149, 2, 179, 16, 196, 42, 189],⟨areaIndex (0,5,8),true,(122673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[150, 3, 180, 17, 184, 175, 33],⟨areaIndex (2,8,9),true,(96853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[148, 161, 167, 4, 196, 45, 36],⟨areaIndex (0,2,8),true,(246699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[12, 159, 165, 6, 41, 175, 1],⟨areaIndex (2,7,8),true,(64549/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, true⟩,[11, 30, 166, 170, 150, 12],⟨areaIndex (4,5,7),false,(468161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[0, 159, 162, 164, 46, 38, 24],⟨areaIndex (0,8,9),true,(27849/125000)⟩⟩,
   .regular ⟨.polynomial 52,[3, 193, 178],⟨areaIndex (0,2,4),true,(432699/1000000)⟩⟩, .regular ⟨.polynomial 31,[197, 8, 173],⟨areaIndex (0,3,5),true,(48311/125000)⟩⟩,
   .regular ⟨.polynomial 32,[195, 2, 163],⟨areaIndex (0,4,9),true,(51099/125000)⟩⟩, .regular ⟨.polynomial 33,[185, 29, 12],⟨areaIndex (2,3,4),true,(358269/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[186, 6, 173],⟨areaIndex (2,3,8),true,(157549/500000)⟩⟩, .regular ⟨.polynomial 36,[13, 176, 170],⟨areaIndex (3,4,5),true,(312671/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(312671/1000000)⟩, ⟨areaIndex (2,3,8),true,(157549/500000)⟩, ⟨areaIndex (2,3,4),true,(358269/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(51099/125000)⟩, ⟨areaIndex (0,3,5),true,(48311/125000)⟩, ⟨areaIndex (0,2,4),true,(432699/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(27849/125000)⟩, ⟨areaIndex (4,5,7),false,(468161/1000000)⟩, ⟨areaIndex (2,7,8),true,(64549/500000)⟩,
   ⟨areaIndex (0,2,8),true,(246699/1000000)⟩, ⟨areaIndex (2,8,9),true,(96853/1000000)⟩, ⟨areaIndex (0,5,8),true,(122673/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 37,[15, 174, 168],⟨areaIndex (3,4,9),true,(157249/500000)⟩⟩, .regular ⟨.polynomial 39,[212, 5, 209, 207, 132],⟨areaIndex (0,2,5),true,(19877/100000)⟩⟩,
   .regular ⟨.polynomial 40,[210, 44, 209, 6, 133],⟨areaIndex (0,5,9),true,(91471/500000)⟩⟩, .regular ⟨.polynomial 54,[32, 189, 198, 5, 166],⟨areaIndex (2,4,9),true,(103913/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[214, 19, 206, 198, 168],⟨areaIndex (1,3,7),true,(619/6250)⟩⟩, .regular ⟨.polynomial 1,[211, 4, 209, 191, 23],⟨areaIndex (0,3,9),true,(108269/500000)⟩⟩,
   .regular ⟨.polynomial 2,[210, 181, 208, 20, 126],⟨areaIndex (3,4,7),true,(1607/12500)⟩⟩, .regular ⟨.polynomial 5,[179, 1, 175, 11, 29, 209, 171],⟨areaIndex (5,7,9),true,(9143/62500)⟩⟩,
   .regular ⟨.polynomial 55,[197, 207, 185, 13, 9, 209, 172],⟨areaIndex (2,5,8),true,(64367/500000)⟩⟩, .regular ⟨.polynomial 57,[26, 13, 15, 187, 40, 186, 28],⟨areaIndex (0,7,8),true,(27523/200000)⟩⟩,
   .regular ⟨.polynomial 9,[39, 187, 194, 203, 201, 199, 168],⟨areaIndex (1,2,8),true,(54807/250000)⟩⟩, .regular ⟨.polynomial 10,[38, 188, 180, 204, 202, 189, 169],⟨areaIndex (1,7,8),true,(37779/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(37779/250000)⟩, ⟨areaIndex (1,2,8),true,(54807/250000)⟩, ⟨areaIndex (0,7,8),true,(27523/200000)⟩,
   ⟨areaIndex (2,5,8),true,(64367/500000)⟩, ⟨areaIndex (5,7,9),true,(9143/62500)⟩, ⟨areaIndex (3,4,7),true,(1607/12500)⟩,
   ⟨areaIndex (0,3,9),true,(108269/500000)⟩, ⟨areaIndex (1,3,7),true,(619/6250)⟩, ⟨areaIndex (2,4,9),true,(103913/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(91471/500000)⟩, ⟨areaIndex (0,2,5),true,(19877/100000)⟩, ⟨areaIndex (3,4,9),true,(157249/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 56,[180, 201, 24, 12, 8, 190, 31],⟨areaIndex (2,4,7),true,(69411/500000)⟩⟩, .regular ⟨.polynomial 58,[12, 24, 16, 190, 7, 184, 177],⟨areaIndex (5,8,9),true,(114023/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[220, 182, 218, 26, 19, 188, 32],⟨areaIndex (0,7,9),true,(189967/1000000)⟩⟩, .regular ⟨.polynomial 15,[214, 5, 184],⟨areaIndex (0,4,7),true,(64723/200000)⟩⟩,
   .regular ⟨.polynomial 16,[5, 207, 200],⟨areaIndex (1,2,4),true,(101307/250000)⟩⟩, .regular ⟨.polynomial 49,[12, 5, 192],⟨areaIndex (1,3,8),true,(85789/250000)⟩⟩,
   .regular ⟨.polynomial 17,[209, 6, 187],⟨areaIndex (1,4,7),true,(84279/250000)⟩⟩, .regular ⟨.polynomial 18,[207, 6, 12],⟨areaIndex (2,3,4),true,(180191/500000)⟩⟩,
   .regular ⟨.polynomial 19,[204, 11, 191],⟨areaIndex (2,4,5),true,(157367/500000)⟩⟩, .regular ⟨.polynomial 21,[14, 195, 189],⟨areaIndex (3,4,9),true,(983/3125)⟩⟩,
   .regular ⟨.polynomial 22,[200, 196, 14],⟨areaIndex (3,5,9),true,(5192/15625)⟩⟩, .regular ⟨.polynomial 23,[194, 190, 9],⟨areaIndex (4,5,9),true,(300023/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(300023/1000000)⟩, ⟨areaIndex (3,5,9),true,(5192/15625)⟩, ⟨areaIndex (3,4,9),true,(983/3125)⟩,
   ⟨areaIndex (2,4,5),true,(157367/500000)⟩, ⟨areaIndex (2,3,4),true,(180191/500000)⟩, ⟨areaIndex (1,4,7),true,(84279/250000)⟩,
   ⟨areaIndex (1,3,8),true,(85789/250000)⟩, ⟨areaIndex (1,2,4),true,(101307/250000)⟩, ⟨areaIndex (0,4,7),true,(64723/200000)⟩,
   ⟨areaIndex (0,7,9),true,(189967/1000000)⟩, ⟨areaIndex (5,8,9),true,(114023/1000000)⟩, ⟨areaIndex (2,4,7),true,(69411/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 26,[2],⟨areaIndex (4,5,9),false,(565073/1000000)⟩⟩, .regular ⟨.polynomial 27,[25],⟨areaIndex (3,5,9),false,(283481/500000)⟩⟩,
   .regular ⟨.polynomial 27,[3],⟨areaIndex (3,4,5),false,(109469/200000)⟩⟩, .regular ⟨.polynomial 29,[6],⟨areaIndex (2,3,4),false,(342633/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[193, 212, 227, 37, 13, 40, 196],⟨areaIndex (7,8,9),true,(103817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[193, 22, 13, 231, 239, 223],⟨areaIndex (1,3,7),true,(99051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[192, 214, 221, 19, 224, 10],⟨areaIndex (3,4,8),true,(63463/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[192, 24, 12, 1, 239, 35, 232],⟨areaIndex (0,5,7),true,(50909/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[193, 25, 13, 2, 227, 218, 28],⟨areaIndex (2,7,9),true,(1472/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[194, 2, 224, 15, 241, 37, 234],⟨areaIndex (0,5,8),true,(123521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[7, 205, 211, 3, 240, 39, 32],⟨areaIndex (0,2,8),true,(1251/5000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, true⟩,[9, 27, 209, 213, 8, 10],⟨areaIndex (4,5,7),false,(467809/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(467809/1000000)⟩, ⟨areaIndex (0,2,8),true,(1251/5000)⟩, ⟨areaIndex (0,5,8),true,(123521/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(1472/15625)⟩, ⟨areaIndex (0,5,7),true,(50909/250000)⟩, ⟨areaIndex (3,4,8),true,(63463/500000)⟩,
   ⟨areaIndex (1,3,7),true,(99051/1000000)⟩, ⟨areaIndex (7,8,9),true,(103817/1000000)⟩, ⟨areaIndex (2,3,4),false,(342633/500000)⟩,
   ⟨areaIndex (3,4,5),false,(109469/200000)⟩, ⟨areaIndex (3,5,9),false,(283481/500000)⟩, ⟨areaIndex (4,5,9),false,(565073/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[0, 202, 205, 207, 39, 33, 21],⟨areaIndex (0,8,9),true,(229237/1000000)⟩⟩, .regular ⟨.polynomial 52,[2, 236, 221],⟨areaIndex (0,2,4),true,(2181/5000)⟩⟩,
   .regular ⟨.polynomial 31,[240, 6, 216],⟨areaIndex (0,3,5),true,(97409/250000)⟩⟩, .regular ⟨.polynomial 32,[238, 2, 206],⟨areaIndex (0,4,9),true,(415237/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[9, 217, 211],⟨areaIndex (3,4,5),true,(156463/500000)⟩⟩, .regular ⟨.polynomial 39,[252, 2, 249, 247, 172],⟨areaIndex (0,2,5),true,(199727/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[250, 36, 249, 3, 173],⟨areaIndex (0,5,9),true,(184229/1000000)⟩⟩, .regular ⟨.polynomial 54,[26, 229, 238, 23, 206],⟨areaIndex (2,4,9),true,(104271/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[250, 22, 248, 230, 16],⟨areaIndex (0,3,9),true,(216991/1000000)⟩⟩, .regular ⟨.polynomial 2,[249, 220, 247, 14, 165],⟨areaIndex (3,4,7),true,(643/5000)⟩⟩,
   .regular ⟨.polynomial 5,[218, 1, 214, 7, 22, 248, 210],⟨areaIndex (5,7,9),true,(1837/12500)⟩⟩, .regular ⟨.polynomial 57,[18, 8, 10, 225, 32, 224, 21],⟨areaIndex (0,7,8),true,(140109/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(140109/1000000)⟩, ⟨areaIndex (5,7,9),true,(1837/12500)⟩, ⟨areaIndex (3,4,7),true,(643/5000)⟩,
   ⟨areaIndex (0,3,9),true,(216991/1000000)⟩, ⟨areaIndex (2,4,9),true,(104271/1000000)⟩, ⟨areaIndex (0,5,9),true,(184229/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(199727/1000000)⟩, ⟨areaIndex (3,4,5),true,(156463/500000)⟩, ⟨areaIndex (0,4,9),true,(415237/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(97409/250000)⟩, ⟨areaIndex (0,2,4),true,(2181/5000)⟩, ⟨areaIndex (0,8,9),true,(229237/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 9,[31, 225, 232, 241, 239, 237, 21],⟨areaIndex (1,2,8),true,(219611/1000000)⟩⟩, .regular ⟨.polynomial 10,[30, 226, 218, 242, 240, 227, 22],⟨areaIndex (1,7,8),true,(473/3125)⟩⟩,
   .regular ⟨.polynomial 56,[218, 239, 17, 9, 6, 228, 24],⟨areaIndex (2,4,7),true,(2173/15625)⟩⟩, .regular ⟨.polynomial 59,[257, 222, 31, 17, 13, 228, 215],⟨areaIndex (2,5,8),true,(129613/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[30, 18, 12, 229, 7, 223, 216],⟨areaIndex (5,8,9),true,(115103/1000000)⟩⟩, .regular ⟨.polynomial 13,[259, 221, 257, 20, 15, 227, 25],⟨areaIndex (0,7,9),true,(95457/500000)⟩⟩,
   .regular ⟨.polynomial 15,[253, 6, 223],⟨areaIndex (0,4,7),true,(326109/1000000)⟩⟩, .regular ⟨.polynomial 16,[6, 246, 239],⟨areaIndex (1,2,4),true,(405611/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[26, 6, 231],⟨areaIndex (1,3,8),true,(343411/1000000)⟩⟩, .regular ⟨.polynomial 17,[248, 7, 226],⟨areaIndex (1,4,7),true,(4217/12500)⟩⟩,
   .regular ⟨.polynomial 18,[246, 7, 12],⟨areaIndex (2,3,4),true,(11271/31250)⟩⟩, .regular ⟨.polynomial 19,[243, 7, 230],⟨areaIndex (2,4,5),true,(315613/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(315613/1000000)⟩, ⟨areaIndex (2,3,4),true,(11271/31250)⟩, ⟨areaIndex (1,4,7),true,(4217/12500)⟩,
   ⟨areaIndex (1,3,8),true,(343411/1000000)⟩, ⟨areaIndex (1,2,4),true,(405611/1000000)⟩, ⟨areaIndex (0,4,7),true,(326109/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(95457/500000)⟩, ⟨areaIndex (5,8,9),true,(115103/1000000)⟩, ⟨areaIndex (2,5,8),true,(129613/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(2173/15625)⟩, ⟨areaIndex (1,7,8),true,(473/3125)⟩, ⟨areaIndex (1,2,8),true,(219611/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 21,[14, 234, 228],⟨areaIndex (3,4,9),true,(1573/5000)⟩⟩, .regular ⟨.polynomial 22,[239, 235, 14],⟨areaIndex (3,5,9),true,(2081/6250)⟩⟩,
   .regular ⟨.polynomial 23,[233, 229, 9],⟨areaIndex (4,5,9),true,(301103/1000000)⟩⟩, .regular ⟨.polynomial 26,[2],⟨areaIndex (4,5,9),false,(565033/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[23],⟨areaIndex (3,5,9),false,(566707/1000000)⟩⟩, .regular ⟨.polynomial 27,[3],⟨areaIndex (3,4,5),false,(546673/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[6],⟨areaIndex (2,3,4),false,(684387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[232, 251, 266, 32, 13, 34, 235],⟨areaIndex (7,8,9),true,(103931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[232, 22, 13, 270, 278, 262],⟨areaIndex (1,3,7),true,(49529/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[231, 253, 260, 20, 263, 10],⟨areaIndex (3,4,8),true,(126961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[231, 24, 12, 1, 278, 31, 271],⟨areaIndex (0,5,7),true,(25613/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[232, 25, 13, 2, 266, 257, 27],⟨areaIndex (2,7,9),true,(11781/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(11781/125000)⟩, ⟨areaIndex (0,5,7),true,(25613/125000)⟩, ⟨areaIndex (3,4,8),true,(126961/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(49529/500000)⟩, ⟨areaIndex (7,8,9),true,(103931/1000000)⟩, ⟨areaIndex (2,3,4),false,(684387/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(546673/1000000)⟩, ⟨areaIndex (3,5,9),false,(566707/1000000)⟩, ⟨areaIndex (4,5,9),false,(565033/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(301103/1000000)⟩, ⟨areaIndex (3,5,9),true,(2081/6250)⟩, ⟨areaIndex (3,4,9),true,(1573/5000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[233, 2, 263, 15, 280, 33, 273],⟨areaIndex (0,5,8),true,(15481/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[7, 244, 250, 3, 279, 35, 31],⟨areaIndex (0,2,8),true,(25149/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, true⟩,[9, 27, 248, 252, 8, 10],⟨areaIndex (4,5,7),false,(467547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[0, 241, 244, 246, 35, 32, 21],⟨areaIndex (0,8,9),true,(57877/250000)⟩⟩,
   .regular ⟨.polynomial 52,[2, 275, 260],⟨areaIndex (0,2,4),true,(43749/100000)⟩⟩, .regular ⟨.polynomial 31,[279, 6, 255],⟨areaIndex (0,3,5),true,(48863/125000)⟩⟩,
   .regular ⟨.polynomial 32,[277, 2, 245],⟨areaIndex (0,4,9),true,(104377/250000)⟩⟩, .regular ⟨.polynomial 36,[9, 256, 250],⟨areaIndex (3,4,5),true,(312961/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[291, 2, 288, 286, 211],⟨areaIndex (0,2,5),true,(12507/62500)⟩⟩, .regular ⟨.polynomial 40,[289, 36, 288, 3, 212],⟨areaIndex (0,5,9),true,(11547/62500)⟩⟩,
   .regular ⟨.polynomial 54,[26, 268, 277, 23, 245],⟨areaIndex (2,4,9),true,(104363/1000000)⟩⟩, .regular ⟨.polynomial 1,[289, 22, 287, 269, 16],⟨areaIndex (0,3,9),true,(43457/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(43457/200000)⟩, ⟨areaIndex (2,4,9),true,(104363/1000000)⟩, ⟨areaIndex (0,5,9),true,(11547/62500)⟩,
   ⟨areaIndex (0,2,5),true,(12507/62500)⟩, ⟨areaIndex (3,4,5),true,(312961/1000000)⟩, ⟨areaIndex (0,4,9),true,(104377/250000)⟩,
   ⟨areaIndex (0,3,5),true,(48863/125000)⟩, ⟨areaIndex (0,2,4),true,(43749/100000)⟩, ⟨areaIndex (0,8,9),true,(57877/250000)⟩,
   ⟨areaIndex (4,5,7),false,(467547/1000000)⟩, ⟨areaIndex (0,2,8),true,(25149/100000)⟩, ⟨areaIndex (0,5,8),true,(15481/125000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 2,[288, 259, 286, 14, 204],⟨areaIndex (3,4,7),true,(25721/200000)⟩⟩, .regular ⟨.polynomial 5,[257, 1, 253, 7, 22, 287, 249],⟨areaIndex (5,7,9),true,(73657/500000)⟩⟩,
   .regular ⟨.polynomial 57,[18, 8, 10, 264, 32, 263, 21],⟨areaIndex (0,7,8),true,(141011/1000000)⟩⟩, .regular ⟨.polynomial 9,[31, 264, 271, 280, 278, 276, 21],⟨areaIndex (1,2,8),true,(109973/500000)⟩⟩,
   .regular ⟨.polynomial 10,[30, 265, 257, 281, 279, 266, 22],⟨areaIndex (1,7,8),true,(151587/1000000)⟩⟩, .regular ⟨.polynomial 56,[257, 278, 17, 9, 6, 267, 24],⟨areaIndex (2,4,7),true,(69589/500000)⟩⟩,
   .regular ⟨.polynomial 59,[296, 261, 31, 17, 13, 267, 254],⟨areaIndex (2,5,8),true,(25987/200000)⟩⟩, .regular ⟨.polynomial 58,[30, 18, 12, 268, 7, 262, 255],⟨areaIndex (5,8,9),true,(115511/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[298, 260, 296, 20, 15, 266, 25],⟨areaIndex (0,7,9),true,(1531/8000)⟩⟩, .regular ⟨.polynomial 15,[292, 6, 262],⟨areaIndex (0,4,7),true,(327011/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 285, 278],⟨areaIndex (1,2,4),true,(202973/500000)⟩⟩, .regular ⟨.polynomial 49,[26, 6, 270],⟨areaIndex (1,3,8),true,(68729/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(68729/200000)⟩, ⟨areaIndex (1,2,4),true,(202973/500000)⟩, ⟨areaIndex (0,4,7),true,(327011/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(1531/8000)⟩, ⟨areaIndex (5,8,9),true,(115511/1000000)⟩, ⟨areaIndex (2,5,8),true,(25987/200000)⟩,
   ⟨areaIndex (2,4,7),true,(69589/500000)⟩, ⟨areaIndex (1,7,8),true,(151587/1000000)⟩, ⟨areaIndex (1,2,8),true,(109973/500000)⟩,
   ⟨areaIndex (0,7,8),true,(141011/1000000)⟩, ⟨areaIndex (5,7,9),true,(73657/500000)⟩, ⟨areaIndex (3,4,7),true,(25721/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 17,[287, 7, 265],⟨areaIndex (1,4,7),true,(337587/1000000)⟩⟩, .regular ⟨.polynomial 18,[285, 7, 12],⟨areaIndex (2,3,4),true,(360783/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[282, 7, 269],⟨areaIndex (2,4,5),true,(63187/200000)⟩⟩, .regular ⟨.polynomial 21,[14, 273, 267],⟨areaIndex (3,4,9),true,(62921/200000)⟩⟩,
   .regular ⟨.polynomial 22,[278, 274, 14],⟨areaIndex (3,5,9),true,(166657/500000)⟩⟩, .regular ⟨.polynomial 23,[272, 268, 9],⟨areaIndex (4,5,9),true,(301511/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[2],⟨areaIndex (4,5,9),false,(141257/250000)⟩⟩, .regular ⟨.polynomial 27,[23],⟨areaIndex (3,5,9),false,(35417/62500)⟩⟩,
   .regular ⟨.polynomial 27,[3],⟨areaIndex (3,4,5),false,(546319/1000000)⟩⟩, .regular ⟨.polynomial 29,[6],⟨areaIndex (2,3,4),false,(136813/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[270, 21, 12, 308, 316, 300],⟨areaIndex (1,3,7),true,(99059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[269, 291, 298, 19, 301, 9],⟨areaIndex (3,4,8),true,(63487/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(63487/500000)⟩, ⟨areaIndex (1,3,7),true,(99059/1000000)⟩, ⟨areaIndex (2,3,4),false,(136813/200000)⟩,
   ⟨areaIndex (3,4,5),false,(546319/1000000)⟩, ⟨areaIndex (3,5,9),false,(35417/62500)⟩, ⟨areaIndex (4,5,9),false,(141257/250000)⟩,
   ⟨areaIndex (4,5,9),true,(301511/1000000)⟩, ⟨areaIndex (3,5,9),true,(166657/500000)⟩, ⟨areaIndex (3,4,9),true,(62921/200000)⟩,
   ⟨areaIndex (2,4,5),true,(63187/200000)⟩, ⟨areaIndex (2,3,4),true,(360783/1000000)⟩, ⟨areaIndex (1,4,7),true,(337587/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[269, 23, 11, 1, 316, 30, 309],⟨areaIndex (0,5,7),true,(102729/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[270, 24, 12, 2, 304, 295, 26],⟨areaIndex (2,7,9),true,(47129/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[271, 2, 301, 14, 318, 32, 311],⟨areaIndex (0,5,8),true,(6199/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[6, 282, 288, 3, 317, 34, 30],⟨areaIndex (0,2,8),true,(251997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, true⟩,[8, 26, 286, 290, 7, 9],⟨areaIndex (4,5,7),false,(93487/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[0, 279, 282, 284, 34, 31, 20],⟨areaIndex (0,8,9),true,(116189/500000)⟩⟩,
   .regular ⟨.polynomial 52,[2, 313, 298],⟨areaIndex (0,2,4),true,(437997/1000000)⟩⟩, .regular ⟨.polynomial 31,[317, 6, 293],⟨areaIndex (0,3,5),true,(195729/500000)⟩⟩,
   .regular ⟨.polynomial 32,[315, 2, 283],⟨areaIndex (0,4,9),true,(209189/500000)⟩⟩, .regular ⟨.polynomial 36,[9, 294, 288],⟨areaIndex (3,4,5),true,(156487/500000)⟩⟩,
   .regular ⟨.polynomial 39,[329, 2, 326, 324, 249],⟨areaIndex (0,2,5),true,(200281/1000000)⟩⟩, .regular ⟨.polynomial 40,[327, 35, 326, 3, 250],⟨areaIndex (0,5,9),true,(18501/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(18501/100000)⟩, ⟨areaIndex (0,2,5),true,(200281/1000000)⟩, ⟨areaIndex (3,4,5),true,(156487/500000)⟩,
   ⟨areaIndex (0,4,9),true,(209189/500000)⟩, ⟨areaIndex (0,3,5),true,(195729/500000)⟩, ⟨areaIndex (0,2,4),true,(437997/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(116189/500000)⟩, ⟨areaIndex (4,5,7),false,(93487/200000)⟩, ⟨areaIndex (0,2,8),true,(251997/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(6199/50000)⟩, ⟨areaIndex (2,7,9),true,(47129/500000)⟩, ⟨areaIndex (0,5,7),true,(102729/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 54,[25, 306, 315, 22, 283],⟨areaIndex (2,4,9),true,(104423/1000000)⟩⟩, .regular ⟨.polynomial 1,[327, 21, 325, 307, 15],⟨areaIndex (0,3,9),true,(21739/100000)⟩⟩,
   .regular ⟨.polynomial 2,[326, 297, 324, 14, 242],⟨areaIndex (3,4,7),true,(128607/1000000)⟩⟩, .regular ⟨.polynomial 5,[295, 1, 291, 7, 21, 325, 287],⟨areaIndex (5,7,9),true,(73727/500000)⟩⟩,
   .regular ⟨.polynomial 9,[29, 301, 308, 317, 315, 313, 19],⟨areaIndex (1,2,8),true,(110073/500000)⟩⟩, .regular ⟨.polynomial 10,[28, 302, 294, 318, 316, 303, 20],⟨areaIndex (1,7,8),true,(37931/250000)⟩⟩,
   .regular ⟨.polynomial 56,[294, 315, 16, 8, 5, 304, 22],⟨areaIndex (2,4,7),true,(34801/250000)⟩⟩, .regular ⟨.polynomial 59,[333, 298, 29, 16, 12, 304, 291],⟨areaIndex (2,5,8),true,(130063/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[28, 17, 11, 305, 6, 299, 292],⟨areaIndex (5,8,9),true,(28917/250000)⟩⟩, .regular ⟨.polynomial 13,[335, 297, 333, 19, 14, 303, 23],⟨areaIndex (0,7,9),true,(38309/200000)⟩⟩,
   .regular ⟨.polynomial 16,[5, 321, 314],⟨areaIndex (1,2,4),true,(203073/500000)⟩⟩, .regular ⟨.polynomial 49,[24, 5, 306],⟨areaIndex (1,3,8),true,(343783/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(343783/1000000)⟩, ⟨areaIndex (1,2,4),true,(203073/500000)⟩, ⟨areaIndex (0,7,9),true,(38309/200000)⟩,
   ⟨areaIndex (5,8,9),true,(28917/250000)⟩, ⟨areaIndex (2,5,8),true,(130063/1000000)⟩, ⟨areaIndex (2,4,7),true,(34801/250000)⟩,
   ⟨areaIndex (1,7,8),true,(37931/250000)⟩, ⟨areaIndex (1,2,8),true,(110073/500000)⟩, ⟨areaIndex (5,7,9),true,(73727/500000)⟩,
   ⟨areaIndex (3,4,7),true,(128607/1000000)⟩, ⟨areaIndex (0,3,9),true,(21739/100000)⟩, ⟨areaIndex (2,4,9),true,(104423/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 17,[323, 6, 301],⟨areaIndex (1,4,7),true,(84431/250000)⟩⟩, .regular ⟨.polynomial 18,[321, 6, 10],⟨areaIndex (2,3,4),true,(360811/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[318, 6, 305],⟨areaIndex (2,4,5),true,(316063/1000000)⟩⟩, .regular ⟨.polynomial 21,[12, 309, 303],⟨areaIndex (3,4,9),true,(314607/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[314, 310, 12],⟨areaIndex (3,5,9),true,(166727/500000)⟩⟩, .regular ⟨.polynomial 23,[308, 304, 8],⟨areaIndex (4,5,9),true,(75417/250000)⟩⟩,
   .regular ⟨.polynomial 26,[2],⟨areaIndex (4,5,9),false,(282513/500000)⟩⟩, .regular ⟨.polynomial 27,[21],⟨areaIndex (3,5,9),false,(566659/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[3],⟨areaIndex (3,4,5),false,(546179/1000000)⟩⟩, .regular ⟨.polynomial 29,[6],⟨areaIndex (2,3,4),false,(683937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[307, 326, 341, 30, 12, 32, 310],⟨areaIndex (7,8,9),true,(104007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[305, 327, 334, 18, 337, 9],⟨areaIndex (3,4,8),true,(126977/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(126977/1000000)⟩, ⟨areaIndex (7,8,9),true,(104007/1000000)⟩, ⟨areaIndex (2,3,4),false,(683937/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(546179/1000000)⟩, ⟨areaIndex (3,5,9),false,(566659/1000000)⟩, ⟨areaIndex (4,5,9),false,(282513/500000)⟩,
   ⟨areaIndex (4,5,9),true,(75417/250000)⟩, ⟨areaIndex (3,5,9),true,(166727/500000)⟩, ⟨areaIndex (3,4,9),true,(314607/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(316063/1000000)⟩, ⟨areaIndex (2,3,4),true,(360811/1000000)⟩, ⟨areaIndex (1,4,7),true,(84431/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[305, 21, 11, 37, 352, 28, 345],⟨areaIndex (0,5,7),true,(205713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[306, 22, 12, 38, 340, 331, 24],⟨areaIndex (2,7,9),true,(18853/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[307, 2, 337, 14, 354, 30, 347],⟨areaIndex (0,5,8),true,(62019/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[6, 318, 324, 3, 353, 32, 28],⟨areaIndex (0,2,8),true,(15763/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, true⟩,[8, 24, 322, 326, 7, 9],⟨areaIndex (4,5,7),false,(46739/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[0, 315, 318, 320, 32, 29, 19],⟨areaIndex (0,8,9),true,(46549/200000)⟩⟩,
   .regular ⟨.polynomial 52,[2, 349, 334],⟨areaIndex (0,2,4),true,(6847/15625)⟩⟩, .regular ⟨.polynomial 31,[353, 6, 329],⟨areaIndex (0,3,5),true,(391713/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[351, 2, 319],⟨areaIndex (0,4,9),true,(83749/200000)⟩⟩, .regular ⟨.polynomial 36,[9, 330, 324],⟨areaIndex (3,4,5),true,(312977/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[365, 2, 362, 360, 285],⟨areaIndex (0,2,5),true,(100179/500000)⟩⟩, .regular ⟨.polynomial 54,[24, 341, 350, 21, 318],⟨areaIndex (2,4,9),true,(52227/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(52227/500000)⟩, ⟨areaIndex (0,2,5),true,(100179/500000)⟩, ⟨areaIndex (3,4,5),true,(312977/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(83749/200000)⟩, ⟨areaIndex (0,3,5),true,(391713/1000000)⟩, ⟨areaIndex (0,2,4),true,(6847/15625)⟩,
   ⟨areaIndex (0,8,9),true,(46549/200000)⟩, ⟨areaIndex (4,5,7),false,(46739/100000)⟩, ⟨areaIndex (0,2,8),true,(15763/62500)⟩,
   ⟨areaIndex (0,5,8),true,(62019/500000)⟩, ⟨areaIndex (2,7,9),true,(18853/200000)⟩, ⟨areaIndex (0,5,7),true,(205713/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 1,[362, 20, 360, 342, 14],⟨areaIndex (0,3,9),true,(217431/1000000)⟩⟩, .regular ⟨.polynomial 2,[361, 332, 359, 13, 277],⟨areaIndex (3,4,7),true,(4019/31250)⟩⟩,
   .regular ⟨.polynomial 5,[330, 1, 326, 6, 20, 360, 322],⟨areaIndex (5,7,9),true,(147513/1000000)⟩⟩, .regular ⟨.polynomial 57,[16, 7, 9, 337, 29, 336, 19],⟨areaIndex (0,7,8),true,(141531/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[29, 337, 344, 353, 351, 349, 19],⟨areaIndex (1,2,8),true,(55059/250000)⟩⟩, .regular ⟨.polynomial 10,[28, 338, 330, 354, 352, 339, 20],⟨areaIndex (1,7,8),true,(151787/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[330, 351, 16, 8, 6, 340, 22],⟨areaIndex (2,4,7),true,(8701/62500)⟩⟩, .regular ⟨.polynomial 59,[369, 334, 29, 16, 12, 340, 327],⟨areaIndex (2,5,8),true,(26023/200000)⟩⟩,
   .regular ⟨.polynomial 58,[28, 17, 11, 341, 7, 335, 328],⟨areaIndex (5,8,9),true,(57867/500000)⟩⟩, .regular ⟨.polynomial 15,[364, 5, 334],⟨areaIndex (0,4,7),true,(327531/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[5, 357, 350],⟨areaIndex (1,2,4),true,(101559/250000)⟩⟩, .regular ⟨.polynomial 17,[358, 5, 336],⟨areaIndex (1,4,7),true,(337787/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(337787/1000000)⟩, ⟨areaIndex (1,2,4),true,(101559/250000)⟩, ⟨areaIndex (0,4,7),true,(327531/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(57867/500000)⟩, ⟨areaIndex (2,5,8),true,(26023/200000)⟩, ⟨areaIndex (2,4,7),true,(8701/62500)⟩,
   ⟨areaIndex (1,7,8),true,(151787/1000000)⟩, ⟨areaIndex (1,2,8),true,(55059/250000)⟩, ⟨areaIndex (0,7,8),true,(141531/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(147513/1000000)⟩, ⟨areaIndex (3,4,7),true,(4019/31250)⟩, ⟨areaIndex (0,3,9),true,(217431/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 18,[356, 5, 10],⟨areaIndex (2,3,4),true,(45103/125000)⟩⟩, .regular ⟨.polynomial 19,[353, 5, 340],⟨areaIndex (2,4,5),true,(63223/200000)⟩⟩,
   .regular ⟨.polynomial 21,[12, 344, 338],⟨areaIndex (3,4,9),true,(19663/62500)⟩⟩, .regular ⟨.polynomial 22,[349, 345, 12],⟨areaIndex (3,5,9),true,(333513/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[343, 339, 7],⟨areaIndex (4,5,9),true,(150867/500000)⟩⟩, .regular ⟨.polynomial 27,[19],⟨areaIndex (3,5,9),false,(8854/15625)⟩⟩,
   .regular ⟨.polynomial 27,[2],⟨areaIndex (3,4,5),false,(13653/25000)⟩⟩, .regular ⟨.polynomial 29,[5],⟨areaIndex (2,3,4),false,(136777/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[340, 18, 10, 378, 386, 370],⟨areaIndex (1,3,7),true,(4953/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[339, 361, 368, 16, 371, 8],⟨areaIndex (3,4,8),true,(126979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[339, 20, 10, 1, 386, 26, 379],⟨areaIndex (0,5,7),true,(20583/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[340, 21, 11, 2, 374, 365, 23],⟨areaIndex (2,7,9),true,(23567/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(23567/250000)⟩, ⟨areaIndex (0,5,7),true,(20583/100000)⟩, ⟨areaIndex (3,4,8),true,(126979/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(4953/50000)⟩, ⟨areaIndex (2,3,4),false,(136777/200000)⟩, ⟨areaIndex (3,4,5),false,(13653/25000)⟩,
   ⟨areaIndex (3,5,9),false,(8854/15625)⟩, ⟨areaIndex (4,5,9),true,(150867/500000)⟩, ⟨areaIndex (3,5,9),true,(333513/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(19663/62500)⟩, ⟨areaIndex (2,4,5),true,(63223/200000)⟩, ⟨areaIndex (2,3,4),true,(45103/125000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[5, 351, 357, 2, 386, 29, 25],⟨areaIndex (0,2,8),true,(252301/1000000)⟩⟩, .regular ⟨.polynomial 52,[0, 380, 365],⟨areaIndex (0,2,4),true,(438301/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[384, 3, 360],⟨areaIndex (0,3,5),true,(39183/100000)⟩⟩, .regular ⟨.polynomial 36,[5, 360, 354],⟨areaIndex (3,4,5),true,(312979/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[17, 370, 379, 15, 347],⟨areaIndex (2,4,9),true,(26117/250000)⟩⟩, .regular ⟨.polynomial 1,[391, 14, 389, 371, 9],⟨areaIndex (0,3,9),true,(27181/125000)⟩⟩,
   .regular ⟨.polynomial 5,[358, 0, 354, 3, 13, 388, 350],⟨areaIndex (5,7,9),true,(73769/500000)⟩⟩, .regular ⟨.polynomial 9,[20, 364, 371, 380, 378, 376, 12],⟨areaIndex (1,2,8),true,(8811/40000)⟩⟩,
   .regular ⟨.polynomial 10,[20, 365, 357, 381, 379, 366, 13],⟨areaIndex (1,7,8),true,(75907/500000)⟩⟩, .regular ⟨.polynomial 56,[357, 378, 9, 5, 4, 367, 15],⟨areaIndex (2,4,7),true,(139221/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[396, 358, 394, 10, 8, 364, 14],⟨areaIndex (0,7,9),true,(95823/500000)⟩⟩, .regular ⟨.polynomial 16,[3, 382, 375],⟨areaIndex (1,2,4),true,(16251/40000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(16251/40000)⟩, ⟨areaIndex (0,7,9),true,(95823/500000)⟩, ⟨areaIndex (2,4,7),true,(139221/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(75907/500000)⟩, ⟨areaIndex (1,2,8),true,(8811/40000)⟩, ⟨areaIndex (5,7,9),true,(73769/500000)⟩,
   ⟨areaIndex (0,3,9),true,(27181/125000)⟩, ⟨areaIndex (2,4,9),true,(26117/250000)⟩, ⟨areaIndex (3,4,5),true,(312979/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(39183/100000)⟩, ⟨areaIndex (0,2,4),true,(438301/1000000)⟩, ⟨areaIndex (0,2,8),true,(252301/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 17,[383, 3, 361],⟨areaIndex (1,4,7),true,(168907/500000)⟩⟩, .regular ⟨.polynomial 18,[381, 3, 35],⟨areaIndex (2,3,4),true,(360829/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[372, 368, 7],⟨areaIndex (3,5,9),true,(166769/500000)⟩⟩, .regular ⟨.polynomial 27,[0],⟨areaIndex (3,4,5),false,(109219/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[361, 380, 395, 15, 5, 16, 364],⟨areaIndex (7,8,9),true,(104019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[359, 381, 388, 9, 391, 3],⟨areaIndex (3,4,8),true,(6349/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[359, 40, 5, 21, 406, 15, 399],⟨areaIndex (0,5,7),true,(205883/1000000)⟩⟩, .regular ⟨.polynomial 31,[401, 0, 377],⟨areaIndex (0,3,5),true,(391883/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[2, 377, 371],⟨areaIndex (3,4,5),true,(15649/50000)⟩⟩, .regular ⟨.polynomial 38,[376, 375, 4],⟨areaIndex (3,8,9),true,(290019/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[10, 379, 386, 395, 393, 391, 6],⟨areaIndex (1,2,8),true,(55073/250000)⟩⟩, .regular ⟨.polynomial 10,[10, 380, 372, 396, 394, 381, 7],⟨areaIndex (1,7,8),true,(6073/40000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(6073/40000)⟩, ⟨areaIndex (1,2,8),true,(55073/250000)⟩, ⟨areaIndex (3,8,9),true,(290019/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(15649/50000)⟩, ⟨areaIndex (0,3,5),true,(391883/1000000)⟩, ⟨areaIndex (0,5,7),true,(205883/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(6349/50000)⟩, ⟨areaIndex (7,8,9),true,(104019/1000000)⟩, ⟨areaIndex (3,4,5),false,(109219/200000)⟩,
   ⟨areaIndex (3,5,9),true,(166769/500000)⟩, ⟨areaIndex (2,3,4),true,(360829/1000000)⟩, ⟨areaIndex (1,4,7),true,(168907/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 16,[1, 395, 388],⟨areaIndex (1,2,4),true,(101573/250000)⟩⟩, .regular ⟨.polynomial 17,[396, 1, 374],⟨areaIndex (1,4,7),true,(13513/40000)⟩⟩,
   .regular ⟨.polynomial 60,[5],⟨areaIndex (2,3,5),false,(34351/50000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(34351/50000)⟩, ⟨areaIndex (1,4,7),true,(13513/40000)⟩, ⟨areaIndex (1,2,4),true,(101573/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,4),false,(153/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(391883/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(101573/250000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,4,7),true,(13513/40000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),false,(34351/50000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(15649/50000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(290019/1000000)⟩]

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
  have hsub : exported.all (state30.contains) = true := by decide +kernel
  intro e he
  exact hb31 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RpmmmpmmmStage0
