module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLHLL-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhllStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((167301/1000000),(1031407/4000000)), ((59077/500000),(235953/1000000)), ((553953/1000000),(673943/1000000)), ((794639/1000000),(907/1000)), ((59077/500000),(1403/5000)), ((794639/1000000),(951493/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((71197/125000),(64077/100000)), ((358877/1000000),(432063/1000000)), ((688507/1000000),(410671/500000)), ((750537/1000000),(41393/50000)), ((16613/20000),(1)), ((680741/2000000),(468863/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (2,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(70909231879/125000000000)⟩, ⟨areaIndex (1,5,7),false,(54831543739/100000000000)⟩, ⟨areaIndex (1,3,5),false,(473117987039/500000000000)⟩,
   ⟨areaIndex (1,2,8),false,(23005774077/50000000000)⟩, ⟨areaIndex (1,2,4),false,(555789/1000000)⟩, ⟨areaIndex (1,2,3),false,(504100623/1000000000)⟩,
   ⟨areaIndex (0,8,9),false,(1082798875527/2000000000000)⟩, ⟨areaIndex (0,3,9),false,(1133259/2000000)⟩, ⟨areaIndex (0,3,5),false,(12253/15625)⟩,
   ⟨areaIndex (0,2,8),false,(2383750168313/4000000000000)⟩, ⟨areaIndex (0,2,5),false,(8257823579/15625000000)⟩, ⟨areaIndex (0,2,3),false,(2781362676199/4000000000000)⟩,
   ⟨areaIndex (0,1,2),false,(573244665123/4000000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(55344218873/250000000000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(707831619309/2000000000000)⟩,
   ⟨areaIndex (2,5,8),true,(517392279787/1000000000000)⟩, ⟨areaIndex (2,5,7),true,(1781977151/12500000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(794639/1000000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,5,7),true,(174893975939/500000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(794639/1000000)⟩, ⟨areaIndex (1,2,9),true,(108237819/1000000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(1478327116543/4000000000000)⟩, ⟨areaIndex (0,5,7),true,(152870567353/500000000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(469681888767/2000000000000)⟩,
   ⟨areaIndex (0,2,8),true,(87654648303/200000000000)⟩, ⟨areaIndex (0,2,7),true,(6294210447/31250000000)⟩, ⟨areaIndex (0,2,5),true,(1189419629997/4000000000000)⟩,
   ⟨areaIndex (0,2,3),true,(257408383557/500000000000)⟩, ⟨areaIndex (0,1,9),true,(159417429353/1000000000000)⟩, ⟨areaIndex (0,1,8),true,(184099575951/1000000000000)⟩,
   ⟨areaIndex (0,1,7),true,(2948152627/25000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(60355873513/250000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,7) true false
      [((-1),[9]), ((-1),[5, 8]), ((1),[5]), ((1),[3, 8])] (70909231879/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (54831543739/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (473117987039/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (23005774077/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (555789/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (504100623/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (1082798875527/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (1133259/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (12253/15625) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (2383750168313/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (8257823579/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (2781362676199/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (573244665123/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (5,7,8) true true
      [((-1),[8, 11]), ((1),[5, 8]), ((1),[9, 10]), ((-1),[5, 10])] (55344218873/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,9) false true
      [((-1),[2, 13]), ((-1),[5, 12]), ((1),[2, 5])] (707831619309/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false true
      [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5])] (517392279787/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false true
      [((-1),[2, 9]), ((-1),[5, 8]), ((1),[2, 5])] (1781977151/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (794639/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (174893975939/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (794639/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true true
      [((-1),[2, 13]), ((1),[1, 13])] (108237819/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (1478327116543/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (152870567353/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (469681888767/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (87654648303/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (6294210447/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (1189419629997/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (257408383557/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (159417429353/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (184099575951/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (2948152627/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (60355873513/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (3,5,7) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 0 9 1 3 5 7

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 1 3 0 2 7 8

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 3 2 5 7 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 7 0 3 5 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 8 0 1 3 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 3 9 0 2 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,2,3,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,2,7,8)

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (0,3,7,9)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (3,5,7,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def terms15 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation16 : Relation := .fan (0,2,3) 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (0,2,8) 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (1,2,8) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 0 9 1 2 7 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,2,3,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def terms22 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .six 2 7 1 3 5 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,1,2,5)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (1,2,3) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 2 8 0 1 7 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,3,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   clause15_holds S hs,
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[34, 31, 17],⟨areaIndex (0,3,5),true,(555581/1000000)⟩⟩, .regular ⟨.polynomial 0,[9, 35, 18],⟨areaIndex (0,5,8),false,(37387/62500)⟩⟩,
   .regular ⟨.polynomial 1,[34, 32, 15],⟨areaIndex (0,5,9),true,(491741/1000000)⟩⟩, .regular ⟨.polynomial 2,[20, 19, 17],⟨areaIndex (3,5,7),true,(25461/62500)⟩⟩,
   .regular ⟨.polynomial 2,[4, 21, 20],⟨areaIndex (5,7,8),false,(190637/500000)⟩⟩, .regular ⟨.polynomial 3,[49, 22, 39, 33, 13],⟨areaIndex (1,3,8),true,(12287/100000)⟩⟩,
   .regular ⟨.polynomial 4,[45, 23, 40, 30, 14],⟨areaIndex (2,3,8),true,(38823/250000)⟩⟩, .regular ⟨.polynomial 5,[35, 37, 3, 47, 34, 4, 8],⟨areaIndex (0,3,9),true,(21039/62500)⟩⟩,
   .regular ⟨.polynomial 6,[45, 2, 27, 52, 44, 35, 13],⟨areaIndex (0,7,8),true,(21811/125000)⟩⟩, .regular ⟨.polynomial 7,[31, 3, 28, 37, 30, 36, 14],⟨areaIndex (5,7,8),true,(276799/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[32, 4, 29, 38, 31, 37, 5],⟨areaIndex (1,2,3),true,(36597/100000)⟩⟩, .regular ⟨.polynomial 8,[10, 30, 28, 48, 45, 33, 9],⟨areaIndex (2,3,7),true,(34963/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(34963/250000)⟩, ⟨areaIndex (1,2,3),true,(36597/100000)⟩, ⟨areaIndex (5,7,8),true,(276799/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(21811/125000)⟩, ⟨areaIndex (0,3,9),true,(21039/62500)⟩, ⟨areaIndex (2,3,8),true,(38823/250000)⟩,
   ⟨areaIndex (1,3,8),true,(12287/100000)⟩, ⟨areaIndex (5,7,8),false,(190637/500000)⟩, ⟨areaIndex (3,5,7),true,(25461/62500)⟩,
   ⟨areaIndex (0,5,9),true,(491741/1000000)⟩, ⟨areaIndex (0,5,8),false,(37387/62500)⟩, ⟨areaIndex (0,3,5),true,(555581/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 9,[56, 31, 39, 48, 54, 5, 15],⟨areaIndex (0,3,7),true,(177183/1000000)⟩⟩, .regular ⟨.polynomial 10,[50, 28, 32, 5, 4, 36, 22],⟨areaIndex (3,7,9),true,(55597/500000)⟩⟩,
   .regular ⟨.polynomial 11,[51, 1, 2],⟨areaIndex (0,2,3),true,(518449/1000000)⟩⟩, .regular ⟨.polynomial 12,[52, 6, 34],⟨areaIndex (0,2,8),true,(234451/500000)⟩⟩,
   .regular ⟨.polynomial 13,[3, 46, 2],⟨areaIndex (0,3,9),true,(381377/1000000)⟩⟩, .regular ⟨.polynomial 14,[34, 33, 7],⟨areaIndex (3,5,7),true,(462799/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[36],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[28, 38, 10, 56, 2, 42, 34],⟨areaIndex (3,7,9),true,(138003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, true⟩,[28, 37, 51, 54, 31, 30],⟨areaIndex (0,2,8),false,(148273/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[29, 38, 52, 55, 64, 23],⟨areaIndex (1,5,8),false,(710773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[30, 39, 53, 56, 64, 49, 48],⟨areaIndex (1,7,8),true,(126409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[31, 40, 54, 57, 8, 47],⟨areaIndex (2,3,8),true,(155723/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(155723/1000000)⟩, ⟨areaIndex (1,7,8),true,(126409/1000000)⟩, ⟨areaIndex (1,5,8),false,(710773/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(148273/250000)⟩, ⟨areaIndex (3,7,9),true,(138003/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (3,5,7),true,(462799/1000000)⟩, ⟨areaIndex (0,3,9),true,(381377/1000000)⟩, ⟨areaIndex (0,2,8),true,(234451/500000)⟩,
   ⟨areaIndex (0,2,3),true,(518449/1000000)⟩, ⟨areaIndex (3,7,9),true,(55597/500000)⟩, ⟨areaIndex (0,3,7),true,(177183/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[32, 41, 55, 58, 62, 5],⟨areaIndex (2,5,8),false,(20519/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[33, 42, 56, 59, 60, 48, 45],⟨areaIndex (2,8,9),true,(35191/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[33, 6, 56, 13, 71, 15, 55],⟨areaIndex (1,2,7),true,(71283/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[32, 15, 54, 0, 68, 11, 61],⟨areaIndex (0,7,8),true,(93811/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[3, 18, 47, 50, 52, 4],⟨areaIndex (2,3,7),true,(146359/1000000)⟩⟩, .regular ⟨.polynomial 16,[66, 16, 0],⟨areaIndex (0,2,3),true,(131239/250000)⟩⟩,
   .regular ⟨.polynomial 17,[67, 2, 49],⟨areaIndex (0,2,8),true,(120509/250000)⟩⟩, .regular ⟨.polynomial 18,[4, 8, 50],⟨areaIndex (1,2,8),true,(14479/40000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 49, 66, 56, 40],⟨areaIndex (2,3,8),true,(31299/200000)⟩⟩, .regular ⟨.polynomial 19,[55, 49, 52, 15, 28],⟨areaIndex (2,3,7),true,(73829/500000)⟩⟩,
   .regular ⟨.polynomial 20,[53, 74, 11, 69, 2, 64, 40],⟨areaIndex (1,2,7),true,(28879/200000)⟩⟩, .regular ⟨.polynomial 9,[79, 54, 62, 4, 77, 2, 38],⟨areaIndex (0,3,7),true,(186337/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(186337/1000000)⟩, ⟨areaIndex (1,2,7),true,(28879/200000)⟩, ⟨areaIndex (2,3,7),true,(73829/500000)⟩,
   ⟨areaIndex (2,3,8),true,(31299/200000)⟩, ⟨areaIndex (1,2,8),true,(14479/40000)⟩, ⟨areaIndex (0,2,8),true,(120509/250000)⟩,
   ⟨areaIndex (0,2,3),true,(131239/250000)⟩, ⟨areaIndex (2,3,7),true,(146359/1000000)⟩, ⟨areaIndex (0,7,8),true,(93811/500000)⟩,
   ⟨areaIndex (1,2,7),true,(71283/500000)⟩, ⟨areaIndex (2,8,9),true,(35191/250000)⟩, ⟨areaIndex (2,5,8),false,(20519/31250)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 11,[73, 0, 2],⟨areaIndex (0,2,3),true,(535409/1000000)⟩⟩, .regular ⟨.polynomial 13,[1, 67, 17],⟨areaIndex (0,3,9),true,(20867/50000)⟩⟩,
   .regular ⟨.polynomial 21,[3, 65, 4],⟨areaIndex (1,2,3),true,(385053/1000000)⟩⟩, .regular ⟨.polynomial 22,[0],⟨areaIndex (1,2,5),true,(385053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[19, 59, 12, 77, 2, 63, 55],⟨areaIndex (3,7,9),true,(71929/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[49, 58, 72, 75, 4, 65],⟨areaIndex (2,3,8),true,(78867/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[49, 1, 72, 6, 87, 3, 71],⟨areaIndex (1,2,7),true,(29189/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[48, 9, 70, 0, 84, 12, 77],⟨areaIndex (0,7,8),true,(5983/31250)⟩⟩,
   .regular ⟨.polynomial 17,[81, 0, 63],⟨areaIndex (0,2,8),true,(48587/100000)⟩⟩, .regular ⟨.polynomial 23,[73, 64, 62, 2, 39, 67, 23],⟨areaIndex (2,3,7),true,(147713/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[90, 65, 73, 1, 88, 4, 49],⟨areaIndex (0,3,7),true,(187429/1000000)⟩⟩, .regular ⟨.polynomial 24,[59, 90, 7],⟨areaIndex (0,2,5),true,(334741/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(334741/1000000)⟩, ⟨areaIndex (0,3,7),true,(187429/1000000)⟩, ⟨areaIndex (2,3,7),true,(147713/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(48587/100000)⟩, ⟨areaIndex (0,7,8),true,(5983/31250)⟩, ⟨areaIndex (1,2,7),true,(29189/200000)⟩,
   ⟨areaIndex (2,3,8),true,(78867/500000)⟩, ⟨areaIndex (3,7,9),true,(71929/500000)⟩, ⟨areaIndex (1,2,5),true,(385053/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(385053/1000000)⟩, ⟨areaIndex (0,3,9),true,(20867/50000)⟩, ⟨areaIndex (0,2,3),true,(535409/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 11,[85, 1, 2],⟨areaIndex (0,2,3),true,(134139/250000)⟩⟩, .regular ⟨.polynomial 13,[2, 79, 8],⟨areaIndex (0,3,9),true,(424287/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 77, 4],⟨areaIndex (1,2,3),true,(193329/500000)⟩⟩, .regular ⟨.polynomial 22,[0],⟨areaIndex (1,2,5),true,(193329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[31, 71, 8, 89, 2, 75, 67],⟨areaIndex (3,7,9),true,(144947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[61, 70, 84, 87, 4, 77],⟨areaIndex (2,3,8),true,(15787/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[62, 71, 85, 88, 6, 35],⟨areaIndex (2,5,8),false,(326087/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[62, 2, 85, 8, 100, 4, 84],⟨areaIndex (1,2,7),true,(146237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[61, 10, 83, 0, 97, 11, 90],⟨areaIndex (0,7,8),true,(192173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[2, 47, 76, 79, 81, 3],⟨areaIndex (2,3,7),true,(9239/62500)⟩⟩,
   .regular ⟨.polynomial 16,[95, 11, 0],⟨areaIndex (0,2,3),true,(536667/1000000)⟩⟩, .regular ⟨.polynomial 17,[96, 2, 78],⟨areaIndex (0,2,8),true,(486587/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(486587/1000000)⟩, ⟨areaIndex (0,2,3),true,(536667/1000000)⟩, ⟨areaIndex (2,3,7),true,(9239/62500)⟩,
   ⟨areaIndex (0,7,8),true,(192173/1000000)⟩, ⟨areaIndex (1,2,7),true,(146237/1000000)⟩, ⟨areaIndex (2,5,8),false,(326087/500000)⟩,
   ⟨areaIndex (2,3,8),true,(15787/100000)⟩, ⟨areaIndex (3,7,9),true,(144947/1000000)⟩, ⟨areaIndex (1,2,5),true,(193329/500000)⟩,
   ⟨areaIndex (1,2,3),true,(193329/500000)⟩, ⟨areaIndex (0,3,9),true,(424287/1000000)⟩, ⟨areaIndex (0,2,3),true,(134139/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 25,[4, 87, 2],⟨areaIndex (1,2,3),true,(387061/1000000)⟩⟩, .regular ⟨.polynomial 4,[2, 78, 95, 85, 69],⟨areaIndex (2,3,8),true,(39471/250000)⟩⟩,
   .regular ⟨.polynomial 9,[106, 81, 89, 2, 104, 0, 65],⟨areaIndex (0,3,7),true,(46903/250000)⟩⟩, .regular ⟨.polynomial 24,[75, 106, 11],⟨areaIndex (0,2,5),true,(168173/500000)⟩⟩,
   .regular ⟨.polynomial 11,[101, 1, 6],⟨areaIndex (0,2,3),true,(10737/20000)⟩⟩, .regular ⟨.polynomial 13,[2, 95, 12],⟨areaIndex (0,3,9),true,(425559/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[5],⟨areaIndex (1,2,5),true,(387061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[46, 86, 10, 104, 1, 90, 82],⟨areaIndex (3,7,9),true,(145147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[76, 85, 99, 102, 3, 92],⟨areaIndex (2,3,8),true,(31581/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[77, 86, 100, 103, 5, 50],⟨areaIndex (2,5,8),false,(40749/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[77, 2, 100, 7, 115, 9, 99],⟨areaIndex (1,2,7),true,(146309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[76, 13, 98, 0, 112, 11, 105],⟨areaIndex (0,7,8),true,(7693/40000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(7693/40000)⟩, ⟨areaIndex (1,2,7),true,(146309/1000000)⟩, ⟨areaIndex (2,5,8),false,(40749/62500)⟩,
   ⟨areaIndex (2,3,8),true,(31581/200000)⟩, ⟨areaIndex (3,7,9),true,(145147/1000000)⟩, ⟨areaIndex (1,2,5),true,(387061/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(425559/1000000)⟩, ⟨areaIndex (0,2,3),true,(10737/20000)⟩, ⟨areaIndex (0,2,5),true,(168173/500000)⟩,
   ⟨areaIndex (0,3,7),true,(46903/250000)⟩, ⟨areaIndex (2,3,8),true,(39471/250000)⟩, ⟨areaIndex (1,2,3),true,(387061/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[2, 62, 91, 94, 96, 3],⟨areaIndex (2,3,7),true,(73937/500000)⟩⟩, .regular ⟨.polynomial 16,[110, 10, 0],⟨areaIndex (0,2,3),true,(5369/10000)⟩⟩,
   .regular ⟨.polynomial 17,[111, 2, 93],⟨areaIndex (0,2,8),true,(486739/1000000)⟩⟩, .regular ⟨.polynomial 25,[4, 102, 2],⟨areaIndex (1,2,3),true,(387183/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 93, 110, 100, 84],⟨areaIndex (2,3,8),true,(157911/1000000)⟩⟩, .regular ⟨.polynomial 9,[121, 96, 104, 2, 119, 0, 80],⟨areaIndex (0,3,7),true,(3753/20000)⟩⟩,
   .regular ⟨.polynomial 24,[90, 121, 11],⟨areaIndex (0,2,5),true,(336749/1000000)⟩⟩, .regular ⟨.polynomial 11,[116, 1, 6],⟨areaIndex (0,2,3),true,(268469/500000)⟩⟩,
   .regular ⟨.polynomial 13,[2, 110, 12],⟨areaIndex (0,3,9),true,(425797/1000000)⟩⟩, .regular ⟨.polynomial 22,[5],⟨areaIndex (1,2,5),true,(387183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[61, 101, 10, 119, 1, 105, 97],⟨areaIndex (3,7,9),true,(4537/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[91, 100, 114, 117, 3, 107],⟨areaIndex (2,3,8),true,(39479/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(39479/250000)⟩, ⟨areaIndex (3,7,9),true,(4537/31250)⟩, ⟨areaIndex (1,2,5),true,(387183/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(425797/1000000)⟩, ⟨areaIndex (0,2,3),true,(268469/500000)⟩, ⟨areaIndex (0,2,5),true,(336749/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(3753/20000)⟩, ⟨areaIndex (2,3,8),true,(157911/1000000)⟩, ⟨areaIndex (1,2,3),true,(387183/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(486739/1000000)⟩, ⟨areaIndex (0,2,3),true,(5369/10000)⟩, ⟨areaIndex (2,3,7),true,(73937/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[92, 101, 115, 118, 5, 65],⟨areaIndex (2,5,8),false,(20373/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[92, 2, 115, 7, 130, 9, 114],⟨areaIndex (1,2,7),true,(14633/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[91, 13, 113, 0, 127, 11, 120],⟨areaIndex (0,7,8),true,(192363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[2, 77, 106, 109, 111, 3],⟨areaIndex (2,3,7),true,(9243/62500)⟩⟩,
   .regular ⟨.polynomial 16,[125, 10, 0],⟨areaIndex (0,2,3),true,(67119/125000)⟩⟩, .regular ⟨.polynomial 17,[126, 2, 108],⟨areaIndex (0,2,8),true,(486777/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[4, 117, 2],⟨areaIndex (1,2,3),true,(193609/500000)⟩⟩, .regular ⟨.polynomial 4,[2, 108, 125, 115, 99],⟨areaIndex (2,3,8),true,(157917/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[136, 111, 119, 2, 134, 0, 95],⟨areaIndex (0,3,7),true,(187659/1000000)⟩⟩, .regular ⟨.polynomial 24,[105, 136, 11],⟨areaIndex (0,2,5),true,(336871/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[131, 1, 6],⟨areaIndex (0,2,3),true,(536961/1000000)⟩⟩, .regular ⟨.polynomial 13,[2, 125, 12],⟨areaIndex (0,3,9),true,(425843/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(425843/1000000)⟩, ⟨areaIndex (0,2,3),true,(536961/1000000)⟩, ⟨areaIndex (0,2,5),true,(336871/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(187659/1000000)⟩, ⟨areaIndex (2,3,8),true,(157917/1000000)⟩, ⟨areaIndex (1,2,3),true,(193609/500000)⟩,
   ⟨areaIndex (0,2,8),true,(486777/1000000)⟩, ⟨areaIndex (0,2,3),true,(67119/125000)⟩, ⟨areaIndex (2,3,7),true,(9243/62500)⟩,
   ⟨areaIndex (0,7,8),true,(192363/1000000)⟩, ⟨areaIndex (1,2,7),true,(14633/100000)⟩, ⟨areaIndex (2,5,8),false,(20373/31250)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 22,[5],⟨areaIndex (1,2,5),true,(193609/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[76, 116, 10, 134, 1, 120, 112],⟨areaIndex (3,7,9),true,(145191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[106, 115, 129, 132, 3, 122],⟨areaIndex (2,3,8),true,(78959/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[107, 116, 130, 133, 5, 80],⟨areaIndex (2,5,8),false,(651921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[107, 2, 130, 7, 145, 9, 129],⟨areaIndex (1,2,7),true,(4573/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[106, 13, 128, 0, 142, 11, 135],⟨areaIndex (0,7,8),true,(48093/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[2, 92, 121, 124, 126, 3],⟨areaIndex (2,3,7),true,(36973/250000)⟩⟩, .regular ⟨.polynomial 16,[140, 10, 0],⟨areaIndex (0,2,3),true,(107393/200000)⟩⟩,
   .regular ⟨.polynomial 17,[141, 2, 123],⟨areaIndex (0,2,8),true,(243393/500000)⟩⟩, .regular ⟨.polynomial 25,[4, 132, 2],⟨areaIndex (1,2,3),true,(96807/250000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 123, 140, 130, 114],⟨areaIndex (2,3,8),true,(157919/1000000)⟩⟩, .regular ⟨.polynomial 9,[151, 126, 134, 2, 149, 0, 110],⟨areaIndex (0,3,7),true,(93831/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(93831/500000)⟩, ⟨areaIndex (2,3,8),true,(157919/1000000)⟩, ⟨areaIndex (1,2,3),true,(96807/250000)⟩,
   ⟨areaIndex (0,2,8),true,(243393/500000)⟩, ⟨areaIndex (0,2,3),true,(107393/200000)⟩, ⟨areaIndex (2,3,7),true,(36973/250000)⟩,
   ⟨areaIndex (0,7,8),true,(48093/250000)⟩, ⟨areaIndex (1,2,7),true,(4573/31250)⟩, ⟨areaIndex (2,5,8),false,(651921/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(78959/500000)⟩, ⟨areaIndex (3,7,9),true,(145191/1000000)⟩, ⟨areaIndex (1,2,5),true,(193609/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 24,[120, 151, 11],⟨areaIndex (0,2,5),true,(168453/500000)⟩⟩, .regular ⟨.polynomial 13,[1, 139, 11],⟨areaIndex (0,3,9),true,(425853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[89, 129, 8, 147, 0, 133, 125],⟨areaIndex (3,7,9),true,(145193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[119, 128, 142, 145, 2, 92],⟨areaIndex (2,5,8),false,(651917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[119, 1, 142, 4, 157, 6, 141],⟨areaIndex (1,2,7),true,(146337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[1, 103, 132, 135, 137, 6],⟨areaIndex (2,3,7),true,(147893/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[1, 141, 0],⟨areaIndex (1,2,3),true,(38723/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[122, 4, 145, 7, 160, 0, 144],⟨areaIndex (1,2,7),true,(73169/500000)⟩⟩,
   .regular ⟨.polynomial 18,[0, 93, 135],⟨areaIndex (1,2,8),true,(365747/1000000)⟩⟩, .regular ⟨.polynomial 26,[159, 91, 147, 0, 157, 136, 96],⟨areaIndex (1,7,9),true,(110337/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[145, 0, 7],⟨areaIndex (1,3,9),true,(34853/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(34853/100000)⟩, ⟨areaIndex (1,7,9),true,(110337/1000000)⟩, ⟨areaIndex (1,2,8),true,(365747/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(73169/500000)⟩, ⟨areaIndex (1,2,3),true,(38723/100000)⟩, ⟨areaIndex (2,3,7),true,(147893/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(146337/1000000)⟩, ⟨areaIndex (2,5,8),false,(651917/1000000)⟩, ⟨areaIndex (3,7,9),true,(145193/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(425853/1000000)⟩, ⟨areaIndex (0,2,5),true,(168453/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),false,(555789/1000000)⟩, ⟨areaIndex (1,2,8),true,(365747/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(108237819/1000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(34853/100000)⟩,
   ⟨areaIndex (1,7,8),true,(126409/1000000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,8),true,(157919/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state9.contains) = true := by decide +kernel
  intro e he
  exact hb10 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhllStage1
