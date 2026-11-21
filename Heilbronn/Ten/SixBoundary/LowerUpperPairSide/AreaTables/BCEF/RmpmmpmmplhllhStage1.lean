module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLHLLH-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhllhStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((16763/100000),(1031407/4000000)), ((14901/125000),(110453/500000)), ((114449/200000),(673943/1000000)), ((806837/1000000),(907/1000)), ((14901/125000),(139357/500000)), ((806837/1000000),(118257/125000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((142633/250000),(632379/1000000)), ((359183/1000000),(211427/500000)), ((172877/250000),(811701/1000000)), ((756801/1000000),(826049/1000000)), ((91687/100000),(1)), ((680741/2000000),(451969/1000000))]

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
  [⟨areaIndex (3,5,7),false,(551357717/976562500)⟩, ⟨areaIndex (1,3,5),false,(7354689159/7812500000)⟩, ⟨areaIndex (1,2,8),false,(91647658403/200000000000)⟩,
   ⟨areaIndex (1,2,4),false,(110947/200000)⟩, ⟨areaIndex (1,2,3),false,(100628929/200000000)⟩, ⟨areaIndex (0,8,9),false,(269483781163/500000000000)⟩,
   ⟨areaIndex (0,4,9),false,(202944487619/250000000000)⟩, ⟨areaIndex (0,4,7),false,(251769329103/500000000000)⟩, ⟨areaIndex (0,3,9),false,(1133259/2000000)⟩,
   ⟨areaIndex (0,3,5),false,(389213/500000)⟩, ⟨areaIndex (0,2,8),false,(1184462165167/2000000000000)⟩, ⟨areaIndex (4,7,9),true,(48745881003/400000000000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(4863402041/40000000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(65526603531/125000000000)⟩, ⟨areaIndex (2,5,7),true,(144236271553/1000000000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(806837/1000000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,5,7),true,(9035921819/25000000000)⟩,
   ⟨areaIndex (1,4,9),true,(41864786003/62500000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(806837/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(1419262/1953125)⟩, ⟨areaIndex (1,2,9),true,(239170862199/2000000000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(379627692257/1000000000000)⟩, ⟨areaIndex (0,4,9),true,(626350270761/1000000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(101017922209/400000000000)⟩, ⟨areaIndex (0,2,8),true,(90613528987/200000000000)⟩,
   ⟨areaIndex (0,2,7),true,(820395903149/4000000000000)⟩, ⟨areaIndex (0,2,5),true,(251323251509/800000000000)⟩, ⟨areaIndex (0,2,3),true,(106682601943/200000000000)⟩,
   ⟨areaIndex (0,1,9),true,(21785870953/125000000000)⟩, ⟨areaIndex (0,1,8),true,(11634461413/62500000000)⟩, ⟨areaIndex (0,1,7),true,(3702279037/31250000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(30478573507/125000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,7) true false
      [((-1),[9]), ((-1),[5, 8]), ((1),[5]), ((1),[3, 8])] (551357717/976562500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (7354689159/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (91647658403/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (110947/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (100628929/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (269483781163/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (202944487619/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false false
      [((-1),[4, 9]), ((1),[0, 4]), ((1),[8]), ((-1),[0, 8])] (251769329103/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[0])] (389213/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (1184462165167/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,7,9) true true
      [((-1),[8, 13]), ((1),[8]), ((1),[4, 13]), ((1),[9, 12]), ((-1),[4, 9]), ((-1),[12])] (48745881003/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,8,9) false true
      [((1),[10, 13]), ((-1),[2, 13]), ((-1),[11, 12]), ((1),[2, 11])] (4863402041/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,8) false true
      [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5])] (65526603531/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false true
      [((-1),[2, 9]), ((-1),[5, 8]), ((1),[2, 5])] (144236271553/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (806837/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (9035921819/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (41864786003/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (806837/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (1419262/1953125) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true true
      [((-1),[2, 13]), ((1),[1, 13])] (239170862199/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (379627692257/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (626350270761/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (101017922209/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (90613528987/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (820395903149/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (251323251509/800000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (106682601943/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (21785870953/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (11634461413/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (3702279037/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (30478573507/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,5,7) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 1 3 0 2 7 8

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 1 3 0 4 7 9

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 3 2 5 7 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 7 0 3 5 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 8 0 1 3 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 2 8 1 3 7 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .affine (0,2,7,8)

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .affine (0,3,7,9)

def clause12 : Clause := [(relation12.index facts true).getD []]

def terms13 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation14 : Relation := .fan (0,2,3) 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .fan (0,2,8) 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .fan (1,2,8) 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 9 1 2 7 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 7 1 3 5 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,2,3,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,2,7,8)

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
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   clause13_holds S hs,
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[33, 30, 14],⟨areaIndex (0,3,5),true,(565627/1000000)⟩⟩, .regular ⟨.polynomial 0,[10, 34, 15],⟨areaIndex (0,5,8),false,(296213/500000)⟩⟩,
   .regular ⟨.polynomial 1,[2, 16, 15],⟨areaIndex (5,7,8),false,(378591/1000000)⟩⟩, .regular ⟨.polynomial 2,[46, 17, 36, 29, 12],⟨areaIndex (1,3,8),true,(31381/250000)⟩⟩,
   .regular ⟨.polynomial 3,[42, 18, 37, 25, 13],⟨areaIndex (2,3,8),true,(80061/500000)⟩⟩, .regular ⟨.polynomial 4,[44, 16, 34, 29, 11],⟨areaIndex (1,7,9),true,(51451/500000)⟩⟩,
   .regular ⟨.polynomial 5,[42, 2, 23, 49, 41, 31, 10],⟨areaIndex (0,7,8),true,(8999/50000)⟩⟩, .regular ⟨.polynomial 6,[18, 50, 36, 34, 38, 32, 14],⟨areaIndex (1,3,9),true,(154451/500000)⟩⟩,
   .regular ⟨.polynomial 7,[27, 4, 25, 34, 26, 33, 12],⟨areaIndex (5,7,8),true,(282011/1000000)⟩⟩, .regular ⟨.polynomial 7,[28, 5, 26, 35, 27, 34, 6],⟨areaIndex (1,2,3),true,(374791/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[9, 27, 24, 46, 43, 29, 8],⟨areaIndex (2,3,7),true,(8977/62500)⟩⟩, .regular ⟨.polynomial 9,[54, 28, 36, 46, 52, 6, 13],⟨areaIndex (0,3,7),true,(182833/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(182833/1000000)⟩, ⟨areaIndex (2,3,7),true,(8977/62500)⟩, ⟨areaIndex (1,2,3),true,(374791/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(282011/1000000)⟩, ⟨areaIndex (1,3,9),true,(154451/500000)⟩, ⟨areaIndex (0,7,8),true,(8999/50000)⟩,
   ⟨areaIndex (1,7,9),true,(51451/500000)⟩, ⟨areaIndex (2,3,8),true,(80061/500000)⟩, ⟨areaIndex (1,3,8),true,(31381/250000)⟩,
   ⟨areaIndex (5,7,8),false,(378591/1000000)⟩, ⟨areaIndex (0,5,8),false,(296213/500000)⟩, ⟨areaIndex (0,3,5),true,(565627/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[37, 28, 6, 7, 4, 29, 14],⟨areaIndex (3,7,9),true,(30831/250000)⟩⟩, .regular ⟨.polynomial 11,[49, 6, 30],⟨areaIndex (0,2,8),true,(239039/500000)⟩⟩,
   .regular ⟨.polynomial 12,[2, 43, 1],⟨areaIndex (0,3,9),true,(399157/1000000)⟩⟩, .regular ⟨.polynomial 13,[30],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[26, 33, 9, 52, 1, 36, 28],⟨areaIndex (3,7,9),true,(35269/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[26, 31, 47, 50, 59, 18],⟨areaIndex (1,5,8),false,(176337/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[27, 32, 48, 51, 59, 43, 41],⟨areaIndex (1,7,8),true,(128113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[28, 33, 49, 52, 56, 3],⟨areaIndex (2,5,8),false,(326373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[28, 3, 49, 8, 64, 10, 48],⟨areaIndex (1,2,7),true,(36957/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[25, 10, 46, 0, 61, 7, 54],⟨areaIndex (0,7,8),true,(11923/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[2, 13, 39, 41, 43, 17],⟨areaIndex (2,3,7),true,(2349/15625)⟩⟩, .regular ⟨.polynomial 14,[59, 11, 0],⟨areaIndex (0,2,3),true,(538267/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(538267/1000000)⟩, ⟨areaIndex (2,3,7),true,(2349/15625)⟩, ⟨areaIndex (0,7,8),true,(11923/62500)⟩,
   ⟨areaIndex (1,2,7),true,(36957/250000)⟩, ⟨areaIndex (2,5,8),false,(326373/500000)⟩, ⟨areaIndex (1,7,8),true,(128113/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(176337/250000)⟩, ⟨areaIndex (3,7,9),true,(35269/250000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,3,9),true,(399157/1000000)⟩, ⟨areaIndex (0,2,8),true,(239039/500000)⟩, ⟨areaIndex (3,7,9),true,(30831/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 15,[60, 2, 41],⟨areaIndex (0,2,8),true,(244433/500000)⟩⟩, .regular ⟨.polynomial 16,[4, 6, 42],⟨areaIndex (1,2,8),true,(368941/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[2, 40, 59, 47, 35],⟨areaIndex (2,3,8),true,(80351/500000)⟩⟩, .regular ⟨.polynomial 17,[44, 66, 8, 61, 1, 56, 32],⟨areaIndex (1,2,7),true,(30753/200000)⟩⟩,
   .regular ⟨.polynomial 18,[54, 45, 42, 0, 24, 47, 10],⟨areaIndex (2,3,7),true,(152323/1000000)⟩⟩, .regular ⟨.polynomial 9,[72, 46, 54, 4, 70, 2, 31],⟨areaIndex (0,3,7),true,(190249/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[66, 0, 1],⟨areaIndex (0,2,3),true,(54767/100000)⟩⟩, .regular ⟨.polynomial 20,[3, 12, 48],⟨areaIndex (1,2,8),true,(187439/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[41, 46, 62, 65, 1, 53],⟨areaIndex (2,3,8),true,(6473/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[37, 4, 58, 5, 73, 8, 66],⟨areaIndex (0,7,8),true,(194371/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[70, 0, 51],⟨areaIndex (0,2,8),true,(492469/1000000)⟩⟩, .regular ⟨.polynomial 17,[52, 74, 16, 69, 3, 64, 40],⟨areaIndex (1,2,7),true,(154789/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(154789/1000000)⟩, ⟨areaIndex (0,2,8),true,(492469/1000000)⟩, ⟨areaIndex (0,7,8),true,(194371/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(6473/40000)⟩, ⟨areaIndex (1,2,8),true,(187439/500000)⟩, ⟨areaIndex (0,2,3),true,(54767/100000)⟩,
   ⟨areaIndex (0,3,7),true,(190249/1000000)⟩, ⟨areaIndex (2,3,7),true,(152323/1000000)⟩, ⟨areaIndex (1,2,7),true,(30753/200000)⟩,
   ⟨areaIndex (2,3,8),true,(80351/500000)⟩, ⟨areaIndex (1,2,8),true,(368941/1000000)⟩, ⟨areaIndex (0,2,8),true,(244433/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 18,[62, 53, 50, 0, 32, 55, 18],⟨areaIndex (2,3,7),true,(76229/500000)⟩⟩, .regular ⟨.polynomial 9,[80, 54, 62, 2, 78, 4, 39],⟨areaIndex (0,3,7),true,(19127/100000)⟩⟩,
   .regular ⟨.polynomial 19,[74, 0, 1],⟨areaIndex (0,2,3),true,(274413/500000)⟩⟩, .regular ⟨.polynomial 20,[3, 20, 56],⟨areaIndex (1,2,8),true,(187951/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[49, 54, 70, 73, 1, 61],⟨areaIndex (2,3,8),true,(161963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[45, 4, 66, 5, 81, 6, 74],⟨areaIndex (0,7,8),true,(97531/500000)⟩⟩,
   .regular ⟨.polynomial 15,[78, 0, 59],⟨areaIndex (0,2,8),true,(12329/25000)⟩⟩, .regular ⟨.polynomial 17,[60, 82, 24, 77, 3, 72, 48],⟨areaIndex (1,2,7),true,(77483/500000)⟩⟩,
   .regular ⟨.polynomial 18,[70, 61, 58, 0, 40, 63, 26],⟨areaIndex (2,3,7),true,(152481/1000000)⟩⟩, .regular ⟨.polynomial 9,[88, 62, 70, 2, 86, 4, 47],⟨areaIndex (0,3,7),true,(95723/500000)⟩⟩,
   .regular ⟨.polynomial 19,[82, 0, 1],⟨areaIndex (0,2,3),true,(21961/40000)⟩⟩, .regular ⟨.polynomial 20,[3, 28, 64],⟨areaIndex (1,2,8),true,(376079/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(376079/1000000)⟩, ⟨areaIndex (0,2,3),true,(21961/40000)⟩, ⟨areaIndex (0,3,7),true,(95723/500000)⟩,
   ⟨areaIndex (2,3,7),true,(152481/1000000)⟩, ⟨areaIndex (1,2,7),true,(77483/500000)⟩, ⟨areaIndex (0,2,8),true,(12329/25000)⟩,
   ⟨areaIndex (0,7,8),true,(97531/500000)⟩, ⟨areaIndex (2,3,8),true,(161963/1000000)⟩, ⟨areaIndex (1,2,8),true,(187951/500000)⟩,
   ⟨areaIndex (0,2,3),true,(274413/500000)⟩, ⟨areaIndex (0,3,7),true,(19127/100000)⟩, ⟨areaIndex (2,3,7),true,(76229/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[57, 62, 78, 81, 1, 69],⟨areaIndex (2,3,8),true,(161987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[53, 4, 74, 5, 89, 6, 82],⟨areaIndex (0,7,8),true,(97597/500000)⟩⟩,
   .regular ⟨.polynomial 15,[86, 0, 67],⟨areaIndex (0,2,8),true,(123323/250000)⟩⟩, .regular ⟨.polynomial 17,[68, 90, 32, 85, 3, 80, 56],⟨areaIndex (1,2,7),true,(38749/250000)⟩⟩,
   .regular ⟨.polynomial 18,[78, 69, 66, 0, 48, 71, 34],⟨areaIndex (2,3,7),true,(30497/200000)⟩⟩, .regular ⟨.polynomial 9,[96, 70, 78, 2, 94, 4, 55],⟨areaIndex (0,3,7),true,(191479/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[90, 0, 1],⟨areaIndex (0,2,3),true,(274531/500000)⟩⟩, .regular ⟨.polynomial 20,[3, 36, 72],⟨areaIndex (1,2,8),true,(376109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[65, 70, 86, 89, 1, 77],⟨areaIndex (2,3,8),true,(161991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[61, 4, 82, 5, 97, 6, 90],⟨areaIndex (0,7,8),true,(195219/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[94, 0, 75],⟨areaIndex (0,2,8),true,(493317/1000000)⟩⟩, .regular ⟨.polynomial 17,[76, 98, 40, 93, 3, 88, 64],⟨areaIndex (1,2,7),true,(77501/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(77501/500000)⟩, ⟨areaIndex (0,2,8),true,(493317/1000000)⟩, ⟨areaIndex (0,7,8),true,(195219/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(161991/1000000)⟩, ⟨areaIndex (1,2,8),true,(376109/1000000)⟩, ⟨areaIndex (0,2,3),true,(274531/500000)⟩,
   ⟨areaIndex (0,3,7),true,(191479/1000000)⟩, ⟨areaIndex (2,3,7),true,(30497/200000)⟩, ⟨areaIndex (1,2,7),true,(38749/250000)⟩,
   ⟨areaIndex (0,2,8),true,(123323/250000)⟩, ⟨areaIndex (0,7,8),true,(97597/500000)⟩, ⟨areaIndex (2,3,8),true,(161987/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 18,[86, 77, 74, 0, 56, 79, 42],⟨areaIndex (2,3,7),true,(76243/500000)⟩⟩, .regular ⟨.polynomial 9,[104, 78, 86, 2, 102, 4, 63],⟨areaIndex (0,3,7),true,(38297/200000)⟩⟩,
   .regular ⟨.polynomial 19,[98, 0, 1],⟨areaIndex (0,2,3),true,(549069/1000000)⟩⟩, .regular ⟨.polynomial 20,[3, 44, 80],⟨areaIndex (1,2,8),true,(75223/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[73, 78, 94, 97, 1, 85],⟨areaIndex (2,3,8),true,(20249/125000)⟩⟩, .regular ⟨.polynomial 17,[82, 104, 46, 99, 1, 94, 70],⟨areaIndex (1,2,7),true,(155003/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[0, 47, 83],⟨areaIndex (1,2,8),true,(94029/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(94029/250000)⟩, ⟨areaIndex (1,2,7),true,(155003/1000000)⟩, ⟨areaIndex (2,3,8),true,(20249/125000)⟩,
   ⟨areaIndex (1,2,8),true,(75223/200000)⟩, ⟨areaIndex (0,2,3),true,(549069/1000000)⟩, ⟨areaIndex (0,3,7),true,(38297/200000)⟩,
   ⟨areaIndex (2,3,7),true,(76243/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),false,(110947/200000)⟩, ⟨areaIndex (1,2,8),true,(94029/250000)⟩,
   ⟨areaIndex (1,2,9),true,(239170862199/2000000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(128113/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,8),true,(20249/125000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state5.contains) = true := by decide +kernel
  intro e he
  exact hb6 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhllhStage1
